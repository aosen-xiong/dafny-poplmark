import unittest
from popl import Syntax, oracle, M, C


class Tests(unittest.TestCase):
    def setUp(self):
        self.syntax = Syntax()
        self.parse = self.syntax.parse

    def step(self, source, target):
        m = self.parse(source)
        n = self.parse(target)
        self.assertTrue(oracle.One(m, n))
        result = oracle.Animate(m)
        self.assertEqual(result, M.Result_Next(n))
        self.assertEqual(self.parse(self.syntax.render(result.outcome)), n)

    def test_nested(self):
        self.step("let {x={a=u:Top}, y=v:Top} = {y={},z={},x={a=lambda a:Top.a}} "
                  "in {i=u,j=v}", "{i=lambda id:Top.id,j={}}")

    def test_open_multi_binding(self):
        self.step("let {a=x:Top,b=y:Top} = {a=lambda a:Top.y,b={}} in x",
                  "lambda z:Top.y")

    def test_order(self):
        self.step("{a=(lambda x:Top.x) {},b=(lambda y:Top.y) {}}",
                  "{a={},b=(lambda y:Top.y) {}}")
        self.step("{a={},b=(lambda y:Top.y) {}}.a", "{a={},b={}}.a")
        self.step("{a={},b={}}.a", "{}")

    def test_type_capture(self):
        self.step("(lambda X <: Top. lambda Y <: Top. lambda z:X.z) [Y]",
                  "lambda Z <: Top. lambda a:Y.a")

    def test_term_capture(self):
        self.step("(lambda x:Top. lambda y:Top. x) (lambda z:Top.y)",
                  "lambda a:Top.lambda b:Top.y")

    def test_let_capture(self):
        self.step("(lambda x:Top. let {a=y:Top,b=z:Top}={a={},b={}} in x) (lambda w:Top.z)",
                  "let {a=i:Top,b=j:Top}={a={},b={}} in lambda w:Top.z")

    def test_budget(self):
        m = self.parse("(lambda x:Top.x) {}")
        n = self.parse("{}")
        self.assertEqual(oracle.Check(m,n,0), (C.Answer_Unknown(),0))
        self.assertEqual(oracle.Check(m,n,1), (C.Answer_Yes(),1))
        self.assertEqual(oracle.Check(n,n,0), (C.Answer_Yes(),0))
        self.assertEqual(oracle.UntilStop(m,n), (C.Answer_Yes(),1))
        self.assertEqual(oracle.Check(m,m,1), (C.Answer_No(),1))
        omega = self.parse("(lambda x:Top.x x) (lambda x:Top.x x)")
        self.assertEqual(oracle.Check(omega,n,5), (C.Answer_Unknown(),5))

    def test_stuck(self):
        for term in ["{}.bad", "let {x=u:Top}={} in u", "{} {}", "let {}=lambda x:Top.x in {}"]:
            m = self.parse(term)
            self.assertTrue(oracle.Animate(m).is_Stop)
            self.assertEqual(oracle.Check(m,m,0), (C.Answer_Yes(),0))

    def test_bad_inputs(self):
        for term in ["{x={},x={}}", "let {a=x:Top,b=x:Top}={} in x", "lambda a:{l:Top,l:Top}.a", "{} !"]:
            with self.assertRaises(ValueError):
                self.parse(term)

    def test_round_trip(self):
        m = self.parse("lambda X <: Top. lambda z:{a:All Y <: X.Y -> X}. "
                       "let {a=f:Top}=z in f [X] z")
        self.assertEqual(self.parse(self.syntax.render(m)), m)

    def test_simultaneous_pattern_substitution(self):
        # Build expected results from named, open values. Each refers to a
        # different name also bound by the pattern. No de Bruijn arithmetic.
        from itertools import permutations
        for width in range(1, 6):
            indices = list(range(width))
            values = [f"(lambda a:X. x{(i+1)%width} a)" for i in indices]
            pattern = "{" + ",".join(f"k{i}={{v=x{i}:Top}}" for i in indices) + "}"
            result = "{" + ",".join(f"k{i}={values[i]}" for i in indices) + "}"
            body = "{" + ",".join(f"k{i}=x{i}" for i in indices) + "}"
            for order in permutations(indices):
                rhs = "{extra={}," + ",".join(f"k{i}={{v={values[i]}}}" for i in order) + "}"
                with self.subTest(order=order):
                    self.step(f"let {pattern}={rhs} in lambda X <: Top. lambda z:Top. {body}",
                              f"lambda Y <: Top. lambda z:Top. {result}")
