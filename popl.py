"""ASCII front end. All reduction and reachability operations come from Dafny."""
import argparse
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "build/popl-py"))
import Part1B as T
import Part2B as M
import Part3 as C

oracle = C.default__
NAME = r"[A-Za-z_][A-Za-z_0-9']*"
TOKEN = re.compile(r"\s+|<:|->|" + NAME + r"|[{}(),.:=\[\]]")
RESERVED = {"lambda", "let", "in", "All", "Top"}


class Syntax:
    def __init__(self):
        self.labels, self.free, self.tfree = [], [], []

    @staticmethod
    def index(name, local, free):
        if name in local:
            return local.index(name)
        if name not in free:
            free.append(name)
        return len(local) + free.index(name)

    def parse(self, text):
        self.tokens = []
        pos = 0
        while pos < len(text):
            m = TOKEN.match(text, pos)
            if not m:
                raise ValueError(f"unexpected character at {pos}: {text[pos]!r}")
            if not m[0].isspace():
                self.tokens.append(m[0])
            pos = m.end()
        self.tokens.reverse()
        result = self.term([], [])
        if self.tokens:
            raise ValueError(f"trailing token {self.peek()!r}")
        return result

    def peek(self):
        return self.tokens[-1] if self.tokens else ""

    def accept(self, tok):
        if self.peek() == tok:
            self.tokens.pop()
            return True
        return False

    def need(self, tok):
        if not self.accept(tok):
            raise ValueError(f"expected {tok!r}, got {self.peek()!r}")

    def name(self):
        if self.peek() in RESERVED or not re.fullmatch(NAME, self.peek()):
            raise ValueError(f"expected name, got {self.peek()!r}")
        return self.tokens.pop()

    def key(self):
        return self.index(self.name(), [], self.labels)

    def fields(self, item, sep, cons, end):
        fields = {}
        if not self.accept("}"):
            while True:
                l = self.key()
                if l in fields:
                    raise ValueError("duplicate label")
                self.need(sep)
                fields[l] = item()
                if self.accept("}"):
                    break
                self.need(",")
        for l, a in reversed(fields.items()):
            end = cons(l, a, end)
        return end

    def ty(self, ts):
        if self.accept("All"):
            x = self.name()
            self.need("<:")
            a = self.ty(ts)
            self.need(".")
            return T.Ty_All(a, self.ty([x] + ts))
        if self.accept("("):
            a = self.ty(ts)
            self.need(")")
        elif self.accept("Top"):
            a = T.Ty_Top()
        elif self.accept("{"):
            a = self.fields(lambda: self.ty(ts), ":", T.Ty_Field, T.Ty_Empty())
        else:
            a = T.Ty_Var(self.index(self.name(), ts, self.tfree))
        return T.Ty_Arr(a, self.ty(ts)) if self.accept("->") else a

    def pattern(self, names, ts):
        if self.accept("{"):
            return self.fields(lambda: self.pattern(names, ts), "=", M.Pat_Pair, M.Pat_Unit())
        x = self.name()
        if x in names:
            raise ValueError("duplicate pattern binder")
        names.append(x)
        self.need(":")
        return M.Pat_Bind(self.ty(ts))

    def term(self, xs, ts):
        if self.accept("lambda"):
            x = self.name()
            poly = self.accept("<:")
            if not poly:
                self.need(":")
            a = self.ty(ts)
            self.need(".")
            if poly:
                return M.Tm_Gen(a, self.term(xs, [x] + ts))
            return M.Tm_Lam(a, self.term([x] + xs, ts))
        if self.accept("let"):
            names = []
            p = self.pattern(names, ts)
            self.need("=")
            rhs = self.term(xs, ts)
            self.need("in")
            return M.Tm_Let(p, rhs, self.term(names + xs, ts))
        a = None
        while True:
            if a is not None and self.accept("["):
                a = M.Tm_Inst(a, self.ty(ts))
                self.need("]")
                continue
            if a is not None and self.accept("."):
                a = M.Tm_Proj(a, self.key())
                continue
            if self.accept("("):
                b = self.term(xs, ts)
                self.need(")")
            elif self.accept("{"):
                b = self.fields(lambda: self.term(xs, ts), "=", M.Tm_Row, M.Tm_Nil())
            elif re.fullmatch(NAME, self.peek()) and self.peek() not in RESERVED:
                b = M.Tm_Ref(self.index(self.name(), xs, self.free))
            elif a is not None:
                return a
            else:
                raise ValueError(f"expected term, got {self.peek()!r}")
            a = b if a is None else M.Tm_App(a, b)

    def render(self, m):
        used = set(self.free + self.tfree)

        def fresh(prefix):
            x = prefix + str(len(used))
            while x in used:
                x += "_"
            used.add(x)
            return x

        def show(a, xs, ts, names=None):
            def rec(b):
                return show(b, xs, ts, names)
            if isinstance(a, T.Ty_Top):
                return "Top"
            if isinstance(a, T.Ty_Var):
                return (ts + self.tfree)[a.i]
            if isinstance(a, T.Ty_Arr):
                return f"({rec(a.dom)} -> {rec(a.cod)})"
            if isinstance(a, T.Ty_All):
                x = fresh("X")
                return f"(All {x} <: {rec(a.bound)}. {show(a.body, xs, [x]+ts)})"
            if isinstance(a, M.Tm_Ref):
                return (xs + self.free)[a.j]
            if isinstance(a, M.Tm_Lam):
                x = fresh("x")
                return f"(lambda {x}: {rec(a.ann)}. {show(a.body, [x]+xs, ts)})"
            if isinstance(a, M.Tm_Gen):
                x = fresh("X")
                return f"(lambda {x} <: {rec(a.ann)}. {show(a.body, xs, [x]+ts)})"
            if isinstance(a, M.Tm_App):
                return f"({rec(a.fun)} {rec(a.arg)})"
            if isinstance(a, M.Tm_Inst):
                return f"({rec(a.fun)} [{rec(a.actual)}])"
            if isinstance(a, M.Tm_Proj):
                return f"({rec(a.fun)}.{self.labels[a.key]})"
            if isinstance(a, M.Tm_Let):
                bound = []
                p = show(a.pat, xs, ts, bound)
                return f"(let {p} = {rec(a.rhs)} in {show(a.body, bound+xs, ts)})"
            if isinstance(a, M.Pat_Bind):
                names.append(fresh("x"))
                return names[-1] + ": " + rec(a.ann)
            items = []
            while isinstance(a, (T.Ty_Field, M.Tm_Row, M.Pat_Pair)):
                key, item, a = a
                sep = ": " if isinstance(item, T.Ty) else " = "
                items.append(self.labels[key] + sep + rec(item))
            return "{" + ", ".join(items) + "}"
        return show(m, [], [])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("task", choices=["step", "one", "check"])
    parser.add_argument("source")
    parser.add_argument("target", nargs="?")
    parser.add_argument("--budget", type=int, default=10000)
    args = parser.parse_args()
    if (args.task == "step") != (args.target is None):
        parser.error("step takes one term, one and check take two")
    syntax = Syntax()
    try:
        m = syntax.parse(args.source)
        if args.task == "step":
            result = oracle.Animate(m)
            print("no step" if result.is_Stop else syntax.render(result.outcome))
        else:
            n = syntax.parse(args.target)
            if args.task == "one":
                print(oracle.One(m, n))
            else:
                if args.budget < 0:
                    answer, steps = oracle.UntilStop(m, n)
                else:
                    answer, steps = oracle.Check(m, n, args.budget)
                print(type(answer).__name__.split("_")[-1], steps, "steps")
    except ValueError as err:
        parser.error(str(err))
