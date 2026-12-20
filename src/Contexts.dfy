include "Part2A.dfy"
module Contexts {
  import opened Part1A
  import opened Part2A

  datatype E = Hole | OnLeft(inner: E, arg: Tm) | OnRight(v: Tm, inner: E)
             | OnType(inner: E, actual: Ty)

  ghost predicate Valid(k: E) {
    match k
    case Hole => true
    case OnLeft(e,_) => Valid(e)
    case OnRight(v,e) => Value(v) && Valid(e)
    case OnType(e,_) => Valid(e)
  }

  ghost function Put(k: E, m: Tm): Tm {
    match k
    case Hole => m
    case OnLeft(e,a) => App(Put(e,m),a)
    case OnRight(v,e) => App(v,Put(e,m))
    case OnType(e,x) => Inst(Put(e,m),x)
  }

  ghost predicate Redex(m: Tm, n: Tm) {
    (m.App? && m.fun.Lam? && Value(m.arg) && n == Terms(m.fun.body,0,Fill(m.arg))) ||
    (m.Inst? && m.fun.Gen? && n == Types(m.fun.body,Pop(m.actual)))
  }

  lemma ContextStep(k: E, m: Tm, n: Tm)
    requires Valid(k) && Redex(m,n)
    ensures !Value(Put(k,m)) && Step(Put(k,m)) == Next(Put(k,n))
    decreases k
  {
    if !k.Hole? { ContextStep(k.inner,m,n); }
  }

  lemma Decompose(t: Tm) returns (k: E, m: Tm, n: Tm)
    requires Step(t).Next?
    ensures Valid(k) && Redex(m,n)
    ensures t == Put(k,m) && Step(t).outcome == Put(k,n)
    decreases t
  {
    if t.App? && !Value(t.fun) {
      k,m,n := Decompose(t.fun);
      k := OnLeft(k,t.arg);
    } else if t.App? && !Value(t.arg) {
      k,m,n := Decompose(t.arg);
      k := OnRight(t.fun,k);
    } else if t.Inst? && !t.fun.Gen? {
      k,m,n := Decompose(t.fun);
      k := OnType(k,t.actual);
    } else {
      k,m,n := Hole,t,Step(t).outcome;
    }
  }

  lemma PreservationCtx(g: Ctx, r: Ctx, k: E, m: Tm, n: Tm, t: Ty, d: Der)
      returns (e: Der)
    requires Typed(g,r,Put(k,m),t,d) && Valid(k) && Redex(m,n)
    ensures Typed(g,r,Put(k,n),t,e)
  {
    ContextStep(k,m,n);
    e := Preservation(g,r,Put(k,m),t,d);
  }

  lemma ProgressCtx(t: Tm, a: Ty, d: Der) returns (k: E, m: Tm, n: Tm)
    requires Typed([],[],t,a,d)
    ensures Value(t) || (Valid(k) && Redex(m,n) && t == Put(k,m))
  {
    Progress(t,a,d);
    if Value(t) { return Hole,t,t; }
    k,m,n := Decompose(t);
  }

  // (ΛX<:Top. λx:X. x) [Top] (λy:Top. y) takes exactly two steps.
  lemma PolyId()
  {
    var a := Arr(Top,Top);
    var v := Lam(Top,Ref(0));
    var b := Arr(Var(0),Var(0));
    var id := Gen(Top,Lam(Var(0),Ref(0)));
    var m := Inst(id,Top);
    var t := App(m,v);
    Extend([],Top);
    assert Env([],Push()) == [];
    assert Typed([Top],[Var(0)],Ref(0),Var(0),Use);
    assert Typed([Top],[],id.body,b,Abs(Use));
    assert Typed([],[],id,All(Top,b),Tabs(Abs(Use)));
    assert Act(Var(0),Pop(Top)) == Top;
    assert Act(b,Pop(Top)) == a;
    var u := Spec(Top,b,Tabs(Abs(Use)),ToTop);
    assert Typed([],[],m,a,u);
    assert Typed([],[Top],Ref(0),Top,Use);
    assert Typed([],[],v,a,Abs(Use));
    var w := Cast(a,Abs(Use),ToTop);
    assert Typed([],[],v,Top,w);
    var d := Call(Top,u,w);
    assert Typed([],[],t,Top,d);
    assert Types(Ref(0),Pop(Top)) == Ref(0);
    assert Types(id.body,Pop(Top)) == v;
    assert Redex(m,v);
    var e := PreservationCtx([],[],OnLeft(Hole,v),m,v,Top,d);
    assert Typed([],[],App(v,v),Top,e);
    assert Redex(App(v,v),v);
    var f := PreservationCtx([],[],Hole,App(v,v),v,Top,e);
    assert Typed([],[],v,Top,f) && Value(v) && Step(v) == Stop;
  }

  lemma CaptureChecks()
  {
    assert Terms(Ref(1),1,Fill(Ref(1))) == Ref(1);
    assert Terms(Lam(Top,Ref(1)),0,Fill(Ref(0))) == Lam(Top,Ref(1));
    var v := Lam(Var(0),Ref(0));
    assert Types(v,Push()) == Lam(Var(1),Ref(0));
    assert Terms(Gen(Top,Ref(0)),0,Fill(v)) == Gen(Top,Lam(Var(1),Ref(0)));
    assert Act(All(Top,Var(1)),Pop(Var(0))) == All(Top,Var(1));
  }
}
