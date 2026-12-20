include "Part2B.dfy"
module RecordContexts {
  import opened Part1B
  import opened Part2B

  datatype E = Hole | OnLeft(inner: E, arg: Tm) | OnRight(v: Tm, inner: E)
             | OnType(inner: E, actual: Ty)

             | OnItem(l: nat, inner: E, rest: Tm) | OnRest(l: nat, v: Tm, inner: E)
             | OnProj(inner: E, l: nat) | OnLet(p: Pat, inner: E, body: Tm)

  ghost predicate Valid(k: E) {
    match k
    case Hole => true
    case OnLeft(e,_) => Valid(e)
    case OnRight(v,e) => Value(v) && Valid(e)
    case OnType(e,_) => Valid(e)
    case OnItem(_,e,_) => Valid(e)
    case OnRest(_,v,e) => Value(v) && Valid(e)
    case OnProj(e,_) => Valid(e)
    case OnLet(_,e,_) => Valid(e)
  }

  ghost function Put(k: E, m: Tm): Tm {
    match k
    case Hole => m
    case OnLeft(e,a) => App(Put(e,m),a)
    case OnRight(v,e) => App(v,Put(e,m))
    case OnType(e,x) => Inst(Put(e,m),x)
    case OnItem(l,e,r) => Row(l,Put(e,m),r)
    case OnRest(l,v,e) => Row(l,v,Put(e,m))
    case OnProj(e,l) => Proj(Put(e,m),l)
    case OnLet(p,e,b) => Let(p,Put(e,m),b)
  }

  ghost predicate Redex(m: Tm, n: Tm) {
    (m.Proj? && Value(m.fun) && Find(m.fun,m.key) == Next(n)) ||
    (m.Let? && Value(m.rhs) && Apply(m.pat,m.rhs,m.body,0) == Next(n)) ||
    (m.App? && m.fun.Lam? && Value(m.arg) && n == Terms(m.fun.body,0,Fill(m.arg))) ||
    (m.Inst? && m.fun.Gen? && n == Types(m.fun.body,Pop(m.actual)))
  }

  lemma ContextEval(k: E, m: Tm, n: Tm)
    requires Valid(k) && Redex(m,n)
    ensures !Value(Put(k,m)) && Eval(Put(k,m)) == Next(Put(k,n))
    decreases k
  {
    if !k.Hole? { ContextEval(k.inner,m,n); }
  }

  lemma Decompose(t: Tm) returns (k: E, m: Tm, n: Tm)
    requires Eval(t).Next?
    ensures Valid(k) && Redex(m,n)
    ensures t == Put(k,m) && Eval(t).outcome == Put(k,n)
    decreases t
  {
    if t.Row? && !Value(t.item) {
      k,m,n := Decompose(t.item);
      k := OnItem(t.key,k,t.rest);
    } else if t.Row? {
      k,m,n := Decompose(t.rest);
      k := OnRest(t.key,t.item,k);
    } else if t.Proj? && !Value(t.fun) {
      k,m,n := Decompose(t.fun);
      k := OnProj(k,t.key);
    } else if t.Let? && !Value(t.rhs) {
      k,m,n := Decompose(t.rhs);
      k := OnLet(t.pat,k,t.body);
    } else if t.App? && !Value(t.fun) {
      k,m,n := Decompose(t.fun);
      k := OnLeft(k,t.arg);
    } else if t.App? && !Value(t.arg) {
      k,m,n := Decompose(t.arg);
      k := OnRight(t.fun,k);
    } else if t.Inst? && !t.fun.Gen? {
      k,m,n := Decompose(t.fun);
      k := OnType(k,t.actual);
    } else {
      k,m,n := Hole,t,Eval(t).outcome;
    }
  }

  lemma PreservationCtx(g: Ctx, r: Ctx, k: E, m: Tm, n: Tm, t: Ty, d: Der)
      returns (e: Der)
    requires Typed(g,r,Put(k,m),t,d) && Valid(k) && Redex(m,n)
    ensures Typed(g,r,Put(k,n),t,e)
  {
    ContextEval(k,m,n);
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

}
