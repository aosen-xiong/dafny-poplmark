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

  // A nested pattern binds two different types. The body selects the
  // second binder. Keeping this example typed guards against vacuous rules.
  lemma NestedLet()
  {
    var a := Arr(Top,Top);
    var id := Lam(Top,Ref(0));
    var inner := Row(2,id,Nil);
    var rest := Row(1,inner,Nil);
    var v := Row(0,Nil,rest);
    var q := Field(2,a,Empty);
    var r := Field(1,q,Empty);
    var s := Field(0,Empty,r);
    var p0 := Pair(2,Bind(a),Unit);
    var p1 := Pair(1,p0,Unit);
    var p := Pair(0,Bind(Empty),p1);
    assert Proper(p0) && Proper(p1) && Proper(p);
    assert Want(p0) == q && Want(p1) == r && Want(p) == s;
    assert Binds(p0) == [a] && Binds(p1) == [a] && Binds(p) == [Empty,a];
    assert Typed([],[],Nil,Empty,DNil);
    assert Typed([],[Top],Ref(0),Top,Use);
    assert Typed([],[],id,a,Abs(Use));
    var d0 := DRow(Abs(Use),DNil);
    var d1 := DRow(d0,DNil);
    var d := DRow(DNil,d1);
    assert Scoped(q,0) && Scoped(r,0) && Scoped(s,0);
    assert Typed([],[],inner,q,d0);
    assert Typed([],[],rest,r,d1);
    assert Typed([],[],v,s,d);
    assert Typed([],Binds(p)+[],Ref(1),a,Use);
    var m := Let(p,v,Ref(1));
    assert Typed([],[],m,a,DLet(d,Use));
    Progress(m,a,DLet(d,Use));
    var e := Preservation([],[],m,a,DLet(d,Use));
    assert Value(inner) && Value(rest) && Value(v);
    assert Find(v,0) == Next(Nil) && Find(v,1) == Next(inner);
    assert Find(inner,2) == Next(id);
    assert Terms(Ref(1),0,Fill(Lift(Nil,1))) == Ref(0);
    assert Terms(Ref(0),0,Fill(Lift(id,0))) == id;
    assert Apply(Bind(a),id,Ref(0),0) == Next(id);
    assert Apply(p0,inner,Ref(0),0) == Next(id);
    assert Apply(p1,v,Ref(0),0) == Next(id);
    assert Apply(p,v,Ref(1),0) == Next(id);
    assert Eval(m) == Next(id) && Typed([],[],id,a,e);
  }
}
