include "Part1B.dfy"
module Part2B {
  import opened Part1B

  type MapT = nat -> Ty
  function Up(f: MapT): MapT {
    (i: nat) => if i == 0 then Var(0) else Shift(f(i-1),0,1)
  }
  function Pop(x: Ty): MapT {
    (i: nat) => if i == 0 then x else Var(i-1)
  }
  function Push(): MapT { (i: nat) => Var(i+1) }

  function Act(t: Ty, f: MapT): Ty {
    match t
    case Top => Top
    case Var(i) => f(i)
    case Arr(a,b) => Arr(Act(a,f),Act(b,f))
    case Empty => Empty
    case Field(l,a,b) => Field(l,Act(a,f),Act(b,f))
    case All(a,b) => All(Act(a,f),Act(b,Up(f)))
  }

  lemma Move(t: Ty, f: MapT, h: MapT, c: nat)
    requires forall i: nat :: h(if i < c then i else i+1) == Shift(f(i),c,1)
    ensures Act(Shift(t,c,1),h) == Shift(Act(t,f),c,1)
    decreases t
  {
    match t
    case Top =>
    case Var(i) => assert h(if i < c then i else i+1) == Shift(f(i),c,1);
    case Arr(a,b) => Move(a,f,h,c); Move(b,f,h,c);
    case Empty => 
    case Field(l,a,b) => Move(a,f,h,c); Move(b,f,h,c);
    case All(a,b) =>
      Move(a,f,h,c);
      forall i: nat
        ensures Up(h)(if i < c+1 then i else i+1) == Shift(Up(f)(i),c+1,1)
      {
        if i > 0 {
          assert h(if i-1 < c then i-1 else i) == Shift(f(i-1),c,1);
          ShiftLaw(f(i-1),0,1,c+1);
        }
      }
      Move(b,Up(f),Up(h),c+1);
  }

  lemma Square(t: Ty, f: MapT, g: MapT, h: MapT, k: MapT)
    requires forall i: nat :: Act(f(i),g) == Act(h(i),k)
    ensures Act(Act(t,f),g) == Act(Act(t,h),k)
    decreases t
  {
    match t
    case Top =>
    case Var(i) =>
    case Arr(a,b) => Square(a,f,g,h,k); Square(b,f,g,h,k);
    case Empty => 
    case Field(l,a,b) => Square(a,f,g,h,k); Square(b,f,g,h,k);
    case All(a,b) =>
      Square(a,f,g,h,k);
      forall i: nat
        ensures Act(Up(f)(i),Up(g)) == Act(Up(h)(i),Up(k))
      {
        if i > 0 {
          Move(f(i-1),g,Up(g),0);
          Move(h(i-1),k,Up(k),0);
        }
      }
      Square(b,Up(f),Up(g),Up(h),Up(k));
  }

  lemma Cancel(t: Ty, f: MapT, c: nat)
    requires forall i: nat :: f(if i < c then i else i+1) == Var(i)
    ensures Act(Shift(t,c,1),f) == t
    decreases t
  {
    match t
    case Top =>
    case Var(i) => assert f(if i < c then i else i+1) == Var(i);
    case Arr(a,b) => Cancel(a,f,c); Cancel(b,f,c);
    case Empty => 
    case Field(l,a,b) => Cancel(a,f,c); Cancel(b,f,c);
    case All(a,b) =>
      Cancel(a,f,c);
      forall i: nat
        ensures Up(f)(if i < c+1 then i else i+1) == Var(i)
      {
        if i > 0 { assert f(if i-1 < c then i-1 else i) == Var(i-1); }
      }
      Cancel(b,Up(f),c+1);
  }

  lemma Instantiate(t: Ty, x: Ty, f: MapT)
    ensures Act(Act(t,Pop(x)),f) == Act(Act(t,Up(f)),Pop(Act(x,f)))
  {
    forall i: nat
      ensures Act(Pop(x)(i),f) == Act(Up(f)(i),Pop(Act(x,f)))
    {
      if i > 0 { Cancel(f(i-1),Pop(Act(x,f)),0); }
    }
    Square(t,Pop(x),f,Up(f),Pop(Act(x,f)));
  }

  ghost predicate Le(h: Ctx, a: Ty, b: Ty) { exists p: Proof :: Sub(h,a,b,p) }
  ghost predicate Morph(g: Ctx, h: Ctx, f: MapT) {
    Ok(g) && Ok(h) &&
    forall i: nat | i < |g| :: Le(h,f(i),Act(Lookup(g,i),f))
  }

  lemma Bound(g: Ctx, i: nat)
    requires Ok(g) && i < |g|
    ensures Sub(g,Var(i),Lookup(g,i),Promote(Identity(Lookup(g,i))))
  {
    LookupScoped(g,i);
    Reflexivity(g,Lookup(g,i));
  }

  lemma Older(g: Ctx, x: Ty, i: nat)
    requires i < |g|
    ensures Lookup([x]+g,i+1) == Shift(Lookup(g,i),0,1)
  {
    assert ([x]+g)[i+1] == g[i];
    ShiftLaw(g[i],0,i+1,0);
  }

  lemma Under(g: Ctx, h: Ctx, f: MapT, x: Ty)
    requires Morph(g,h,f) && Scoped(x,|g|) && Scoped(Act(x,f),|h|)
    ensures Morph([x]+g,[Act(x,f)]+h,Up(f))
  {
    var y := Act(x,f);
    Extend(g,x); Extend(h,y);
    forall i: nat | i < |[x]+g|
      ensures Le([y]+h,Up(f)(i),Act(Lookup([x]+g,i),Up(f)))
    {
      if i == 0 {
        Move(x,f,Up(f),0);
        Bound([y]+h,0);
        assert Sub([y]+h,Up(f)(i),Act(Lookup([x]+g,i),Up(f)),Promote(Identity(Lookup([y]+h,0))));
        assert Lookup([y]+h,0) == Act(Lookup([x]+g,0),Up(f));
      } else {
        var j := i-1;
        var p :| Sub(h,f(j),Act(Lookup(g,j),f),p);
        Weaken(h,f(j),Act(Lookup(g,j),f),p,0,y);
        Older(g,x,j);
        Move(Lookup(g,j),f,Up(f),0);
        assert Sub([y]+h,Up(f)(i),Act(Lookup([x]+g,i),Up(f)),p);
      }
    }
  }

  lemma ActKey(t: Ty, f: MapT, l: nat, n: nat)
    requires Record(t) && Scoped(t,n)
    ensures Record(Act(t,f)) == Record(t)
    ensures Has(Act(t,f),l) == Has(t,l)
    ensures Has(t,l) ==> Get(Act(t,f),l) == Act(Get(t,l),f)
    decreases t
  {
    if t.Field? { ActKey(t.tail,f,l,n); }
  }

  lemma MapScope(g: Ctx, h: Ctx, f: MapT, t: Ty)
    requires Morph(g,h,f) && Scoped(t,|g|)
    ensures Scoped(Act(t,f),|h|)
    decreases t
  {
    match t
    case Top =>
    case Var(i) =>
      var p :| Sub(h,f(i),Act(Lookup(g,i),f),p);
    case Arr(a,b) => MapScope(g,h,f,a); MapScope(g,h,f,b);
    case Empty => 
    case Field(l,a,b) => MapScope(g,h,f,a); MapScope(g,h,f,b); ActKey(b,f,l,|g|);
    case All(a,b) =>
      MapScope(g,h,f,a);
      Under(g,h,f,a);
      MapScope([a]+g,[Act(a,f)]+h,Up(f),b);
  }

  lemma MapSub(g: Ctx, h: Ctx, f: MapT, s: Ty, t: Ty, d: Proof) returns (e: Proof)
    requires Morph(g,h,f) && Sub(g,s,t,d)
    ensures Sub(h,Act(s,f),Act(t,f),e)
    decreases d
  {
    MapScope(g,h,f,s); MapScope(g,h,f,t);
    match d
    case ToTop => e := ToTop;
    case ReflVar =>
      Reflexivity(h,Act(s,f));
      e := Identity(Act(s,f));
    case Promote(p) =>
      var a :| Sub(h,f(s.i),Act(Lookup(g,s.i),f),a);
      var b := MapSub(g,h,f,Lookup(g,s.i),t,p);
      e := Trans(h,f(s.i),Act(Lookup(g,s.i),f),Act(t,f),a,b);
    case Arrow(a,b) =>
      var u := MapSub(g,h,f,t.dom,s.dom,a);
      var v := MapSub(g,h,f,s.cod,t.cod,b);
      e := Arrow(u,v);
    case Done =>
      ActKey(s,f,0,|g|);
      e := Done;
    case Step(a,b) =>
      ActKey(s,f,t.key,|g|);
      var u := MapSub(g,h,f,Get(s,t.key),t.ty,a);
      var v := MapSub(g,h,f,s,t.tail,b);
      e := Step(u,v);
    case Forall(a,b) =>
      var u := MapSub(g,h,f,t.bound,s.bound,a);
      Under(g,h,f,t.bound);
      var v := MapSub([t.bound]+g,[Act(t.bound,f)]+h,Up(f),s.body,t.body,b);
      e := Forall(u,v);
  }

  lemma Plug(g: Ctx, a: Ty, x: Ty, p: Proof)
    requires Sub(g,x,a,p)
    ensures Morph([a]+g,g,Pop(x))
  {
    Extend(g,a);
    forall i: nat | i < |[a]+g|
      ensures Le(g,Pop(x)(i),Act(Lookup([a]+g,i),Pop(x)))
    {
      if i == 0 {
        Cancel(a,Pop(x),0);
        assert Sub(g,Pop(x)(i),Act(Lookup([a]+g,i),Pop(x)),p);
      } else {
        Older(g,a,i-1);
        Cancel(Lookup(g,i-1),Pop(x),0);
        Bound(g,i-1);
        assert Act(Lookup([a]+g,i),Pop(x)) == Lookup(g,i-1);
      }
    }
  }

  // The recursive calls below supply the induction hypotheses for the lifted map.
  lemma {:induction false} PushAct(t: Ty, f: MapT, c: nat)
    requires forall i: nat {:trigger f(i)} :: f(i) == (if i < c then Var(i) else Var(i+1))
    ensures Act(t,f) == Shift(t,c,1)
    decreases t
  {
    match t
    case Top =>
    case Var(i) =>
    case Arr(a,b) => PushAct(a,f,c); PushAct(b,f,c);
    case Empty => 
    case Field(l,a,b) => PushAct(a,f,c); PushAct(b,f,c);
    case All(a,b) =>
      PushAct(a,f,c);
      forall i: nat
        ensures Up(f)(i) == (if i < c+1 then Var(i) else Var(i+1))
      {
        if i > 0 { assert f(i-1) == (if i-1 < c then Var(i-1) else Var(i)); }
      }
      PushAct(b,Up(f),c+1);
  }

  lemma PushMorph(g: Ctx, a: Ty)
    requires Ok(g) && Scoped(a,|g|)
    ensures Morph(g,[a]+g,Push())
  {
    Extend(g,a);
    forall i: nat | i < |g|
      ensures Le([a]+g,Push()(i),Act(Lookup(g,i),Push()))
    {
      PushAct(Lookup(g,i),Push(),0);
      Older(g,a,i);
      Bound([a]+g,i+1);
    }
  }

  // Separate de Bruijn namespaces. Term assumptions are expressed
  // relative to the current type context, including under type binders.
  datatype Tm = Ref(j: nat) | Lam(ann: Ty, body: Tm) | App(fun: Tm, arg: Tm)
              | Gen(ann: Ty, body: Tm) | Inst(fun: Tm, actual: Ty)
              | Nil | Row(key: nat, item: Tm, rest: Tm) | Proj(fun: Tm, key: nat)
              | Let(pat: Pat, rhs: Tm, body: Tm)
  datatype Pat = Bind(ann: Ty) | Unit | Pair(key: nat, first: Pat, more: Pat)

  function Want(p: Pat): Ty {
    match p
    case Bind(x) => x
    case Unit => Empty
    case Pair(l,a,b) => Field(l,Want(a),Want(b))
  }

  predicate Proper(p: Pat) {
    !p.Pair? || (!p.more.Bind? && Proper(p.first) && Proper(p.more))
  }

  function Binds(p: Pat): Ctx {
    match p
    case Bind(x) => [x]
    case Unit => []
    case Pair(_,a,b) => Binds(a)+Binds(b)
  }

  function PatAct(p: Pat, f: MapT): Pat {
    match p
    case Bind(x) => Bind(Act(x,f))
    case Unit => Unit
    case Pair(l,a,b) => Pair(l,PatAct(a,f),PatAct(b,f))
  }

  datatype Der = Use | Abs(d: Der) | Call(dom: Ty, left: Der, right: Der)
               | Tabs(d: Der) | Spec(bound: Ty, cod: Ty, d: Der, p: Proof)
               | Cast(src: Ty, d: Der, p: Proof)

               | DNil | DRow(first: Der, more: Der) | DProj(rec: Ty, d: Der)
               | DLet(left: Der, right: Der)

  ghost predicate Raw(d: Der) { d.DNil? || d.DRow? }

  ghost function Env(r: Ctx, f: MapT): Ctx {
    seq(|r|, i requires 0 <= i < |r| => Act(r[i],f))
  }

  ghost predicate Typed(g: Ctx, r: Ctx, m: Tm, t: Ty, d: Der)
    decreases d
  {
    Ok(g) && Scoped(t,|g|) &&
    (match d
     case Use => m.Ref? && m.j < |r| && r[m.j] == t
     case Abs(a) =>
       m.Lam? && t.Arr? && m.ann == t.dom &&
       Typed(g,[m.ann]+r,m.body,t.cod,a)
     case Call(x,a,b) =>
       m.App? && Typed(g,r,m.fun,Arr(x,t),a) && Typed(g,r,m.arg,x,b)
     case Tabs(a) =>
       m.Gen? && t.All? && m.ann == t.bound &&
       Typed([m.ann]+g,Env(r,Push()),m.body,t.body,a)
     case Spec(x,y,a,p) =>
       m.Inst? && Typed(g,r,m.fun,All(x,y),a) &&
       Sub(g,m.actual,x,p) && t == Act(y,Pop(m.actual))
     case DNil => m.Nil? && t.Empty?
     case DRow(a,b) =>
       m.Row? && t.Field? && m.key == t.key && Raw(b) &&
       Typed(g,r,m.item,t.ty,a) && Typed(g,r,m.rest,t.tail,b)
     case DProj(q,a) =>
       m.Proj? && Has(q,m.key) && t == Get(q,m.key) && Typed(g,r,m.fun,q,a)
     case DLet(a,b) =>
       m.Let? && Proper(m.pat) && Typed(g,r,m.rhs,Want(m.pat),a) &&
       Typed(g,Binds(m.pat)+r,m.body,t,b)
     case Cast(x,a,p) => Typed(g,r,m,x,a) && Sub(g,x,t,p)
    )
  }

  function Types(m: Tm, f: MapT): Tm {
    match m
    case Ref(_) => m
    case Lam(x,b) => Lam(Act(x,f),Types(b,f))
    case Gen(x,b) => Gen(Act(x,f),Types(b,Up(f)))
    case App(a,b) => App(Types(a,f),Types(b,f))
    case Nil => Nil
    case Row(l,a,b) => Row(l,Types(a,f),Types(b,f))
    case Proj(a,l) => Proj(Types(a,f),l)
    case Let(p,a,b) => Let(PatAct(p,f),Types(a,f),Types(b,f))
    case Inst(a,x) => Inst(Types(a,f),Act(x,f))
  }

  lemma EnvHead(x: Ty, r: Ctx, f: MapT)
    ensures Env([x]+r,f) == [Act(x,f)]+Env(r,f)
  {
    forall i: nat | i < |r|
      ensures Env([x]+r,f)[i+1] == Env(r,f)[i]
    {
      assert ([x]+r)[i+1] == r[i];
      assert Env([x]+r,f)[i+1] == Env(r,f)[i];
    }
  }

  lemma EnvUnder(r: Ctx, f: MapT)
    ensures Env(Env(r,Push()),Up(f)) == Env(Env(r,f),Push())
  {
    forall i: nat | i < |r|
      ensures Env(Env(r,Push()),Up(f))[i] == Env(Env(r,f),Push())[i]
    {
      PushAct(r[i],Push(),0);
      Move(r[i],f,Up(f),0);
      PushAct(Act(r[i],f),Push(),0);
    }
  }

  lemma EnvPop(r: Ctx, x: Ty)
    ensures Env(Env(r,Push()),Pop(x)) == r
  {
    forall i: nat | i < |r|
      ensures Env(Env(r,Push()),Pop(x))[i] == r[i]
    {
      PushAct(r[i],Push(),0);
      Cancel(r[i],Pop(x),0);
    }
  }

  lemma EnvCat(a: Ctx, b: Ctx, f: MapT)
    ensures Env(a+b,f) == Env(a,f)+Env(b,f)
  {
    forall i: nat | i < |a+b|
      ensures Env(a+b,f)[i] == (Env(a,f)+Env(b,f))[i]
    {
      if i < |a| { assert (a+b)[i] == a[i]; }
      else { assert (a+b)[i] == b[i-|a|]; }
    }
  }

  lemma PatternMap(p: Pat, f: MapT)
    ensures Want(PatAct(p,f)) == Act(Want(p),f)
    ensures Proper(p) ==> Proper(PatAct(p,f))
    ensures Binds(PatAct(p,f)) == Env(Binds(p),f)
    decreases p
  {
    if p.Pair? {
      PatternMap(p.first,f); PatternMap(p.more,f);
      EnvCat(Binds(p.first),Binds(p.more),f);
    } else if p.Bind? { EnvHead(p.ann,[],f); }
  }

  lemma TypeSubst(g: Ctx, r: Ctx, m: Tm, t: Ty, d: Der, h: Ctx, f: MapT)
      returns (e: Der)
    requires Typed(g,r,m,t,d) && Morph(g,h,f)
    ensures Raw(d) ==> Raw(e)
    ensures Typed(h,Env(r,f),Types(m,f),Act(t,f),e)
    decreases d
  {
    MapScope(g,h,f,t);
    match d
    case Use => e := Use;
    case Abs(a) =>
      EnvHead(m.ann,r,f);
      var u := TypeSubst(g,[m.ann]+r,m.body,t.cod,a,h,f);
      e := Abs(u);
    case Call(x,a,b) =>
      var u := TypeSubst(g,r,m.fun,Arr(x,t),a,h,f);
      var v := TypeSubst(g,r,m.arg,x,b,h,f);
      e := Call(Act(x,f),u,v);
    case Tabs(a) =>
      Under(g,h,f,m.ann);
      EnvUnder(r,f);
      var u := TypeSubst([m.ann]+g,Env(r,Push()),m.body,t.body,a,[Act(m.ann,f)]+h,Up(f));
      e := Tabs(u);
    case Spec(x,y,a,p) =>
      var u := TypeSubst(g,r,m.fun,All(x,y),a,h,f);
      var v := MapSub(g,h,f,m.actual,x,p);
      Instantiate(y,m.actual,f);
      e := Spec(Act(x,f),Act(y,Up(f)),u,v);
    case DNil => e := DNil;
    case DRow(a,b) =>
      var u := TypeSubst(g,r,m.item,t.ty,a,h,f);
      var v := TypeSubst(g,r,m.rest,t.tail,b,h,f);
      e := DRow(u,v);
    case DProj(q,a) =>
      ActKey(q,f,m.key,|g|);
      var u := TypeSubst(g,r,m.fun,q,a,h,f);
      e := DProj(Act(q,f),u);
    case DLet(a,b) =>
      PatternMap(m.pat,f);
      EnvCat(Binds(m.pat),r,f);
      var u := TypeSubst(g,r,m.rhs,Want(m.pat),a,h,f);
      var v := TypeSubst(g,Binds(m.pat)+r,m.body,t,b,h,f);
      e := DLet(u,v);
    case Cast(x,a,p) =>
      var u := TypeSubst(g,r,m,x,a,h,f);
      var v := MapSub(g,h,f,x,t,p);
      e := Cast(Act(x,f),u,v);
  }

  datatype Edit = Gap | Fill(v: Tm)
  function At(j: nat, c: nat, op: Edit): Tm {
    if j < c then Ref(j)
    else if op.Gap? then Ref(j+1)
    else if j == c then op.v else Ref(j-1)
  }

  function Terms(m: Tm, c: nat, op: Edit): Tm
    decreases op.Fill?, 0, m
  {
    match m
    case Ref(j) => At(j,c,op)
    case Lam(x,b) =>
      Lam(x,Terms(b,c+1,if op.Gap? then Gap else Fill(Terms(op.v,0,Gap))))
    case Gen(x,b) =>
      Gen(x,Terms(b,c,if op.Gap? then Gap else Fill(Types(op.v,Push()))))
    case App(a,b) => App(Terms(a,c,op),Terms(b,c,op))
    case Nil => Nil
    case Row(l,a,b) => Row(l,Terms(a,c,op),Terms(b,c,op))
    case Proj(a,l) => Proj(Terms(a,c,op),l)
    case Let(p,a,b) =>
      Let(p,Terms(a,c,op),Terms(b,c+|Binds(p)|,if op.Gap? then Gap else Fill(Lift(op.v,|Binds(p)|))))
    case Inst(a,x) => Inst(Terms(a,c,op),x)
  }

  function Lift(v: Tm, n: nat): Tm
    decreases false, 1, n
  { if n == 0 then v else Terms(Lift(v,n-1),0,Gap) }

  lemma SlotMany(r: Ctx, c: nat, x: Ty, ys: Ctx)
    requires c <= |r|
    ensures Slot(ys+r,c+|ys|,x) == ys+Slot(r,c,x)
  {
    assert (ys+r)[..c+|ys|] == ys+r[..c];
    assert (ys+r)[c+|ys|..] == r[c..];
  }

  lemma LiftTyped(g: Ctx, r: Ctx, v: Tm, x: Ty, w: Der, ys: Ctx) returns (z: Der)
    requires Typed(g,r,v,x,w)
    ensures Typed(g,ys+r,Lift(v,|ys|),x,z)
    decreases false, 1, |ys|
  {
    if |ys| == 0 { assert ys+r == r; return w; }
    var u := LiftTyped(g,r,v,x,w,ys[1..]);
    assert Slot(ys[1..]+r,0,ys[0]) == ys+r;
    z := TermSubst(g,ys[1..]+r,Lift(v,|ys|-1),x,u,0,ys[0],Gap,Use);
  }

  // r is the shorter environment. Gap inserts x, Fill discharges x.
  ghost function Slot(r: Ctx, c: nat, x: Ty): Ctx
    requires c <= |r|
  { r[..c]+[x]+r[c..] }

  lemma SlotHead(r: Ctx, c: nat, x: Ty, y: Ty)
    requires c <= |r|
    ensures Slot([y]+r,c+1,x) == [y]+Slot(r,c,x)
  {
    assert ([y]+r)[..c+1] == [y]+r[..c];
    assert ([y]+r)[c+1..] == r[c..];
  }

  lemma SlotPush(r: Ctx, c: nat, x: Ty)
    requires c <= |r|
    ensures Env(Slot(r,c,x),Push()) == Slot(Env(r,Push()),c,Act(x,Push()))
  {
    forall i: nat | i <= |r|
      ensures Env(Slot(r,c,x),Push())[i] == Slot(Env(r,Push()),c,Act(x,Push()))[i]
    {
      if i < c { assert Slot(r,c,x)[i] == r[i]; }
      else if i > c { assert Slot(r,c,x)[i] == r[i-1]; }
    }
  }

  lemma TermSubst(g: Ctx, r: Ctx, m: Tm, t: Ty, d: Der,
                  c: nat, x: Ty, op: Edit, w: Der) returns (e: Der)
    requires c <= |r|
    requires Typed(g,if op.Gap? then r else Slot(r,c,x),m,t,d)
    requires op.Fill? ==> Typed(g,r,op.v,x,w)
    ensures Typed(g,if op.Gap? then Slot(r,c,x) else r,Terms(m,c,op),t,e)
    ensures Raw(d) ==> Raw(e)
    decreases op.Fill?, 0, d
  {
    match d
    case Use =>
      if op.Fill? && m.j == c {
        assert Slot(r,c,x)[c] == x;
        e := w;
      } else {
        if m.j < c { assert Slot(r,c,x)[m.j] == r[m.j]; }
        else if op.Gap? { assert Slot(r,c,x)[m.j+1] == r[m.j]; }
        else { assert Slot(r,c,x)[m.j] == r[m.j-1]; }
        e := Use;
      }
    case Abs(a) =>
      SlotHead(r,c,x,m.ann);
      var edit := op;
      var z := w;
      if op.Fill? {
        assert Slot(r,0,m.ann) == [m.ann]+r;
        z := TermSubst(g,r,op.v,x,w,0,m.ann,Gap,Use);
        edit := Fill(Terms(op.v,0,Gap));
      }
      var u := TermSubst(g,[m.ann]+r,m.body,t.cod,a,c+1,x,edit,z);
      e := Abs(u);
    case Tabs(a) =>
      SlotPush(r,c,x);
      var edit := op;
      var z := w;
      if op.Fill? {
        PushMorph(g,m.ann);
        z := TypeSubst(g,r,op.v,x,w,[m.ann]+g,Push());
        edit := Fill(Types(op.v,Push()));
      }
      var u := TermSubst([m.ann]+g,Env(r,Push()),m.body,t.body,a,c,Act(x,Push()),edit,z);
      e := Tabs(u);
    case Call(y,a,b) =>
      var u := TermSubst(g,r,m.fun,Arr(y,t),a,c,x,op,w);
      var v := TermSubst(g,r,m.arg,y,b,c,x,op,w);
      e := Call(y,u,v);
    case Spec(y,z,a,p) =>
      var u := TermSubst(g,r,m.fun,All(y,z),a,c,x,op,w);
      e := Spec(y,z,u,p);
    case DNil => e := DNil;
    case DRow(a,b) =>
      var u := TermSubst(g,r,m.item,t.ty,a,c,x,op,w);
      var v := TermSubst(g,r,m.rest,t.tail,b,c,x,op,w);
      e := DRow(u,v);
    case DProj(q,a) =>
      var u := TermSubst(g,r,m.fun,q,a,c,x,op,w);
      e := DProj(q,u);
    case DLet(a,b) =>
      var ys := Binds(m.pat);
      SlotMany(r,c,x,ys);
      var edit := op;
      var z := w;
      if op.Fill? {
        z := LiftTyped(g,r,op.v,x,w,ys);
        edit := Fill(Lift(op.v,|ys|));
      }
      var u := TermSubst(g,r,m.rhs,Want(m.pat),a,c,x,op,w);
      var v := TermSubst(g,ys+r,m.body,t,b,c+|ys|,x,edit,z);
      e := DLet(u,v);
    case Cast(y,a,p) =>
      var u := TermSubst(g,r,m,y,a,c,x,op,w);
      e := Cast(y,u,p);
  }

  predicate Value(m: Tm) {
    m.Lam? || m.Gen? || m.Nil? ||
    (m.Row? && Value(m.item) && (m.rest.Nil? || m.rest.Row?) && Value(m.rest))
  }

  datatype Result = Stop | Next(outcome: Tm)

  function Find(v: Tm, l: nat): Result {
    if !v.Row? then Stop
    else if v.key == l then Next(v.item) else Find(v.rest,l)
  }

  // k counts the bindings still to be removed after this pattern.
  function Apply(p: Pat, v: Tm, b: Tm, k: nat): Result {
    if p.Bind? then Next(Terms(b,0,Fill(Lift(v,k))))
    else if !(v.Nil? || v.Row?) then Stop
    else if p.Unit? then Next(b)
    else if !Find(v,p.key).Next? then Stop
    else
      var a := Apply(p.first,Find(v,p.key).outcome,b,k+|Binds(p.more)|);
      if a.Stop? then Stop else Apply(p.more,v,a.outcome,k)
  }
  // Left-to-right call by value. Stop includes both values and stuck terms.
  function Eval(m: Tm): Result {
    if m.Row? then
      if !Value(m.item) then
        var a := Eval(m.item);
        if a.Stop? then Stop else Next(Row(m.key,a.outcome,m.rest))
      else
        var b := Eval(m.rest);
        if b.Stop? then Stop else Next(Row(m.key,m.item,b.outcome))
    else if m.Proj? then
      if Value(m.fun) then Find(m.fun,m.key)
      else
        var a := Eval(m.fun);
        if a.Stop? then Stop else Next(Proj(a.outcome,m.key))
    else if m.Let? then
      if Value(m.rhs) then Apply(m.pat,m.rhs,m.body,0)
      else
        var a := Eval(m.rhs);
        if a.Stop? then Stop else Next(Let(m.pat,a.outcome,m.body))
    else
    if m.App? then
      if !Value(m.fun) then
        match Eval(m.fun) {
          case Stop => Stop
          case Next(n) => Next(App(n,m.arg))
        }
      else if !Value(m.arg) then
        match Eval(m.arg) {
          case Stop => Stop
          case Next(n) => Next(App(m.fun,n))
        }
      else if m.fun.Lam? then Next(Terms(m.fun.body,0,Fill(m.arg)))
      else Stop
    else if m.Inst? then
      if m.fun.Gen? then Next(Types(m.fun.body,Pop(m.actual)))
      else
        match Eval(m.fun) {
          case Stop => Stop
          case Next(n) => Next(Inst(n,m.actual))
        }
    else Stop
  }

  // Strip any number of T-Sub nodes, composing their derivations.
  lemma Invert(g: Ctx, r: Ctx, m: Tm, t: Ty, d: Der)
      returns (s: Ty, a: Der, p: Proof)
    requires Value(m) && Typed(g,r,m,t,d)
    ensures Typed(g,r,m,s,a) && !a.Cast? && Sub(g,s,t,p)
    ensures Record(t) ==> Record(s) && Raw(a) && (m.Nil? || m.Row?)
    ensures m.Lam? ==> s.Arr? && a.Abs?
    ensures m.Gen? ==> s.All? && a.Tabs?
    ensures t.Arr? ==> m.Lam? && p.Arrow?
    ensures t.All? ==> m.Gen? && p.Forall?
    decreases d
  {
    if d.Cast? {
      var q: Proof;
      s,a,q := Invert(g,r,m,d.src,d.d);
      p := Trans(g,s,d.src,t,q,d.p);
    } else {
      Reflexivity(g,t);
      s,a,p := t,d,Identity(t);
    }
  }

  lemma RawSelect(g: Ctx, r: Ctx, v: Tm, s: Ty, a: Der, l: nat) returns (z: Der)
    requires Value(v) && Typed(g,r,v,s,a) && Raw(a) && Has(s,l)
    ensures Find(v,l).Next? && Value(Find(v,l).outcome)
    ensures Typed(g,r,Find(v,l).outcome,Get(s,l),z)
    decreases a
  {
    if s.key == l { return a.first; }
    z := RawSelect(g,r,v.rest,s.tail,a.more,l);
  }

  lemma Select(g: Ctx, r: Ctx, v: Tm, q: Ty, a: Der, l: nat) returns (z: Der)
    requires Value(v) && Typed(g,r,v,q,a) && Has(q,l)
    ensures Find(v,l).Next? && Value(Find(v,l).outcome)
    ensures Typed(g,r,Find(v,l).outcome,Get(q,l),z)
  {
    var s,u,p := Invert(g,r,v,q,a);
    var w := Project(g,s,q,p,l);
    var b := RawSelect(g,r,v,s,u,l);
    z := Cast(Get(s,l),b,w);
  }

  lemma MatchTyped(g: Ctx, r: Ctx, p: Pat, v: Tm, a: Der, ys: Ctx,
                   b: Tm, t: Ty, d: Der) returns (z: Der)
    requires Proper(p) && Value(v) && Typed(g,r,v,Want(p),a)
    requires Typed(g,Binds(p)+ys+r,b,t,d)
    ensures Apply(p,v,b,|ys|).Next?
    ensures Typed(g,ys+r,Apply(p,v,b,|ys|).outcome,t,z)
    decreases p
  {
    if p.Bind? {
      var w := LiftTyped(g,r,v,p.ann,a,ys);
      assert Slot(ys+r,0,p.ann) == Binds(p)+ys+r;
      z := TermSubst(g,ys+r,b,t,d,0,p.ann,Fill(Lift(v,|ys|)),w);
    } else {
      var s,u,q := Invert(g,r,v,Want(p),a);
      if p.Unit? {
        assert Binds(p)+ys+r == ys+r;
        return d;
      }
      assert q.Step? && Sub(g,s,Want(p.more),q.rest);
      var w := Select(g,r,v,Want(p),a,p.key);
      var vs := Binds(p.more)+ys;
      assert Binds(p.first)+vs+r == Binds(p)+ys+r;
      var h := MatchTyped(g,r,p.first,Find(v,p.key).outcome,w,vs,b,t,d);
      var result := Apply(p.first,Find(v,p.key).outcome,b,|vs|);
      assert Typed(g,r,v,Want(p.more),Cast(s,u,q.rest));
      z := MatchTyped(g,r,p.more,v,Cast(s,u,q.rest),ys,result.outcome,t,h);
    }
  }

  lemma Progress(m: Tm, t: Ty, d: Der)
    requires Typed([],[],m,t,d)
    ensures Value(m) || Eval(m).Next?
    decreases d
  {
    match d
    case DNil =>
    case DRow(a,b) =>
      Progress(m.item,t.ty,a);
      Progress(m.rest,t.tail,b);
      assert m.rest.Nil? || m.rest.Row?;
    case DProj(q,a) =>
      Progress(m.fun,q,a);
      if Value(m.fun) { var u := Select([],[],m.fun,q,a,m.key); }
    case DLet(a,b) =>
      Progress(m.rhs,Want(m.pat),a);
      if Value(m.rhs) {
        assert Binds(m.pat)+[]+[] == Binds(m.pat)+[];
        var u := MatchTyped([],[],m.pat,m.rhs,a,[],m.body,t,b);
      }
    case Use => assert false;
    case Abs(_) =>
    case Tabs(_) =>
    case Cast(x,a,_) => Progress(m,x,a);
    case Call(x,a,b) =>
      Progress(m.fun,Arr(x,t),a);
      if Value(m.fun) {
        var s,u,p := Invert([],[],m.fun,Arr(x,t),a);
        Progress(m.arg,x,b);
      }
    case Spec(x,y,a,_) =>
      Progress(m.fun,All(x,y),a);
      if Value(m.fun) {
        var s,u,p := Invert([],[],m.fun,All(x,y),a);
      }
  }

  lemma Beta(g: Ctx, r: Ctx, m: Tm, v: Tm, x: Ty, t: Ty, a: Der, b: Der)
      returns (e: Der)
    requires Value(m) && Typed(g,r,m,Arr(x,t),a) && Typed(g,r,v,x,b)
    ensures m.Lam? && Typed(g,r,Terms(m.body,0,Fill(v)),t,e)
  {
    var s,u,p := Invert(g,r,m,Arr(x,t),a);
    assert Sub(g,x,s.dom,p.arg) && Sub(g,s.cod,t,p.res);
    assert Typed(g,r,v,s.dom,Cast(x,b,p.arg));
    assert Slot(r,0,s.dom) == [s.dom]+r;
    var z := TermSubst(g,r,m.body,s.cod,u.d,0,s.dom,Fill(v),Cast(x,b,p.arg));
    e := Cast(s.cod,z,p.res);
  }

  lemma TypeBeta(g: Ctx, r: Ctx, m: Tm, x: Ty, y: Ty, v: Ty, a: Der, b: Proof)
      returns (e: Der)
    requires Value(m) && Typed(g,r,m,All(x,y),a) && Sub(g,v,x,b)
    ensures m.Gen? && Typed(g,r,Types(m.body,Pop(v)),Act(y,Pop(v)),e)
  {
    var s,u,p := Invert(g,r,m,All(x,y),a);
    assert Sub(g,x,s.bound,p.bnd) && Sub([x]+g,s.body,y,p.inner);
    var q := Trans(g,v,x,s.bound,b,p.bnd);
    Plug(g,s.bound,v,q);
    var z := TypeSubst([s.bound]+g,Env(r,Push()),m.body,s.body,u.d,g,Pop(v));
    EnvPop(r,v);
    Plug(g,x,v,b);
    var w := MapSub([x]+g,g,Pop(v),s.body,y,p.inner);
    e := Cast(Act(s.body,Pop(v)),z,w);
  }

  lemma Preservation(g: Ctx, r: Ctx, m: Tm, t: Ty, d: Der) returns (e: Der)
    requires Typed(g,r,m,t,d) && Eval(m).Next?
    ensures Raw(d) ==> Raw(e)
    ensures Typed(g,r,Eval(m).outcome,t,e)
    decreases d
  {
    match d
    case Use => assert false;
    case DNil => assert false;
    case DRow(a,b) =>
      if !Value(m.item) {
        var u := Preservation(g,r,m.item,t.ty,a);
        e := DRow(u,b);
      } else {
        var v := Preservation(g,r,m.rest,t.tail,b);
        e := DRow(a,v);
      }
    case DProj(q,a) =>
      if Value(m.fun) {
        e := Select(g,r,m.fun,q,a,m.key);
      } else {
        var u := Preservation(g,r,m.fun,q,a);
        e := DProj(q,u);
      }
    case DLet(a,b) =>
      if Value(m.rhs) {
        assert []+r == r;
        assert Binds(m.pat)+[]+r == Binds(m.pat)+r;
        e := MatchTyped(g,r,m.pat,m.rhs,a,[],m.body,t,b);
      } else {
        var u := Preservation(g,r,m.rhs,Want(m.pat),a);
        e := DLet(u,b);
      }
    case Abs(_) => assert false;
    case Tabs(_) => assert false;
    case Cast(x,a,p) =>
      var u := Preservation(g,r,m,x,a);
      e := Cast(x,u,p);
    case Call(x,a,b) =>
      if !Value(m.fun) {
        var u := Preservation(g,r,m.fun,Arr(x,t),a);
        e := Call(x,u,b);
      } else if !Value(m.arg) {
        var v := Preservation(g,r,m.arg,x,b);
        e := Call(x,a,v);
      } else {
        e := Beta(g,r,m.fun,m.arg,x,t,a,b);
      }
    case Spec(x,y,a,p) =>
      if m.fun.Gen? {
        e := TypeBeta(g,r,m.fun,x,y,m.actual,a,p);
      } else {
        var u := Preservation(g,r,m.fun,All(x,y),a);
        e := Spec(x,y,u,p);
      }
  }
}
