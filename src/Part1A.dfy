module Part1A {
  datatype Ty = Top | Var(i: nat) | Arr(dom: Ty, cod: Ty) | All(bound: Ty, body: Ty)
  type Ctx = seq<Ty>

  ghost predicate Scoped(t: Ty, n: nat) {
    match t
    case Top => true
    case Var(i) => i < n
    case Arr(a,b) => Scoped(a,n) && Scoped(b,n)
    case All(a,b) => Scoped(a,n) && Scoped(b,n+1)
  }

  // A bound sees only the older bindings in the tail.
  ghost predicate Ok(g: Ctx) {
    |g| == 0 || (Scoped(g[0], |g|-1) && Ok(g[1..]))
  }

  ghost function Shift(t: Ty, cut: nat, byN: nat): Ty {
    match t
    case Top => Top
    case Var(i) => if i < cut then t else Var(i+byN)
    case Arr(a,b) => Arr(Shift(a,cut,byN), Shift(b,cut,byN))
    case All(a,b) => All(Shift(a,cut,byN), Shift(b,cut+1,byN))
  }

  ghost function Lookup(g: Ctx, i: nat): Ty
    requires i < |g|
  {
    Shift(g[i], 0, i+1)
  }

  datatype Proof = ToTop | ReflVar | Promote(p: Proof)
                 | Arrow(arg: Proof, res: Proof) | Forall(bnd: Proof, inner: Proof)

  ghost predicate Sub(g: Ctx, s: Ty, t: Ty, d: Proof)
    decreases d
  {
    Ok(g) && Scoped(s,|g|) && Scoped(t,|g|) &&
    (match d
     case ToTop => t.Top?
     case ReflVar => s.Var? && s == t
     case Promote(p) => s.Var? && s.i < |g| && Sub(g,Lookup(g,s.i),t,p)
     case Arrow(a,b) =>
       s.Arr? && t.Arr? &&
       Sub(g,t.dom,s.dom,a) && Sub(g,s.cod,t.cod,b)
     case Forall(a,b) =>
       s.All? && t.All? &&
       Sub(g,t.bound,s.bound,a) && Sub([t.bound]+g,s.body,t.body,b)
    )
  }

  ghost function Identity(t: Ty): Proof {
    match t
    case Top => ToTop
    case Var(_) => ReflVar
    case Arr(a,b) => Arrow(Identity(a),Identity(b))
    case All(a,b) => Forall(Identity(a),Identity(b))
  }

  lemma Extend(g: Ctx, a: Ty)
    requires Ok(g) && Scoped(a,|g|)
    ensures Ok([a]+g)
  {
    assert ([a]+g)[1..] == g;
  }

  lemma Reflexivity(g: Ctx, t: Ty)
    requires Ok(g) && Scoped(t,|g|)
    ensures Sub(g,t,t,Identity(t))
    decreases t
  {
    match t
    case Top =>
    case Var(_) =>
    case Arr(a,b) =>
      Reflexivity(g,a);
      Reflexivity(g,b);
    case All(a,b) =>
      Extend(g,a);
      Reflexivity(g,a);
      Reflexivity([a]+g,b);
  }

  lemma ShiftScoped(t: Ty, n: nat, cut: nat, k: nat)
    requires Scoped(t,n)
    ensures Scoped(Shift(t,cut,k),n+k)
    decreases t
  {
    match t
    case Top =>
    case Var(_) =>
    case Arr(a,b) =>
      ShiftScoped(a,n,cut,k);
      ShiftScoped(b,n,cut,k);
    case All(a,b) =>
      ShiftScoped(a,n,cut,k);
      ShiftScoped(b,n+1,cut+1,k);
  }

  lemma BoundScoped(g: Ctx, i: nat)
    requires Ok(g) && i < |g|
    ensures Scoped(g[i],|g|-i-1)
    decreases i
  {
    if i > 0 {
      BoundScoped(g[1..],i-1);
      assert g[1..][i-1] == g[i];
    }
  }

  lemma LookupScoped(g: Ctx, i: nat)
    requires Ok(g) && i < |g|
    ensures Scoped(Lookup(g,i),|g|)
  {
    BoundScoped(g,i);
    ShiftScoped(g[i],|g|-i-1,0,i+1);
  }

  lemma Examples()
  {
    // Y <: X, X <: Top. Looking up Y must skip Y itself.
    var g := [Var(0),Top];
    Extend([],Top);
    Extend([Top],Var(0));
    assert g == [Var(0)] + [Top];
    assert Lookup(g,0) == Var(1);
    assert Sub(g,Var(1),Var(1),ReflVar);
    assert Sub(g,Var(0),Var(1),Promote(ReflVar));
    assert !Ok([Var(0)]);
    // The body's variable uses the narrower target bound.
    var a := Arr(Top,Top);
    Extend([],a);
    Reflexivity([a],a);
    assert Lookup([a],0) == a;
    assert Sub([a],Var(0),a,Promote(Identity(a)));
    assert Sub([],a,Top,ToTop);
    assert Scoped(All(Top,Var(0)),0);
    assert Scoped(All(a,a),0);
    assert Sub([],All(Top,Var(0)),All(a,a),Forall(ToTop,Promote(Identity(a))));
  }

  // Inserting a binder at depth c, then crossing n existing binders.
  lemma ShiftLaw(t: Ty, z: nat, n: nat, c: nat)
    ensures Shift(Shift(t,z,n),z+c,1) ==
      (if c < n then Shift(t,z,n+1)
       else Shift(Shift(t,z+c-n,1),z,n))
    decreases t
  {
    match t
    case Top =>
    case Var(_) =>
    case Arr(a,b) =>
      ShiftLaw(a,z,n,c);
      ShiftLaw(b,z,n,c);
    case All(a,b) =>
      ShiftLaw(a,z,n,c);
      ShiftLaw(b,z+1,n,c);
  }

  ghost function Insert(g: Ctx, c: nat, x: Ty): Ctx
    requires c <= |g|
    decreases c
  {
    if c == 0 then [x]+g
    else [Shift(g[0],c-1,1)] + Insert(g[1..],c-1,x)
  }

  lemma InsertOk(g: Ctx, c: nat, x: Ty)
    requires c <= |g| && Ok(g) && Scoped(x,|g|-c)
    ensures Ok(Insert(g,c,x)) && |Insert(g,c,x)| == |g|+1
    decreases c
  {
    if c == 0 { Extend(g,x); }
    else {
      InsertOk(g[1..],c-1,x);
      ShiftScoped(g[0],|g|-1,c-1,1);
      Extend(Insert(g[1..],c-1,x),Shift(g[0],c-1,1));
    }
  }

  lemma InsertAt(g: Ctx, c: nat, x: Ty, i: nat)
    requires i < |g| && c <= |g|
    ensures var h := Insert(g,c,x);
      |h| == |g|+1 &&
      (if i < c then h[i] == Shift(g[i],c-i-1,1) else h[i+1] == g[i])
    decreases c
  {
    if c > 0 {
      if i > 0 {
        InsertAt(g[1..],c-1,x,i-1);
        assert g[1..][i-1] == g[i];
      } else {
        InsertLen(g[1..],c-1,x);
      }
    }
  }

  lemma InsertLen(g: Ctx, c: nat, x: Ty)
    requires c <= |g|
    ensures |Insert(g,c,x)| == |g|+1
  {
    if c > 0 { InsertLen(g[1..],c-1,x); }
  }

  lemma Weaken(g: Ctx, s: Ty, t: Ty, d: Proof, c: nat, x: Ty)
    requires Sub(g,s,t,d) && c <= |g| && Scoped(x,|g|-c)
    ensures Sub(Insert(g,c,x),Shift(s,c,1),Shift(t,c,1),d)
    decreases d
  {
    InsertOk(g,c,x);
    ShiftScoped(s,|g|,c,1);
    ShiftScoped(t,|g|,c,1);
    match d
    case ToTop =>
    case ReflVar =>
    case Promote(p) =>
      var i := s.i;
      InsertAt(g,c,x,i);
      ShiftLaw(g[i],0,i+1,c);
      assert Lookup(Insert(g,c,x),if i < c then i else i+1) == Shift(Lookup(g,i),c,1);
      Weaken(g,Lookup(g,i),t,p,c,x);
    case Arrow(a,b) =>
      Weaken(g,t.dom,s.dom,a,c,x);
      Weaken(g,s.cod,t.cod,b,c,x);
    case Forall(a,b) =>
      Weaken(g,t.bound,s.bound,a,c,x);
      assert ([t.bound]+g)[1..] == g;
      Weaken([t.bound]+g,s.body,t.body,b,c+1,x);
  }
}
