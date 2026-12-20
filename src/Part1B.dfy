module Part1B {
  datatype Ty = Top | Var(i: nat) | Arr(dom: Ty, cod: Ty) | All(bound: Ty, body: Ty)
              | Empty | Field(key: nat, ty: Ty, tail: Ty)

  ghost predicate Record(t: Ty) { t.Empty? || t.Field? }

  ghost predicate Has(t: Ty, l: nat) {
    t.Field? && (t.key == l || Has(t.tail,l))
  }

  ghost function Get(t: Ty, l: nat): Ty
    requires Has(t,l)
  {
    if t.key == l then t.ty else Get(t.tail,l)
  }

  type Ctx = seq<Ty>

  ghost predicate Scoped(t: Ty, n: nat) {
    match t
    case Top => true
    case Var(i) => i < n
    case Arr(a,b) => Scoped(a,n) && Scoped(b,n)
    case All(a,b) => Scoped(a,n) && Scoped(b,n+1)
    case Empty => true
    case Field(l,a,r) =>
      Record(r) && !Has(r,l) && Scoped(a,n) && Scoped(r,n)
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
    case Empty => Empty
    case Field(l,a,r) => Field(l,Shift(a,cut,byN),Shift(r,cut,byN))
  }

  ghost function Lookup(g: Ctx, i: nat): Ty
    requires i < |g|
  {
    Shift(g[i], 0, i+1)
  }

  datatype Proof = ToTop | ReflVar | Promote(p: Proof)
                 | Arrow(arg: Proof, res: Proof) | Forall(bnd: Proof, inner: Proof)
                 | Done | Step(head: Proof, rest: Proof)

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
     case Done => Record(s) && t.Empty?
     case Step(a,b) =>
       Record(s) && t.Field? && Has(s,t.key) &&
       Sub(g,Get(s,t.key),t.ty,a) && Sub(g,s,t.tail,b)
    )
  }

  ghost function Identity(t: Ty): Proof {
    match t
    case Top => ToTop
    case Var(_) => ReflVar
    case Arr(a,b) => Arrow(Identity(a),Identity(b))
    case All(a,b) => Forall(Identity(a),Identity(b))
    case Empty => Done
    case Field(_,a,r) => Step(Identity(a),Identity(r))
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
    case Empty =>
    case Field(l,a,r) =>
      Reflexivity(g,a);
      Reflexivity(g,r);
      AddSource(g,r,r,Identity(r),l,a);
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
    case Empty =>
    case Field(l,a,r) =>
      ShiftScoped(a,n,cut,k);
      ShiftScoped(r,n,cut,k);
      ShiftLabel(r,l,cut,k);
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
    case Empty =>
    case Field(_,a,r) =>
      ShiftLaw(a,z,n,c);
      ShiftLaw(r,z,n,c);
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
    case Done =>
    case Step(a,b) =>
      ShiftLabel(s,t.key,c,1);
      Weaken(g,Get(s,t.key),t.ty,a,c,x);
      Weaken(g,s,t.tail,b,c,x);
  }

  ghost function Size(t: Ty): nat {
    match t
    case Top => 1
    case Var(_) => 1
    case Arr(a,b) => 1 + Size(a) + Size(b)
    case All(a,b) => 1 + Size(a) + Size(b)
    case Empty => 1
    case Field(_,a,r) => 1 + Size(a) + Size(r)
  }

  lemma ShiftSize(t: Ty, c: nat, k: nat)
    ensures Size(Shift(t,c,k)) == Size(t)
  {
    match t
    case Top =>
    case Var(_) =>
    case Arr(a,b) =>
      ShiftSize(a,c,k);
      ShiftSize(b,c,k);
    case All(a,b) =>
      ShiftSize(a,c,k);
      ShiftSize(b,c+1,k);
    case Empty =>
    case Field(_,a,r) =>
      ShiftSize(a,c,k);
      ShiftSize(r,c,k);
  }

  // The two contexts agree except at i. The replacement is compared
  // with the old bound in the shared, older part of the context.
  lemma ReplaceBound(g: Ctx, i: nat, x: Ty, p: Proof)
    requires Ok(g) && i < |g| && Sub(g[i+1..],x,g[i],p)
    ensures Ok(g[i:=x])
    ensures Sub(g[i:=x],Shift(x,0,i+1),Lookup(g,i),p)
    decreases i
  {
    var h := g[i:=x];
    if i == 0 {
      assert h == [x]+g[1..];
      Weaken(g[1..],x,g[0],p,0,x);
    } else {
      var r := g[1..];
      assert r[i..] == g[i+1..] && r[i-1] == g[i];
      ReplaceBound(r,i-1,x,p);
      assert h == [g[0]]+r[i-1:=x];
      Weaken(r[i-1:=x],Shift(x,0,i),Shift(g[i],0,i),p,0,g[0]);
      ShiftLaw(x,0,i,0);
      ShiftLaw(g[i],0,i,0);
    }
  }

  // At equal size, narrowing may invoke transitivity. The converse
  // occurs only on the strictly smaller bound of a universal type.
  lemma Narrow(g: Ctx, s: Ty, t: Ty, d: Proof, i: nat, x: Ty, p: Proof)
      returns (e: Proof)
    requires Sub(g,s,t,d) && i < |g| && Sub(g[i+1..],x,g[i],p)
    ensures Sub(g[i:=x],s,t,e)
    decreases Size(g[i]), 1, d
  {
    var h := g[i:=x];
    ReplaceBound(g,i,x,p);
    match d
    case ToTop => e := ToTop;
    case ReflVar => e := ReflVar;
    case Promote(a) =>
      var b := Narrow(g,Lookup(g,s.i),t,a,i,x,p);
      if s.i == i {
        ShiftSize(g[i],0,i+1);
        b := Trans(h,Lookup(h,i),Lookup(g,i),t,p,b);
      }
      e := Promote(b);
    case Arrow(a,b) =>
      var u := Narrow(g,t.dom,s.dom,a,i,x,p);
      var v := Narrow(g,s.cod,t.cod,b,i,x,p);
      e := Arrow(u,v);
    case Forall(a,b) =>
      var u := Narrow(g,t.bound,s.bound,a,i,x,p);
      var r := [t.bound]+g;
      assert r[i+2..] == g[i+1..] && r[i+1] == g[i];
      assert r[i+1:=x] == [t.bound]+h;
      var v := Narrow(r,s.body,t.body,b,i+1,x,p);
      e := Forall(u,v);
    case Done => e := Done;
    case Step(a,b) =>
      var u := Narrow(g,Get(s,t.key),t.ty,a,i,x,p);
      var v := Narrow(g,s,t.tail,b,i,x,p);
      e := Step(u,v);
  }

  lemma Trans(g: Ctx, s: Ty, q: Ty, t: Ty, d: Proof, e: Proof)
      returns (f: Proof)
    requires Sub(g,s,q,d) && Sub(g,q,t,e)
    ensures Sub(g,s,t,f)
    decreases Size(q), 0, d, e
  {
    if t.Top? { return ToTop; }
    if d.ReflVar? { return e; }
    if d.Promote? {
      var p := Trans(g,Lookup(g,s.i),q,t,d.p,e);
      return Promote(p);
    }
    if Record(q) {
      assert Record(s);
      if e.Done? { return Done; }
      assert e.Step?;
      var p := Project(g,s,q,d,t.key);
      var u := Trans(g,Get(s,t.key),Get(q,t.key),t.ty,p,e.head);
      var v := Trans(g,s,q,t.tail,d,e.rest);
      f := Step(u,v);
    } else if q.Arr? {
      assert d.Arrow? && e.Arrow?;
      var a := Trans(g,t.dom,q.dom,s.dom,e.arg,d.arg);
      var b := Trans(g,s.cod,q.cod,t.cod,d.res,e.res);
      f := Arrow(a,b);
    } else {
      assert d.Forall? && e.Forall?;
      var a := Trans(g,t.bound,q.bound,s.bound,e.bnd,d.bnd);
      var r := [q.bound]+g;
      assert r[1..] == g && r[0:=t.bound] == [t.bound]+g;
      var p := Narrow(r,s.body,q.body,d.inner,0,t.bound,e.bnd);
      var b := Trans([t.bound]+g,s.body,q.body,t.body,p,e.inner);
      f := Forall(a,b);
    }
  }

  // Trans on universals calls Narrow on the left body. Its promotion
  // at index zero calls Trans again, this time on an arrow.
  lemma UniversalChain()
  {
    var a := Arr(Top,Top);
    var b := Arr(Top,a);
    var s := All(Top,Var(0));
    var q := All(a,a);
    var t := All(b,a);
    Extend([],a);
    Extend([],b);
    Reflexivity([a],a);
    Reflexivity([b],a);
    assert Lookup([a],0) == a;
    assert Sub([a],Var(0),a,Promote(Identity(a)));
    assert Sub([],a,Top,ToTop);
    assert Sub([],Top,Top,ToTop);
    assert Sub([],b,a,Arrow(ToTop,ToTop));
    assert Scoped(s,0) && Scoped(q,0) && Scoped(t,0);
    var left := Forall(ToTop,Promote(Identity(a)));
    var right := Forall(Arrow(ToTop,ToTop),Identity(a));
    var result := Trans([],s,q,t,left,right);
    assert Sub([],s,t,result);
  }

  lemma ShiftLabel(s: Ty, l: nat, c: nat, k: nat)
    ensures Record(Shift(s,c,k)) == Record(s)
    ensures Has(Shift(s,c,k),l) == Has(s,l)
    ensures Has(s,l) ==> Get(Shift(s,c,k),l) == Shift(Get(s,l),c,k)
    decreases s
  {
    if s.Field? { ShiftLabel(s.tail,l,c,k); }
  }

  lemma AddSource(g: Ctx, s: Ty, t: Ty, d: Proof, l: nat, x: Ty)
    requires Sub(g,s,t,d) && Record(s) && Record(t)
    requires !Has(s,l) && Scoped(x,|g|)
    ensures Sub(g,Field(l,x,s),t,d)
    decreases d
  {
    if t.Field? {
      assert d.Step? && t.key != l;
      AddSource(g,s,t.tail,d.rest,l,x);
    }
  }

  lemma Project(g: Ctx, s: Ty, q: Ty, d: Proof, l: nat) returns (p: Proof)
    requires Record(s) && Sub(g,s,q,d) && Has(q,l)
    ensures Has(s,l) && Sub(g,Get(s,l),Get(q,l),p)
    ensures Size(Get(q,l)) < Size(q)
    decreases d
  {
    assert d.Step?;
    if q.key == l { return d.head; }
    p := Project(g,s,q.tail,d.rest,l);
  }

  // The first comparison drops key 3 and permutes keys 1 and 2.
  // The second widens key 1 from an arrow to Top.
  lemma RecordChain()
  {
    var a := Arr(Top,Top);
    var r := Field(1,a,Empty);
    var u := Field(2,Top,r);
    var s := Field(3,Empty,u);
    var v := Field(2,Top,Empty);
    var q := Field(1,a,v);
    var t := Field(1,Top,v);
    assert Scoped(a,0) && Scoped(r,0) && Scoped(u,0);
    assert Scoped(s,0) && Scoped(v,0) && Scoped(q,0) && Scoped(t,0);
    assert Has(u,1) && Has(s,1) && Get(u,1) == a && Get(s,1) == a;
    assert Has(s,2) && Get(s,2) == Top;
    assert Has(q,2) && Get(q,2) == Top;
    Reflexivity([],a);
    var tailProof := Step(ToTop,Done);
    assert Sub([],s,v,tailProof) && Sub([],q,v,tailProof);
    var left := Step(Identity(a),tailProof);
    var right := Step(ToTop,tailProof);
    assert Sub([],s,q,left) && Sub([],q,t,right);
    var result := Trans([],s,q,t,left,right);
    assert Sub([],s,t,result);
  }

  lemma InvalidRecords(d: Proof)
    ensures !Scoped(Field(1,Top,Field(1,Top,Empty)),0)
    ensures !Scoped(Field(1,Top,Top),0)
    ensures !Sub([],Field(1,Top,Empty),Field(2,Top,Empty),d)
    ensures !Sub([],Field(1,Top,Empty),Field(1,Arr(Top,Top),Empty),d)
  {
    if d.Step? {
      assert !Sub([],Top,Arr(Top,Top),d.head);
    }
  }
}
