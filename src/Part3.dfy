include "RecordContexts.dfy"
module Part3 {
  import opened Part2B
  import opened RecordContexts

  ghost predicate Reduces(m: Tm, n: Tm) {
    exists k: E, a: Tm, b: Tm ::
      Valid(k) && Redex(a,b) && m == Put(k,a) && n == Put(k,b)
  }

  lemma Correspondence(m: Tm, n: Tm)
    ensures Reduces(m,n) <==> Eval(m) == Next(n)
  {
    if Reduces(m,n) {
      var k,a,b :| Valid(k) && Redex(a,b) && m == Put(k,a) && n == Put(k,b);
      ContextEval(k,a,b);
    }
    if Eval(m) == Next(n) {
      var k,a,b := Decompose(m);
      assert m == Put(k,a) && n == Put(k,b);
    }
  }

  method Animate(m: Tm) returns (r: Result)
    ensures r == Eval(m)
    ensures r.Next? ==> Reduces(m,r.outcome)
    ensures r.Stop? ==> forall n: Tm :: !Reduces(m,n)
  {
    r := Eval(m);
    if r.Next? { Correspondence(m,r.outcome); }
    else {
      forall n: Tm ensures !Reduces(m,n) { Correspondence(m,n); }
    }
  }

  method One(m: Tm, n: Tm) returns (ok: bool)
    ensures ok == Reduces(m,n)
  {
    Correspondence(m,n);
    ok := Eval(m) == Next(n);
  }

  ghost predicate Path(m: Tm, n: Tm, count: nat)
    decreases count
  {
    if count == 0 then m == n
    else exists u: Tm :: Reduces(m,u) && Path(u,n,count-1)
  }

  ghost predicate Ends(m: Tm, n: Tm) {
    (exists count: nat :: Path(m,n,count)) && (forall u: Tm :: !Reduces(n,u))
  }

  lemma Advance(m: Tm, u: Tm, n: Tm)
    requires Eval(m) == Next(u)
    ensures Ends(m,n) == Ends(u,n)
  {
    Correspondence(m,u);
    if Ends(m,n) {
      var i: nat :| Path(m,n,i);
      assert i > 0;
      var w :| Reduces(m,w) && Path(w,n,i-1);
      Correspondence(m,w);
      assert Path(u,n,i-1);
    }
    if Ends(u,n) {
      var i: nat :| Path(u,n,i);
      assert Path(m,n,i+1);
    }
  }

  lemma Terminal(m: Tm, n: Tm)
    requires Eval(m) == Stop
    ensures Ends(m,n) == (m == n)
  {
    forall u: Tm ensures !Reduces(m,u) { Correspondence(m,u); }
    if Ends(m,n) {
      var i: nat :| Path(m,n,i);
      assert i == 0;
    }
    assert Path(m,m,0);
  }

  lemma AppendStep(m: Tm, cur: Tm, u: Tm, i: nat)
    requires Path(m,cur,i) && Eval(cur) == Next(u)
    ensures Path(m,u,i+1)
    decreases i
  {
    if i == 0 {
      Correspondence(cur,u);
      assert Path(u,u,0);
    } else {
      var w :| Reduces(m,w) && Path(w,cur,i-1);
      AppendStep(w,cur,u,i-1);
      assert Path(w,u,i);
    }
  }

  ghost predicate CanRun(m: Tm, i: nat) { exists u: Tm :: Path(m,u,i) }

  ghost predicate Finished(m: Tm, n: Tm, i: nat, answer: Answer) {
    exists last: Tm :: Path(m,last,i) && Eval(last) == Stop &&
      answer == (if last == n then Yes else No)
  }

  // A finite budget always terminates. Stop is tested before fuel so
  // that a term normalizing in exactly budget steps still gets an answer.
  datatype Answer = Yes | No | Unknown

  method Check(m: Tm, n: Tm, budget: nat) returns (answer: Answer, steps: nat)
    ensures steps <= budget
    ensures answer != Unknown ==> (answer == Yes <==> Ends(m,n))
    ensures answer == Unknown ==> steps == budget
    ensures answer == Unknown ==> CanRun(m,budget+1)
    ensures answer != Unknown ==> Finished(m,n,steps,answer)
  {
    var cur := m;
    steps := 0;
    while true
      invariant steps <= budget
      invariant Path(m,cur,steps)
      invariant Ends(cur,n) == Ends(m,n)
      decreases budget-steps
    {
      var r := Eval(cur);
      if r.Stop? {
        Terminal(cur,n);
        return (if cur == n then Yes else No),steps;
      }
      AppendStep(m,cur,r.outcome,steps);
      if steps == budget {
        assert Path(m,r.outcome,budget+1);
        return Unknown,steps;
      }
      Advance(cur,r.outcome,n);
      cur := r.outcome;
      steps := steps+1;
    }
  }

  // Partial correctness only. Untyped inputs can diverge.
  method UntilStop(m: Tm, n: Tm) returns (answer: Answer, steps: nat)
    decreases *
    ensures answer != Unknown && (answer == Yes <==> Ends(m,n))
    ensures Finished(m,n,steps,answer)
  {
    var cur := m;
    steps := 0;
    while true
      invariant Path(m,cur,steps)
      invariant Ends(cur,n) == Ends(m,n)
      decreases *
    {
      var r := Eval(cur);
      if r.Stop? {
        Terminal(cur,n);
        return (if cur == n then Yes else No),steps;
      }
      AppendStep(m,cur,r.outcome,steps);
      Advance(cur,r.outcome,n);
      cur := r.outcome;
      steps := steps+1;
    }
  }
}
