# POPLmark in Dafny

[![Dafny](https://github.com/aosen-xiong/dafny-poplmark/actions/workflows/dafny.yml/badge.svg?branch=main)](https://github.com/aosen-xiong/dafny-poplmark/actions/workflows/dafny.yml)

Dafny mechanization of the [original POPLmark challenge](https://www.seas.upenn.edu/~plclub/poplmark/poplmark.pdf). Parts 1A–2B prove subtyping and safety. Part 3 compiles the record calculus into a reduction oracle.

## Verify

With Dafny 4.11.0 on PATH, run from the repository root

```sh
dafny verify src/*.dfy
```

GitHub Actions runs `make verify`, `make manual` and `make test` on pushes to
`main` and pull requests. You can also start a run from the Actions tab.

## Representation

Types use zero-based de Bruijn indices. The context stores the newest bound
first. Each bound is scoped over its tail, so lookup shifts it by the index
plus one. In All(A,B), only B binds a variable.

Sub(g,s,t,d) checks a finite derivation d of g ⊢ s <: t. The judgment holds
when such a witness exists. Promotion follows the variable bound. Arrow
domains and universal bounds are contravariant. Universal bodies are checked
under the target bound. There is no general transitivity constructor.

## Proof status

- Verified context extension, scoping of shift and lookup, and reflexivity.
- Examples check promotion, rejection of a self-bound context and a universal
  comparison whose body relies on the target bound.
- Verified weakening at any insertion depth, preserving the proof tree.
- Verified Part 1A lemmas 3.1 (Trans) and 3.2 (Narrow). Both return
  derivations checked by Sub. UniversalChain exercises their mutual recursion.

## How the induction works

The lexicographic measure is (type size, phase, derivation). Narrow has
phase 1 and Trans has phase 0. When narrowing changes the variable being
promoted, ReplaceBound weakens the new bound comparison into the full
context. ShiftSize then permits a call to Trans at equal size and lower phase.
In the universal case Trans calls Narrow on the strictly smaller bound
before composing the body derivations. Within a phase, promotion can
recurse on a strict subderivation.

In Narrow, g[i+1..] is the older context Γ, g[i] is Q and g[..i] represents
the newer bindings Δ in reverse order. Updating slot i preserves all indices.

To check the explicit induction arguments independently of Dafny's automatic
lemma induction, run `dafny verify --manual-lemma-induction src/*.dfy`.

## Part 1B — finite records

Part1B.dfy is a standalone extension. Compare it with Part1A.dfy using
`git diff --no-index src/Part1A.dfy src/Part1B.dfy` to see the added cases.
The two files share the same proof strategy and are maintained separately.

A record is a chain of Field nodes ending in Empty. Scoped rules out
duplicates and malformed tails. Natural numbers stand for labels.
Done accepts any well-formed record against Empty. Step selects the target
head by key in the source, checks depth subtyping, then checks the remaining
target fields against the entire source. This implements SA-Rcd even when
the source has extra fields or lists them in a different order.

In Trans, Project selects a field derivation from the left premise and
proves the intermediate field type strictly smaller than the record.
For the tail, the middle type and left derivation stay fixed, so the measure
adds the right derivation as a fourth component that strictly decreases.
RecordChain checks width, permutation and depth in one composition.
InvalidRecords excludes duplicates, malformed tails, missing fields and
invalid depth comparisons, quantifying over arbitrary derivation witnesses.

## Part 2A — type safety for pure System F<:

Part2A.dfy imports Part1A.dfy. The judgment Typed(g,r,m,t,d) checks
derivation d for term m at type t. The type bounds g and term assumptions r
use separate zero-based de Bruijn indices. Term assumptions are interpreted
in the current type scope. Crossing a type binder shifts the types throughout
r. Every judgment checks its result type's scope. Unused entries in r need
no scoping hypothesis, so preservation also covers this more general case.

- Morph requires each type variable's image to be a subtype of its
  transformed bound. MapSub and TypeSubst transport subtyping and typing
  along these maps. PushMorph gives weakening and Plug gives substitution.
- TermSubst handles insertion (Gap) and substitution (Fill). Under a lambda
  it shifts the replacement's term indices. Under a type abstraction it
  shifts the replacement's free type indices.
- Invert composes trailing subsumption proofs by transitivity. TypeBeta
  uses the actual argument below both the exposed and original bounds.
- Preservation (3.3) constructs a derivation at the original type for any
  successful Step in an open context. Progress (3.4) proves that a closed
  well-typed term is a value or takes a step. Step is a ghost function.

Contexts.dfy follows the paper's E-Ctx presentation. ContextStep proves
every valid context filled with a primitive redex takes the specified step.
Decompose recovers such a context and redex from every successful Step,
including for untyped terms. PreservationCtx and ProgressCtx state the
theorems directly with these witnesses. PolyId checks two successive
reductions, and CaptureChecks exercises substitution under both binders.

PushAct supplies explicit recursive induction hypotheses. Its local
induction attribute avoids an expensive duplicate automatic induction.
The proof remains verified. Use the full verification command above to
check all dependencies, since Dafny skips included files by default.

## Part 2B — records and nested patterns

Part2B.dfy extends the Part 2A proof structure using Part1B. Row and Nil
represent ordered record literals. DRow checks each field and requires a
literal tail derivation (Raw), so subsumption cannot hide duplicate fields
in a literal. Projection uses Invert, Project and RawSelect to recover the
field value at the requested supertype.

Want computes the required input type of a pattern. Binds lists variable
types from left to right, starting at de Bruijn index zero. Proper excludes
a variable in the tail of a pattern's field list. Scoping of Want enforces
distinct labels. MatchTyped proves that matching succeeds on a well-typed
value and discharges all the pattern assumptions. Apply lifts each matched
value over the remaining binders before substitution, including those of
later siblings in a nested pattern.

RecordContexts.dfy proves the evaluation-context characterization in both
directions and gives progress and preservation for the extended calculus.
NestedLet checks an explicit typed derivation with two distinct binder types.

## Part 3 — run the reduction oracle

Use Dafny 4.11.0, Make and Python 3.10+ (tested with 3.12.16). The build
verifies the imported modules and emits Python under build/popl-py. The
Python standard library suffices. The CLI accepts named ASCII terms.

```sh
make test
python3 popl.py step 'let {a=x:Top} = {b={},a=lambda y:Top.y} in x'
python3 popl.py one '(lambda x:Top.x) {}' '{}'
python3 popl.py check '(lambda X <: Top. lambda x:X.x) [Top] {}' '{}' --budget 2
make benchmark
```

Expected results are an identity function, True, and Yes in two steps.
Use `make verify` for the full repository and `make manual` to disable
automatic lemma induction.

- Animate returns a successor or Stop. One tests a proposed successor.
  Correspondence relates both to the evaluation contexts from Part 2B.
- Check compares the final irreducible term with a proposed target.
  Ends uses the reflexive-transitive closure of context reduction. An
  irreducible stuck term also counts as a normal form. The CLI defaults to
  10,000 reductions. The bounded method terminates and returns Unknown
  when a further step is possible at the limit.
- A negative budget selects UntilStop. Its result is verified under partial
  correctness. It may diverge on untyped input. No normalization theorem
  is assumed or proved.
- The ASCII parser and printer in popl.py are unverified. They resolve
  names to indices, reject duplicate field labels and pattern binders, and
  round-trip the benchmark terms. The reduction logic runs directly in
  Dafny-generated code. Python recursion and memory limits still apply.

### Measurements

[The challenge site](https://www.seas.upenn.edu/~plclub/poplmark/) links
the original challenge-03.zip. The benchmark target downloads and checks
the archive against a pinned SHA-256 digest. For an offline copy, use
`make benchmark ARCHIVE=/path/to/challenge-03.zip`.

timings.csv records one wall-clock run per test on Linux x86-64, excluding
parsing, round trips and compilation. All seven step tests (including two
successor requests) and eight evaluation tests passed. The fact 9 case
took 42 reductions and about 0.83 seconds. The archive's additional
typecheck.poplmark suite is outside the three Part 3 reduction tasks.
This project checks typing derivations in proofs and provides no executable
type inference or type checking command.

See [the adversarial audit](AUDIT.md) for proof boundaries and negative controls.
