# POPLmark in Dafny

Verified [Parts 1A and 1B of the original POPLmark challenge](https://www.seas.upenn.edu/~plclub/poplmark/poplmark.pdf), algorithmic subtyping for System F<: with and without records.

## Verify

With Dafny 4.11.0 on PATH, run from the repository root

```sh
dafny verify src/*.dfy
```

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

The next challenge is Part 2A, progress and preservation for pure F<:.
