# POPLmark in Dafny

Starting with [Part 1A of the original POPLmark challenge](https://www.seas.upenn.edu/~plclub/poplmark/poplmark.pdf), algorithmic subtyping for pure System F<:.

## Verify

With Dafny 4.11.0 on PATH, run from the repository root

```sh
dafny verify src/Part1A.dfy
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
lemma induction, run `dafny verify --manual-lemma-induction src/Part1A.dfy`.

Part 1B (records) and the term language are outside this milestone.
