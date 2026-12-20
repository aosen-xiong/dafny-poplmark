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
- Next, prove weakening under insertion, including the lookup/shift lemmas.
- Open challenge lemmas 3.1 and 3.2 — transitivity and narrowing. Plan to
  induct on the size of the intermediate type, then the derivation. Use size
  because shifting a bound changes indices while preserving type size.
