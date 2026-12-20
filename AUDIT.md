# Adversarial review of POPLmark in Dafny

Baseline commit `e586d17`. This is a self-audit against
[the original paper, section 3](https://www.seas.upenn.edu/~plclub/poplmark/poplmark.pdf).
It does not certify that the encoding is adequate for all paper syntax.

## Confirmed specification defect, fixed

On the baseline, replacing Check's body with `return Unknown,budget;`
still verified. The old postconditions only constrained definite answers and
the counter at exhaustion. A correct computation could also report an
incorrect step count. The actual evaluator passed the benchmark suite.

Both loops now maintain a path from the input of exactly the reported length.
Finished requires an irreducible endpoint at that distance and the correct
comparison with the requested target. Unknown requires a path of length
budget + 1. A deterministic reduction cannot have such a path if it has
already stopped. These changes affect ghost proofs and contracts only.

## Rule review

| Paper | What was checked | Boundary |
|---|---|---|
| 1A, SA-All and lemmas 3.1–3.2 | Both versions compare bounds contravariantly, then use the target bound. Narrow updates an arbitrary slot with the suffix as the older context. Trans takes two derivations without assuming its conclusion. | De Bruijn syntax accounts for renaming implicitly. |
| 1B, SA-Rcd | Step checks each target key in the full source. Scoped excludes duplicates. Project obtains the selected proof even after permutation. | Raw datatypes alone admit malformed trees. |
| 2A, theorems 3.3–3.4 | Preservation uses arbitrary contexts. Progress uses two empty contexts. PolyId exhibits both beta rules. | Typed checks the scope of every result and permits unused ill-scoped term assumptions. The intended reading restricts external judgments to well-formed contexts. |
| 2B, P-Rcd and M-Rcd | Depth-first binder order corresponds to newest-first indices. The remaining siblings are counted when lifting each replacement. NestedLet exhibits a typed reduction. | The syntactic side conditions on names are enforced by parsing or represented by indices. |
| 3, reduction queries | Reduces uses existential context witnesses. Correspondence proves the two directions against Eval. Check now relates its answer and counter to Path. | Redex shares substitution, lookup and matching with Eval. Correspondence alone cannot detect a shared bug in those operations. |

## Reproduction

Run `make verify`, `make manual`, `make test`, `make benchmark`,
`dafny audit src/*.dfy`, and `python3 audit_mutations.py` with Dafny 4.11.0.
The mutation script changes temporary copies and checks for proof failures.
It rejects both false checker results, SA-All using the source bound,
omitting the lift of an open value during matching, and losing a projection
when its receiver steps. Filtering verification to the affected declaration
is appropriate only after verifying the unmodified repository.

The named substitution test covers all 153 permutations for widths 1–5,
each with nested patterns, an extra source field, open replacements and
both kinds of binder. Expected terms are constructed by name, without
calling the substitution functions. Both sides still use the same parser.
The parser, printer and Dafny translation toolchain are outside the proofs.

The Dafny auditor flags UntilStop's intentional nontermination allowance.
Use bounded Check for arbitrary input. No strong normalization claim is made.
The archive's type checking cases are separate from the three reduction
queries and were not run.
