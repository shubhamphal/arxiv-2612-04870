# The Sharp 2/9 Randic Bound for Line Graphs and Simple Bipartite Counterexamples to the 1/4 Problem

Lean 4 / Mathlib formalization resolving Problem 3.6(b) of Aleksandar Ilic, *A
sharp lower bound for line graphs and counterexamples to two claw-free Randic
conjectures* (<https://arxiv.org/abs/2612.04870>, 2026), in the negative,
determining the exact universal infimum `2 / 9` for the edge-normalized Randic,
harmonic, and modified Randic indices of line graphs (and improving the upper
bound in Problem 3.6(a) from `sqrt(3) - 3 / 2` to `2 / 9`), and establishing
sharp `1 / 4` minimum-degree and cyclomatic dichotomies.

## Main Formalized Results

All public definitions and theorems live in `Arxiv261204870.lean` under
namespace `Arxiv261204870`:

- **Index hierarchy and Krausz covers** (`index_chain`,
  `isClawFree_of_isKrauszCover`, `lineGraph_isKrauszCover`,
  `lineGraph_isClawFree`): the chain `R'(G) <= H(G) <= R(G) <= |V(G)| / 2` and
  claw-freeness of all Krausz `(2, 1)`-clique-covered graphs and simple line
  graphs.
- **Simple bipartite counterexamples and two-level barrier**
  (`bipWitness_basic`, `bipWitness_lineGraph_indices`,
  `bipWitness_disproves_quarter`, `not_lineGraph_randic_gt_quarter`,
  `isGLB_bipWitness_randicRatio`): closed-form indices of the connected simple
  bipartite family `F_{s, k, m}`, explicit refutation
  `R'(L(F)) <= H(L(F)) <= R(L(F)) < |E(F)| / 4 < f(|E(F)|)` at
  `F = F_{500000, 500, 1500}` (`|E(F)| = 1,750,000,000`), and exact two-level
  greatest lower bound `sqrt(3) - 3 / 2`.
- **Universal strict `2 / 9` lower bound and multi-level bipartite cascades**
  (`krauszCover_modifiedRandic_gt_two_ninths`,
  `lineGraph_indices_gt_two_ninths`, `bipCascade_properties`,
  `bipCascade_beats_two_level`, `isGLB_lineGraph_ratios_two_ninths`,
  `clawFree_randicRatio_sInf_le_two_ninths`): strict inequality
  `(2 / 9) |V(G)| < R'(G) <= H(G) <= R(G)` for all finite nonempty isolate-free
  Krausz `(2, 1)`-clique-covered graphs, matching `(m + 1)`-level connected
  simple bipartite cascades `F_{m, B}` obeying
  `R(L(F_{m, B})) / |E| < 2 / 9 + 1 / (18 (3 * 2^m - 1)) + 2 / sqrt(B)` (with
  `F_{2, 10^6}` below `23 / 100 < sqrt(3) - 3 / 2`), exact `IsGLB = 2 / 9` for
  `R`, `H`, and `R'`, and `inf R(G) / |V(G)| <= 2 / 9` over connected claw-free
  graphs of order at least `2`.
- **Sharp `1 / 4` structural dichotomies**
  (`minDeg_two_lineGraph_modifiedRandic_gt_quarter`,
  `isGLB_minDeg_lineGraph_ratios_quarter`,
  `lineGraph_modifiedRandic_ge_vertex_quarter`,
  `tree_and_unicyclic_lineGraph_gt_quarter`,
  `isGLB_tree_and_unicyclic_ratios_quarter`,
  `counterexample_necessary_conditions`): strict `R'(L(F)) > |E(F)| / 4` for
  `delta(F) >= 2` (with `IsGLB = 1 / 4` for every `delta(F) >= k >= 2`),
  `R'(L(F)) >= |V(F)| / 4` with equality iff `F` is isomorphic to `P_4`, strict
  `R'(L(F)) > |E(F)| / 4` and `IsGLB = 1 / 4` for trees and connected unicyclic
  graphs, and forced `delta(F) = 1`, `|E(F)| >= |V(F)| + 1`, and
  `Delta(L(F)) >= 5` on every counterexample.

## Repository Layout

- `Arxiv261204870.lean` -- self-contained Lean 4 formalization (`16` public
  definitions and abbreviations, `21` exported theorems, `0` `sorry`, axioms
  strictly `propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- statement/solution
  harness for independent verification with `comparator`.
- `paper/arxiv_2612_04870.tex`, `paper/arxiv_2612_04870.pdf` -- 15-page AMS
  companion paper.
- `formalization.yaml` -- structured metadata and theorem-alignment manifest.

## Building

With `elan` installed (toolchain `leanprover/lean4:v4.35.0-rc2` from
`lean-toolchain`):

```sh
lake exe cache get
lake build
```

## License

Apache License 2.0 (see `LICENSE`).
