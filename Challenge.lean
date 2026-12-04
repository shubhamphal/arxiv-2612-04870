module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option maxSynthPendingDepth 3

namespace Arxiv261204870

open Finset

section Indices

open Classical in
/-- The Randić index `R(G) = ∑_{uv ∈ E(G)} 1 / √(d_G(u) d_G(v))` of a finite simple graph `G`. -/
noncomputable def randicIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ∑ e ∈ G.edgeFinset,
    1 / Real.sqrt (Sym2.lift ⟨fun u v => ((G.degree u * G.degree v : ℕ) : ℝ),
      fun u v => congrArg Nat.cast (Nat.mul_comm (G.degree u) (G.degree v))⟩ e)

open Classical in
/-- The harmonic index `H(G) = ∑_{uv ∈ E(G)} 2 / (d_G(u) + d_G(v))` of a finite simple graph `G`. -/
noncomputable def harmonicIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ∑ e ∈ G.edgeFinset,
    2 / Sym2.lift ⟨fun u v => ((G.degree u + G.degree v : ℕ) : ℝ),
      fun u v => congrArg Nat.cast (Nat.add_comm (G.degree u) (G.degree v))⟩ e

open Classical in
/-- The modified Randić index `R'(G) = ∑_{uv ∈ E(G)} 1 / max(d_G(u), d_G(v))` of a finite simple
graph `G`. -/
noncomputable def modifiedRandicIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ∑ e ∈ G.edgeFinset,
    1 / Sym2.lift ⟨fun u v => ((max (G.degree u) (G.degree v) : ℕ) : ℝ),
      fun u v => congrArg Nat.cast (Nat.max_comm (G.degree u) (G.degree v))⟩ e

/-- The Zhang–Wu lower-bound function `f(n)` equals `1` for `n = 2` and
`(n - 3) / 4 + 3 / (2 √2)` otherwise. -/
noncomputable def zhangWuBound (n : ℕ) : ℝ :=
  if n = 2 then 1 else ((n - 3 : ℕ) : ℝ) / 4 + 3 / (2 * Real.sqrt 2)

/-- A simple graph `G` is claw-free (contains no induced `K_{1, 3}`) if among any three distinct
neighbors of any vertex at least two are adjacent. -/
def IsClawFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃c x y z : V⦄, G.Adj c x → G.Adj c y → G.Adj c z → x ≠ y → x ≠ z → y ≠ z →
    G.Adj x y ∨ G.Adj x z ∨ G.Adj y z

open Classical in
/-- A simple graph `G` admits a Krausz `(2, 1)`-clique cover (characterizing line graphs of finite
loopless multigraphs, with no edge-disjointness requirement) if a finite family of cliques of `G`
covers every edge and contains every vertex at most twice. -/
def IsKrauszCover {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (C : Fin k → Finset V),
    (∀ i, G.IsClique (C i : Set V)) ∧
    (∀ ⦃u v⦄, G.Adj u v → ∃ i, u ∈ C i ∧ v ∈ C i) ∧
    ∀ v, (univ.filter (fun i => v ∈ C i)).card ≤ 2

open Classical in
/-- The edge-normalized ratio `I(L(F)) / |E(F)|` of a graph invariant `I` on the line graph of
`F`. -/
noncomputable def lineGraphRatio.{u}
    (I : ∀ {W : Type u} [Fintype W], SimpleGraph W → ℝ)
    {V : Type u} [Fintype V] (F : SimpleGraph V) : ℝ :=
  I F.lineGraph / (F.edgeFinset.card : ℝ)

open Classical in
/-- For every finite simple graph `G` (the first inequality holding unconditionally, and the full
chain whenever `G` has no isolated vertices),
`modifiedRandicIndex G ≤ harmonicIndex G ≤ randicIndex G ≤ |V(G)| / 2`. -/
theorem index_chain {V : Type*} [Fintype V] (G : SimpleGraph V) :
    modifiedRandicIndex G ≤ harmonicIndex G ∧
    harmonicIndex G ≤ randicIndex G ∧
    randicIndex G ≤ (Fintype.card V : ℝ) / 2 := by
  sorry

open Classical in
/-- Every graph admitting a Krausz `(2, 1)`-clique cover is claw-free. -/
theorem isClawFree_of_isKrauszCover {V : Type*} {G : SimpleGraph V} (h : IsKrauszCover G) :
    IsClawFree G := by
  sorry

open Classical in
/-- The line graph of every finite simple graph admits a Krausz `(2, 1)`-clique cover (indexed by
the vertices of the underlying graph). -/
theorem lineGraph_isKrauszCover {V : Type*} [Finite V] (F : SimpleGraph V) :
    IsKrauszCover F.lineGraph := by
  sorry

/-- The line graph of every finite simple graph is claw-free. -/
theorem lineGraph_isClawFree {V : Type*} [Finite V] (F : SimpleGraph V) :
    IsClawFree F.lineGraph := by
  sorry

end Indices

section BipWitness

/-- Vertex set of the two-level simple bipartite graph `F_{s, k, m}`: `k` core hubs, `s` primary
branch vertices, `s m` subdivision vertices, and `s m` pendant leaves (total `k + s + 2 s m`). -/
abbrev BipWitnessVert (s k m : ℕ) : Type :=
  Fin k ⊕ Fin s ⊕ (Fin s × Fin m) ⊕ (Fin s × Fin m)

/-- The two-level simple bipartite graph `F_{s, k, m}` obtained from `K_{k, s}` by attaching `m`
subdivided pendant paths of length `2` to each of the `s` vertices on the `s`-side. -/
def BipWitness (s k m : ℕ) : SimpleGraph (BipWitnessVert s k m) :=
  SimpleGraph.fromRel fun u v => match u, v with
    | .inl _, .inr (.inl _) => True
    | .inr (.inl i), .inr (.inr (.inl p)) => i = p.1
    | .inr (.inr (.inl p)), .inr (.inr (.inr q)) => p = q
    | _, _ => False

open Classical in
/-- For `s, k, m ≥ 1`, `BipWitness s k m` is connected and bipartite, with `k + s + 2 s m`
vertices and `s (k + 2 m)` edges. -/
theorem bipWitness_basic {s k m : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (BipWitness s k m).Connected ∧
    (BipWitness s k m).IsBipartite ∧
    Fintype.card (BipWitnessVert s k m) = k + s + 2 * (s * m) ∧
    (BipWitness s k m).edgeFinset.card = s * (k + 2 * m) := by
  sorry

open Classical in
/-- Exact closed-form formulas for the Randić, harmonic, and modified Randić indices of
`L(BipWitness s k m)` for all `s, k, m ≥ 1`. -/
theorem bipWitness_lineGraph_indices {s k m : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    let a : ℝ := (s : ℝ) + k + m - 2
    let b : ℝ := (k : ℝ) + m
    randicIndex (BipWitness s k m).lineGraph =
      (s : ℝ) * ((k : ℝ) * ((s : ℝ) + k - 2) / (2 * a) +
        (m : ℝ) * ((m : ℝ) - 1) / (2 * b) +
        (k : ℝ) * (m : ℝ) / Real.sqrt (a * b) +
        (m : ℝ) / Real.sqrt b) ∧
    harmonicIndex (BipWitness s k m).lineGraph =
      (s : ℝ) * ((k : ℝ) * ((s : ℝ) + k - 2) / (2 * a) +
        (m : ℝ) * ((m : ℝ) - 1) / (2 * b) +
        2 * (k : ℝ) * (m : ℝ) / (a + b) +
        2 * (m : ℝ) / (b + 1)) ∧
    modifiedRandicIndex (BipWitness s k m).lineGraph =
      (s : ℝ) * ((k : ℝ) * ((s : ℝ) + k - 2) / (2 * a) +
        (m : ℝ) * ((m : ℝ) - 1) / (2 * b) +
        (k : ℝ) * (m : ℝ) / max a b +
        (m : ℝ) / b) := by
  sorry

open Classical in
/-- Explicit connected simple bipartite disproof of the second question of Ilic's Problem 3.6
(and of both Zhang–Wu claw-free Randić conjectures restricted to line graphs of simple bipartite
graphs): `F = BipWitness 500000 500 1500` has `1 750 000 000` edges and satisfies
`R'(L(F)) ≤ H(L(F)) ≤ R(L(F)) < |E(F)| / 4 < zhangWuBound |E(F)|`. -/
theorem bipWitness_disproves_quarter :
    let F := BipWitness 500000 500 1500
    F.Connected ∧
    F.IsBipartite ∧
    F.edgeFinset.card = 1750000000 ∧
    randicIndex F.lineGraph < (F.edgeFinset.card : ℝ) / 4 ∧
    harmonicIndex F.lineGraph < (F.edgeFinset.card : ℝ) / 4 ∧
    modifiedRandicIndex F.lineGraph < (F.edgeFinset.card : ℝ) / 4 ∧
    randicIndex F.lineGraph < zhangWuBound F.edgeFinset.card := by
  sorry

open Classical in
/-- Negative answer to the second question of Ilic's Problem 3.6: there exists a finite connected
simple graph `F` with at least two edges such that `R(L(F)) ≤ |E(F)| / 4`. -/
theorem not_lineGraph_randic_gt_quarter :
    ¬ (∀ (V : Type) [Fintype V] (F : SimpleGraph V),
        F.Connected → 2 ≤ F.edgeFinset.card →
          (F.edgeFinset.card : ℝ) / 4 < randicIndex F.lineGraph) := by
  sorry

open Classical in
/-- Exact asymptotic infimum of the two-level simple bipartite family `BipWitness s k m`:
`inf_{s, k, m ≥ 1} R(L(F_{s, k, m})) / |E(F_{s, k, m})| = √3 - 3 / 2`, matching Ilic's two-level
multigraph barrier. -/
theorem isGLB_bipWitness_randicRatio :
    IsGLB {r : ℝ | ∃ s k m : ℕ, 1 ≤ s ∧ 1 ≤ k ∧ 1 ≤ m ∧
      r = lineGraphRatio randicIndex (BipWitness s k m)} (Real.sqrt 3 - 3 / 2) := by
  sorry

end BipWitness

section TwoNinthsLower

open Classical in
/-- Universal sharp `2 / 9` lower bound: every finite nonempty simple graph `G` without isolated
vertices that admits a Krausz `(2, 1)`-clique cover (in particular every connected loopless
multigraph line graph of order at least `2` and every connected simple line graph with at least two
edges) satisfies the strict inequality `(2 / 9) |V(G)| < R'(G)`. -/
theorem krauszCover_modifiedRandic_gt_two_ninths {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hK : IsKrauszCover G) (hdeg : ∀ v : V, 1 ≤ G.degree v) :
    (2 / 9 : ℝ) * (Fintype.card V : ℝ) < modifiedRandicIndex G := by
  sorry

open Classical in
/-- For every finite connected simple graph `F` with at least two edges, all three topological
indices of `L(F)` strictly exceed `(2 / 9) |E(F)|`:
`(2 / 9) |E(F)| < R'(L(F)) ≤ H(L(F)) ≤ R(L(F))`. -/
theorem lineGraph_indices_gt_two_ninths {V : Type*} [Fintype V] (F : SimpleGraph V)
    (hconn : F.Connected) (he : 2 ≤ F.edgeFinset.card) :
    (2 / 9 : ℝ) * (F.edgeFinset.card : ℝ) < modifiedRandicIndex F.lineGraph ∧
    modifiedRandicIndex F.lineGraph ≤ harmonicIndex F.lineGraph ∧
    harmonicIndex F.lineGraph ≤ randicIndex F.lineGraph := by
  sorry

end TwoNinthsLower

section Cascades

/-- Vertex set of the unified single-scale `(m + 1)`-level simple bipartite cascade
`LayeredBip c leaf k m B`, with branching factor `c`, optional pendant leaf layer `leaf`, bottom
degree parameter `k`, depth parameter `m`, and scale `B`:
* a top hub layer `Fin (k * B ^ m)`,
* `m + 1` intermediate layers `Σ j : Fin (m + 1), Fin (c ^ j.1 * k * B ^ (m + 1 + j.1))`,
* and, when `leaf = true`, a pendant leaf layer `Fin (c ^ m * k * B ^ (2 * m + 1))`. -/
abbrev LayeredBipVert (c : ℕ) (leaf : Bool) (k m B : ℕ) : Type :=
  Fin (k * B ^ m) ⊕
  (Σ j : Fin (m + 1), Fin (c ^ j.1 * k * B ^ (m + 1 + j.1))) ⊕
  Fin (if leaf then c ^ m * k * B ^ (2 * m + 1) else 0)

/-- The unified single-scale simple bipartite cascade `LayeredBip c leaf k m B`. -/
def LayeredBip (c : ℕ) (leaf : Bool) (k m B : ℕ) :
    SimpleGraph (LayeredBipVert c leaf k m B) :=
  SimpleGraph.fromRel fun u v => match u, v with
    | .inl _, .inr (.inl ⟨j, _⟩) => j.1 = 0
    | .inr (.inl ⟨j₁, x⟩), .inr (.inl ⟨j₂, y⟩) =>
        j₂.1 = j₁.1 + 1 ∧ x.1 / (k * B ^ (m - j₂.1)) = y.1 / (c * (k * B ^ (m - j₁.1)))
    | .inr (.inl ⟨j, x⟩), .inr (.inr z) =>
        match leaf, z with
        | true, w => j.1 = m ∧ x.1 = w.1
        | false, e => Fin.elim0 e
    | _, _ => False

/-- The binary `(m + 1)`-level simple bipartite cascade approaching `2 / 9` (`c = 2`, pendant leaf
layer enabled, `k = 1`). -/
abbrev BipCascade (m B : ℕ) : SimpleGraph (LayeredBipVert 2 true 1 m B) :=
  LayeredBip 2 true 1 m B

/-- The equal-split `(m + 1)`-level simple bipartite cascade of minimum degree `k` approaching
`1 / 4` (`c = 1`, no pendant leaf layer). -/
abbrev MinDegCascade (k m B : ℕ) : SimpleGraph (LayeredBipVert 1 false k m B) :=
  LayeredBip 1 false k m B

open Classical in
/-- Quantitative rate theorem for the `(m + 1)`-level connected simple bipartite cascade
`BipCascade m B`: for all `m ≥ 1` and `B ≥ 2`, `BipCascade m B` is connected and bipartite with
`(3 · 2^m - 1) B^{2 m + 1}` edges and satisfies
`R(L(BipCascade m B)) / |E(BipCascade m B)| < 2 / 9 + 1 / (18 (3 · 2^m - 1)) + 2 / √B`. -/
theorem bipCascade_properties {m B : ℕ} (hm : 1 ≤ m) (hB : 2 ≤ B) :
    (BipCascade m B).Connected ∧
    (BipCascade m B).IsBipartite ∧
    (BipCascade m B).edgeFinset.card = (3 * 2 ^ m - 1) * B ^ (2 * m + 1) ∧
    lineGraphRatio randicIndex (BipCascade m B) <
      2 / 9 + 1 / (18 * (3 * (2 : ℝ) ^ m - 1)) + 2 / Real.sqrt B := by
  sorry

open Classical in
/-- Explicit finite three-level connected simple bipartite graph (`BipCascade 2 1000000`) whose
line graph strictly breaks the two-level barrier `√3 - 3 / 2`:
`R(L(F)) / |E(F)| < 23 / 100 < √3 - 3 / 2`. -/
theorem bipCascade_beats_two_level :
    let F := BipCascade 2 1000000
    F.Connected ∧
    F.IsBipartite ∧
    2 ≤ F.edgeFinset.card ∧
    lineGraphRatio randicIndex F < 23 / 100 ∧
    (23 / 100 : ℝ) < Real.sqrt 3 - 3 / 2 := by
  sorry

open Classical in
/-- Exact universal sharp infimum `2 / 9`: simultaneously for the Randić index `R`, the harmonic
index `H`, and the modified Randić index `R'`, the greatest lower bound of the edge-normalized
line-graph ratio equals `2 / 9` across:
1. line graphs of finite connected simple bipartite graphs with at least two edges,
2. line graphs of finite connected simple graphs with at least two edges, and
3. finite connected Krausz `(2, 1)`-clique-covered simple graphs (hence finite connected loopless
   multigraph line graphs) of order at least `2`. -/
theorem isGLB_lineGraph_ratios_two_ninths :
    (IsGLB {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
        F.Connected ∧ F.IsBipartite ∧ 2 ≤ F.edgeFinset.card ∧
        r = lineGraphRatio randicIndex F} (2 / 9) ∧
      IsGLB {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
        F.Connected ∧ 2 ≤ F.edgeFinset.card ∧
        r = lineGraphRatio randicIndex F} (2 / 9) ∧
      IsGLB {r : ℝ | ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
        G.Connected ∧ IsKrauszCover G ∧ 2 ≤ Fintype.card W ∧
        r = randicIndex G / (Fintype.card W : ℝ)} (2 / 9)) ∧
    (IsGLB {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
        F.Connected ∧ F.IsBipartite ∧ 2 ≤ F.edgeFinset.card ∧
        r = lineGraphRatio harmonicIndex F} (2 / 9) ∧
      IsGLB {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
        F.Connected ∧ 2 ≤ F.edgeFinset.card ∧
        r = lineGraphRatio harmonicIndex F} (2 / 9) ∧
      IsGLB {r : ℝ | ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
        G.Connected ∧ IsKrauszCover G ∧ 2 ≤ Fintype.card W ∧
        r = harmonicIndex G / (Fintype.card W : ℝ)} (2 / 9)) ∧
    (IsGLB {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
        F.Connected ∧ F.IsBipartite ∧ 2 ≤ F.edgeFinset.card ∧
        r = lineGraphRatio modifiedRandicIndex F} (2 / 9) ∧
      IsGLB {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
        F.Connected ∧ 2 ≤ F.edgeFinset.card ∧
        r = lineGraphRatio modifiedRandicIndex F} (2 / 9) ∧
      IsGLB {r : ℝ | ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
        G.Connected ∧ IsKrauszCover G ∧ 2 ≤ Fintype.card W ∧
        r = modifiedRandicIndex G / (Fintype.card W : ℝ)} (2 / 9)) := by
  sorry

open Classical in
/-- Strict improvement of the upper bound in the first question of Ilic's Problem 3.6: over all
finite connected claw-free simple graphs `G` of order at least `2`,
`inf R(G) / |V(G)| ≤ 2 / 9 < √3 - 3 / 2`. -/
theorem clawFree_randicRatio_sInf_le_two_ninths :
    sInf {r : ℝ | ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      G.Connected ∧ IsClawFree G ∧ 2 ≤ Fintype.card W ∧
      r = randicIndex G / (Fintype.card W : ℝ)} ≤ 2 / 9 ∧
    (2 / 9 : ℝ) < Real.sqrt 3 - 3 / 2 := by
  sorry

end Cascades

section Dichotomies

open Classical in
/-- Positive half of the sharp minimum-degree dichotomy: for every finite simple graph `F` with at
least one edge and minimum degree at least `2` (no connectedness required),
`|E(F)| / 4 < R'(L(F)) ≤ H(L(F)) ≤ R(L(F))`. -/
theorem minDeg_two_lineGraph_modifiedRandic_gt_quarter {V : Type*} [Fintype V]
    (F : SimpleGraph V) (he : 1 ≤ F.edgeFinset.card) (hdeg : ∀ v : V, 2 ≤ F.degree v) :
    (F.edgeFinset.card : ℝ) / 4 < modifiedRandicIndex F.lineGraph := by
  sorry

open Classical in
/-- Sharpness of the minimum-degree dichotomy for every prescribed minimum degree `k ≥ 2`: over
finite connected simple bipartite graphs `F` with `δ(F) ≥ k`, the greatest lower bound of
`R(L(F)) / |E(F)|`, `H(L(F)) / |E(F)|`, and `R'(L(F)) / |E(F)|` is `1 / 4`. -/
theorem isGLB_minDeg_lineGraph_ratios_quarter {k : ℕ} (hk : 2 ≤ k) :
    IsGLB {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
      F.Connected ∧ F.IsBipartite ∧ (∀ v, k ≤ F.degree v) ∧ 2 ≤ F.edgeFinset.card ∧
      r = lineGraphRatio randicIndex F} (1 / 4) ∧
    IsGLB {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
      F.Connected ∧ F.IsBipartite ∧ (∀ v, k ≤ F.degree v) ∧ 2 ≤ F.edgeFinset.card ∧
      r = lineGraphRatio harmonicIndex F} (1 / 4) ∧
    IsGLB {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
      F.Connected ∧ F.IsBipartite ∧ (∀ v, k ≤ F.degree v) ∧ 2 ≤ F.edgeFinset.card ∧
      r = lineGraphRatio modifiedRandicIndex F} (1 / 4) := by
  sorry

/-- The `4`-vertex path graph `P_4` on `Fin 4`, with edges `0–1`, `1–2`, and `2–3`. -/
def PathFour : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j => i.1 + 1 = j.1

/-- The subdivided star `S_k` (`2 k + 1` vertices, `2 k` edges): a center adjacent to `k`
subdivision vertices, each adjacent to its own pendant leaf. -/
def SubdividedStar (k : ℕ) : SimpleGraph (Unit ⊕ Fin k ⊕ Fin k) :=
  SimpleGraph.fromRel fun u v => match u, v with
    | .inl _, .inr (.inl _) => True
    | .inr (.inl i), .inr (.inr j) => i = j
    | _, _ => False

/-- The unicyclic subdivided star `U_k` (`2 k + 1` vertices, `2 k + 1` edges for `k ≥ 2`), obtained
from `SubdividedStar k` by adding the single edge between the first two subdivision vertices. -/
def UnicyclicSubdividedStar (k : ℕ) : SimpleGraph (Unit ⊕ Fin k ⊕ Fin k) :=
  SimpleGraph.fromRel fun u v => match u, v with
    | .inl _, .inr (.inl _) => True
    | .inr (.inl i), .inr (.inr j) => i = j
    | .inr (.inl i), .inr (.inl j) => i.1 = 0 ∧ j.1 = 1
    | _, _ => False

open Classical in
/-- Sharp vertex-order lower bound (Zou–Zhong; strengthening Zhang–Wu and Wang–Wu–Wang): for every
finite connected simple graph `F` with at least two edges, `|V(F)| / 4 ≤ R'(L(F))`, with equality
if and only if `F` is isomorphic to `P_4`. -/
theorem lineGraph_modifiedRandic_ge_vertex_quarter {V : Type*} [Fintype V] (F : SimpleGraph V)
    (hconn : F.Connected) (he : 2 ≤ F.edgeFinset.card) :
    (Fintype.card V : ℝ) / 4 ≤ modifiedRandicIndex F.lineGraph ∧
    (modifiedRandicIndex F.lineGraph = (Fintype.card V : ℝ) / 4 ↔ Nonempty (F ≃g PathFour)) := by
  sorry

open Classical in
/-- Positive half of the sharp cyclomatic dichotomy: every finite tree `F` with at least two edges
and every finite connected unicyclic simple graph `F` (i.e., `F.Connected` and `|E(F)| = |V(F)|`)
satisfies the strict inequality `|E(F)| / 4 < R'(L(F)) ≤ H(L(F)) ≤ R(L(F))`. -/
theorem tree_and_unicyclic_lineGraph_gt_quarter {V : Type*} [Fintype V] (F : SimpleGraph V) :
    (F.IsTree → 2 ≤ F.edgeFinset.card →
      (F.edgeFinset.card : ℝ) / 4 < modifiedRandicIndex F.lineGraph) ∧
    (F.Connected → F.edgeFinset.card = Fintype.card V → 1 ≤ F.edgeFinset.card →
      (F.edgeFinset.card : ℝ) / 4 < modifiedRandicIndex F.lineGraph) := by
  sorry

open Classical in
/-- Exact `IsGLB = 1 / 4` simultaneously for the Randić, harmonic, and modified Randić line-graph
ratios over finite trees (with at least two edges) and over finite connected unicyclic simple
graphs. -/
theorem isGLB_tree_and_unicyclic_ratios_quarter :
    (IsGLB {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
        F.IsTree ∧ 2 ≤ F.edgeFinset.card ∧ r = lineGraphRatio randicIndex F} (1 / 4) ∧
      IsGLB {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
        F.IsTree ∧ 2 ≤ F.edgeFinset.card ∧ r = lineGraphRatio harmonicIndex F} (1 / 4) ∧
      IsGLB {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
        F.IsTree ∧ 2 ≤ F.edgeFinset.card ∧ r = lineGraphRatio modifiedRandicIndex F} (1 / 4)) ∧
    (IsGLB {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
        F.Connected ∧ F.edgeFinset.card = Fintype.card V ∧ 1 ≤ F.edgeFinset.card ∧
        r = lineGraphRatio randicIndex F} (1 / 4) ∧
      IsGLB {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
        F.Connected ∧ F.edgeFinset.card = Fintype.card V ∧ 1 ≤ F.edgeFinset.card ∧
        r = lineGraphRatio harmonicIndex F} (1 / 4) ∧
      IsGLB {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
        F.Connected ∧ F.edgeFinset.card = Fintype.card V ∧ 1 ≤ F.edgeFinset.card ∧
        r = lineGraphRatio modifiedRandicIndex F} (1 / 4)) := by
  sorry

open Classical in
/-- Simultaneous necessary structural conditions on every counterexample `F` to the second question
of Ilic's Problem 3.6: if `F` is a finite connected simple graph with `|E(F)| ≥ 2` and
`R(L(F)) ≤ |E(F)| / 4`, then `F` has at least one pendant vertex (`δ(F) = 1`), cyclomatic number
at least `2` (`|E(F)| ≥ |V(F)| + 1`), and at least one edge of line-graph degree at least `5`
(`Δ(L(F)) ≥ 5`). -/
theorem counterexample_necessary_conditions {V : Type*} [Fintype V] (F : SimpleGraph V)
    (hconn : F.Connected) (he : 2 ≤ F.edgeFinset.card)
    (hle : randicIndex F.lineGraph ≤ (F.edgeFinset.card : ℝ) / 4) :
    (∃ v : V, F.degree v = 1) ∧
    Fintype.card V + 1 ≤ F.edgeFinset.card ∧
    (∃ e : F.edgeSet, 5 ≤ F.lineGraph.degree e) := by
  sorry

end Dichotomies

end Arxiv261204870

end
