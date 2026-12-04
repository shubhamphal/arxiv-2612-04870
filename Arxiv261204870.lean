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

/-!
# The Sharp `2 / 9` Randić Bound for Line Graphs and Counterexamples to the `1 / 4` Problem

We resolve the second question of Problem 3.6 of Aleksandar Ilic (*A sharp lower bound for line
graphs and counterexamples to two claw-free Randic conjectures*, 2026) in the negative, determine
the exact universal infimum `2 / 9` for the Randić, harmonic, and modified Randić edge-normalized
ratios of line graphs of finite connected simple graphs (already attained on line graphs of
connected simple bipartite graphs and holding across all finite Krausz `(2, 1)`-clique-covered
graphs without isolated vertices), strictly improve the upper bound in the first question of
Problem 3.6 from `√3 - 3 / 2` to `2 / 9`, and establish the sharp `1 / 4` structural dichotomies
for minimum degree at least `2` and for trees and connected unicyclic simple graphs.

## Main results

* `index_chain`, `isClawFree_of_isKrauszCover`, `lineGraph_isKrauszCover`, `lineGraph_isClawFree`:
  the inequality chain `R'(G) ≤ H(G) ≤ R(G) ≤ |V(G)| / 2` and claw-freeness of Krausz covers.
* `bipWitness_basic`, `bipWitness_lineGraph_indices`, `bipWitness_disproves_quarter`,
  `not_lineGraph_randic_gt_quarter`, `isGLB_bipWitness_randicRatio`: explicit connected simple
  bipartite counterexamples `F_{s, k, m}` (including `F_{500000, 500, 1500}`) refuting
  `R(L(F)) > |E(F)| / 4` and Zhang–Wu's `f(n)` bound, with exact two-level infimum `√3 - 3 / 2`.
* `krauszCover_modifiedRandic_gt_two_ninths`, `lineGraph_indices_gt_two_ninths`: the strict
  universal lower bound `(2 / 9) |V(G)| < R'(G) ≤ H(G) ≤ R(G)` for all finite nonempty Krausz
  `(2, 1)`-clique-covered graphs without isolated vertices and all line graphs with `|E(F)| ≥ 2`.
* `bipCascade_properties`, `bipCascade_beats_two_level`, `isGLB_lineGraph_ratios_two_ninths`,
  `clawFree_randicRatio_sInf_le_two_ninths`: multi-level connected simple bipartite cascades
  converging to `2 / 9` at rate `2 / 9 + 1 / (18 (3 · 2^m - 1)) + O(B^{-1/2})`, giving exact
  `IsGLB = 2 / 9` for `R`, `H`, and `R'` and improving the claw-free infimum bound to `≤ 2 / 9`.
* `minDeg_two_lineGraph_modifiedRandic_gt_quarter`, `isGLB_minDeg_lineGraph_ratios_quarter`,
  `lineGraph_modifiedRandic_ge_vertex_quarter`, `tree_and_unicyclic_lineGraph_gt_quarter`,
  `isGLB_tree_and_unicyclic_ratios_quarter`, `counterexample_necessary_conditions`: sharp `1 / 4`
  minimum-degree (`δ(F) ≥ k ≥ 2`) and cyclomatic (tree and unicyclic) dichotomies, exact `P_4`
  equality for `R'(L(F)) ≥ |V(F)| / 4`, and necessary conditions on all counterexamples.
-/

@[expose] public section

namespace Arxiv261204870

open Finset

/-! ### Section 1. Topological indices, Krausz `(2, 1)`-clique covers, and star expansion -/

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
private lemma ordered_edge_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (w : ℕ → ℕ → ℝ)
    (hw : ∀ a b, w a b = w b a) :
    (∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v => w (G.degree u) (G.degree v), fun _ _ => hw _ _⟩ e) =
    (1 / 2 : ℝ) * ∑ u : V, ∑ v ∈ G.neighborFinset u, w (G.degree u) (G.degree v) := by
  let f : Sym2 V → ℝ := Sym2.lift ⟨fun u v => w (G.degree u) (G.degree v), fun u v => hw _ _⟩
  suffices h : ∑ u : V, ∑ v ∈ G.neighborFinset u, w (G.degree u) (G.degree v) =
      2 * ∑ e ∈ G.edgeFinset, f e by linarith
  have h1 : ∀ e ∈ G.edgeFinset,
      (univ.filter fun p : V × V => s(p.1, p.2) = e).card = 2 := by
    intro e he
    rcases e with ⟨a, b⟩
    have hne : a ≠ b := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
    have hset : (univ.filter fun p : V × V => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_univ, true_and, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
        Prod.swap_prod_mk, mem_insert, mem_singleton]
    rw [hset, card_pair (fun h => hne (Prod.mk.inj h).1)]
  have h2 : (∑ u : V, ∑ v ∈ G.neighborFinset u, w (G.degree u) (G.degree v)) =
      ∑ p ∈ univ.filter (fun p : V × V => G.Adj p.1 p.2), f s(p.1, p.2) := by
    have h1' : ∀ u : V, (∑ v ∈ G.neighborFinset u, w (G.degree u) (G.degree v)) =
        ∑ v : V, if G.Adj u v then f s(u, v) else 0 := fun u => by
      rw [← sum_filter]; exact sum_congr (by ext v; simp) fun _ _ => rfl
    simp_rw [h1']; rw [← Fintype.sum_prod_type', sum_filter]
  let P : Finset (V × V) := univ.filter (fun p : V × V => G.Adj p.1 p.2)
  have hfb := (sum_fiberwise_of_maps_to (s := P) (g := fun p : V × V => s(p.1, p.2))
    (t := G.edgeFinset) (fun p hp => SimpleGraph.mem_edgeFinset.mpr (mem_filter.mp hp).2)
    (fun p => f s(p.1, p.2))).symm
  rw [h2, hfb, mul_sum]
  refine sum_congr rfl fun e he => ?_
  have hfib : (univ.filter (fun p : V × V => G.Adj p.1 p.2)).filter
      (fun p : V × V => s(p.1, p.2) = e) = univ.filter (fun p : V × V => s(p.1, p.2) = e) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro hpe
    exact SimpleGraph.mem_edgeFinset.mp (hpe ▸ he)
  rw [hfib, sum_congr rfl (fun p hp => congrArg f (mem_filter.mp hp).2), sum_const, h1 e he]
  simp [nsmul_eq_mul]

open Classical in
private lemma randicIndex_eq_lift {V : Type*} [Fintype V] (G : SimpleGraph V) :
    randicIndex G = ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v => 1 / Real.sqrt ((G.degree u * G.degree v : ℕ) : ℝ),
        fun u v => by dsimp only; rw [Nat.mul_comm]⟩ e :=
  sum_congr rfl fun e _ => Sym2.ind (fun _ _ => rfl) e

open Classical in
private lemma harmonicIndex_eq_lift {V : Type*} [Fintype V] (G : SimpleGraph V) :
    harmonicIndex G = ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v => 2 / ((G.degree u + G.degree v : ℕ) : ℝ),
        fun u v => by dsimp only; rw [Nat.add_comm]⟩ e :=
  sum_congr rfl fun e _ => Sym2.ind (fun _ _ => rfl) e

open Classical in
private lemma modifiedRandicIndex_eq_lift {V : Type*} [Fintype V] (G : SimpleGraph V) :
    modifiedRandicIndex G = ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v => 1 / ((max (G.degree u) (G.degree v) : ℕ) : ℝ),
        fun u v => by dsimp only; rw [Nat.max_comm]⟩ e :=
  sum_congr rfl fun e _ => Sym2.ind (fun _ _ => rfl) e

open Classical in
private lemma weight_chain {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (1 : ℝ) / ((max a b : ℕ) : ℝ) ≤ 2 / ((a + b : ℕ) : ℝ) ∧
    2 / ((a + b : ℕ) : ℝ) ≤ 1 / Real.sqrt ((a * b : ℕ) : ℝ) ∧
    1 / Real.sqrt ((a * b : ℕ) : ℝ) ≤ (1 / ((a : ℝ)) + 1 / ((b : ℝ))) / 2 := by
  have ra : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have rb : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have rm : (0 : ℝ) < (max a b : ℕ) := by
    exact_mod_cast lt_of_lt_of_le (by omega) (le_max_left a b)
  have rab : (0 : ℝ) < (a + b : ℕ) := by push_cast; positivity
  have rs : (0 : ℝ) < Real.sqrt ((a * b : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (by push_cast; positivity)
  have hle_a : (a : ℝ) ≤ (max a b : ℕ) := by exact_mod_cast le_max_left a b
  have hle_b : (b : ℝ) ≤ (max a b : ℕ) := by exact_mod_cast le_max_right a b
  have hsq : 2 * Real.sqrt ((a * b : ℕ) : ℝ) ≤ ((a + b : ℕ) : ℝ) := by
    have h0 : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
    have h1 : Real.sqrt ((a * b : ℕ) : ℝ) = Real.sqrt a * Real.sqrt b := by
      push_cast; exact Real.sqrt_mul ra.le b
    rw [h1]; push_cast
    nlinarith [Real.sq_sqrt ra.le, Real.sq_sqrt rb.le]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ rm rab, Nat.cast_add]; linarith
  · rw [div_le_div_iff₀ rab rs]; linarith
  · have h3 : (1 / (a : ℝ) + 1 / (b : ℝ)) / 2 = ((a + b : ℕ) : ℝ) / (2 * ((a * b : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    rw [h3, div_le_div_iff₀ rs (by push_cast; positivity)]
    have hss : Real.sqrt ((a * b : ℕ) : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ) = ((a * b : ℕ) : ℝ) :=
      Real.mul_self_sqrt (by push_cast; positivity)
    nlinarith

open Classical in
/-- For every finite simple graph `G` (the first inequality holding unconditionally, and the full
chain whenever `G` has no isolated vertices),
`modifiedRandicIndex G ≤ harmonicIndex G ≤ randicIndex G ≤ |V(G)| / 2`. -/
theorem index_chain {V : Type*} [Fintype V] (G : SimpleGraph V) :
    modifiedRandicIndex G ≤ harmonicIndex G ∧
    harmonicIndex G ≤ randicIndex G ∧
    randicIndex G ≤ (Fintype.card V : ℝ) / 2 := by
  have hedge : ∀ e ∈ G.edgeFinset, ∃ u v, e = s(u, v) ∧ 1 ≤ G.degree u ∧ 1 ≤ G.degree v := by
    intro e he
    rcases e with ⟨u, v⟩
    have hadj : G.Adj u v := by
      have h' : s(u, v) ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he; exact h'
    exact ⟨u, v, rfl, card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩,
      card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm⟩⟩
  refine ⟨sum_le_sum fun e he => ?_, sum_le_sum fun e he => ?_, ?_⟩
  · rcases hedge e he with ⟨u, v, rfl, hu, hv⟩
    exact (weight_chain hu hv).1
  · rcases hedge e he with ⟨u, v, rfl, hu, hv⟩
    exact (weight_chain hu hv).2.1
  · calc randicIndex G
        ≤ ∑ e ∈ G.edgeFinset, Sym2.lift
            ⟨fun u v => (1 / (G.degree u : ℝ) + 1 / (G.degree v : ℝ)) / 2,
              fun u v => by ring⟩ e := by
          refine sum_le_sum fun e he => ?_
          rcases hedge e he with ⟨u, v, rfl, hu, hv⟩
          exact (weight_chain hu hv).2.2
      _ = (1 / 2 : ℝ) * ∑ u : V, ∑ v ∈ G.neighborFinset u,
            (1 / (G.degree u : ℝ) + 1 / (G.degree v : ℝ)) / 2 :=
          ordered_edge_sum G (fun a b => (1 / (a : ℝ) + 1 / (b : ℝ)) / 2) (fun _ _ => by ring)
      _ = (1 / 2 : ℝ) * ∑ u : V, ∑ _v ∈ G.neighborFinset u, 1 / (G.degree u : ℝ) := by
          congr 1
          have hsym : (∑ u : V, ∑ v ∈ G.neighborFinset u, 1 / (G.degree v : ℝ)) =
              ∑ u : V, ∑ _v ∈ G.neighborFinset u, 1 / (G.degree u : ℝ) := by
            have hf : ∀ u : V, (∑ v ∈ G.neighborFinset u, 1 / (G.degree v : ℝ)) =
                ∑ v : V, if G.Adj u v then 1 / (G.degree v : ℝ) else 0 := fun u => by
              rw [← sum_filter]; exact sum_congr (by ext v; simp) fun _ _ => rfl
            have hg : ∀ v : V, (∑ u : V, if G.Adj u v then 1 / (G.degree v : ℝ) else 0) =
                ∑ _u ∈ G.neighborFinset v, 1 / (G.degree v : ℝ) := fun v => by
              rw [← sum_filter]; exact sum_congr (by ext u; simp [G.adj_comm]) fun _ _ => rfl
            simp_rw [hf]; rw [sum_comm]; exact sum_congr rfl fun v _ => hg v
          have hsp : (∑ u : V, ∑ v ∈ G.neighborFinset u,
              (1 / (G.degree u : ℝ) + 1 / (G.degree v : ℝ)) / 2) =
              ((∑ u : V, ∑ _v ∈ G.neighborFinset u, 1 / (G.degree u : ℝ)) +
               (∑ u : V, ∑ v ∈ G.neighborFinset u, 1 / (G.degree v : ℝ))) / 2 := by
            simp_rw [add_div, sum_add_distrib, ← Finset.sum_div]
          rw [hsp, hsym]; ring
      _ ≤ (Fintype.card V : ℝ) / 2 := by
          have hle : (∑ u : V, ∑ _v ∈ G.neighborFinset u, 1 / (G.degree u : ℝ)) ≤
              ∑ _u : V, (1 : ℝ) := by
            refine sum_le_sum fun u _ => ?_
            rw [sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
            by_cases hd : G.degree u = 0
            · simp [hd]
            · have hpos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
              rw [mul_one_div, div_self hpos.ne']
          have h1 : (∑ _u : V, (1 : ℝ)) = (Fintype.card V : ℝ) := by simp
          rw [h1] at hle; linarith

open Classical in
/-- Every graph admitting a Krausz `(2, 1)`-clique cover is claw-free. -/
theorem isClawFree_of_isKrauszCover {V : Type*} {G : SimpleGraph V} (h : IsKrauszCover G) :
    IsClawFree G := by
  rcases h with ⟨k, C, hcl, hcov, hle⟩
  intro c x y z hcx hcy hcz hxy hxz hyz
  obtain ⟨ix, hcx', hxx⟩ := hcov hcx
  obtain ⟨iy, hcy', hyy⟩ := hcov hcy
  obtain ⟨iz, hcz', hzz⟩ := hcov hcz
  let S : Finset (Fin k) := univ.filter (fun i => c ∈ C i)
  have hmx : ix ∈ S := mem_filter.mpr ⟨mem_univ _, hcx'⟩
  have hmy : iy ∈ S := mem_filter.mpr ⟨mem_univ _, hcy'⟩
  have hmz : iz ∈ S := mem_filter.mpr ⟨mem_univ _, hcz'⟩
  by_cases exy : ix = iy
  · subst exy; exact Or.inl (hcl ix hxx hyy hxy)
  · by_cases exz : ix = iz
    · subst exz; exact Or.inr (Or.inl (hcl ix hxx hzz hxz))
    · by_cases eyz : iy = iz
      · subst eyz; exact Or.inr (Or.inr (hcl iy hyy hzz hyz))
      · have hsub : ({ix, iy, iz} : Finset (Fin k)) ⊆ S := by
          intro i hi
          simp only [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl | rfl <;> assumption
        have h3 : ({ix, iy, iz} : Finset (Fin k)).card = 3 := by
          rw [card_insert_of_notMem (by simp [exy, exz]), card_pair eyz]
        exact absurd ((h3 ▸ card_le_card hsub).trans (hle c)) (by omega)

open Classical in
/-- The line graph of every finite simple graph admits a Krausz `(2, 1)`-clique cover (indexed by
the vertices of the underlying graph). -/
theorem lineGraph_isKrauszCover {V : Type*} [Finite V] (F : SimpleGraph V) :
    IsKrauszCover F.lineGraph := by
  cases nonempty_fintype V
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  refine ⟨Fintype.card V, fun i => univ.filter fun e : F.edgeSet => eV i ∈ (e : Sym2 V),
    fun i e₁ he₁ e₂ he₂ hne => ?_, fun e₁ e₂ hadj => ?_, fun e => ?_⟩
  · exact SimpleGraph.lineGraph_adj_iff_exists.mpr
      ⟨hne, eV i, (mem_filter.mp he₁).2, (mem_filter.mp he₂).2⟩
  · obtain ⟨_, v, hv₁, hv₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
    refine ⟨eV.symm v, mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    · rwa [Equiv.apply_symm_apply]
    · rwa [Equiv.apply_symm_apply]
  · rcases e with ⟨⟨u, v⟩, huv⟩
    have hsub : (univ.filter fun i : Fin (Fintype.card V) =>
        eV i ∈ (s(u, v) : Sym2 V)) ⊆ {eV.symm u, eV.symm v} := by
      intro i hi
      replace hi : eV i = u ∨ eV i = v := Sym2.mem_iff.mp (mem_filter.mp hi).2
      simp only [mem_insert, mem_singleton]
      rcases hi with h | h
      · exact Or.inl (eV.injective (by simpa using h))
      · exact Or.inr (eV.injective (by simpa using h))
    have hc : ({eV.symm u, eV.symm v} : Finset (Fin (Fintype.card V))).card ≤ 2 := by
      have h0 := card_insert_le (eV.symm u) {eV.symm v}
      rwa [card_singleton] at h0
    refine (card_le_card fun i hi => hsub ?_).trans hc
    have hf1 : ∀ {p : Fin (Fintype.card V) → Prop} {dp : DecidablePred p},
        i ∈ @filter _ p dp univ → p i := fun {p dp} h => ((@mem_filter _ p dp univ i).mp h).2
    have hf2 : ∀ {p : F.edgeSet → Prop} {dp : DecidablePred p} {e : F.edgeSet},
        e ∈ @filter _ p dp univ → p e := fun {p dp e} h => ((@mem_filter _ p dp univ e).mp h).2
    exact mem_filter.mpr ⟨mem_univ i, hf2 (hf1 hi)⟩

/-- The line graph of every finite simple graph is claw-free. -/
theorem lineGraph_isClawFree {V : Type*} [Finite V] (F : SimpleGraph V) :
    IsClawFree F.lineGraph :=
  isClawFree_of_isKrauszCover (lineGraph_isKrauszCover F)

open Classical in
private lemma lineGraph_card {V : Type*} [Fintype V] (F : SimpleGraph V) :
    Fintype.card F.edgeSet = F.edgeFinset.card :=
  by rw [← Fintype.card_coe]; exact Fintype.card_congr
    ⟨fun x => ⟨x.1, F.coe_edgeFinset.symm.subset x.2⟩,
     fun x => ⟨x.1, F.coe_edgeFinset.subset x.2⟩, fun _ => rfl, fun _ => rfl⟩

open Classical in
private lemma lineGraph_degree_of_adj {V : Type*} [Fintype V] (F : SimpleGraph V)
    {u v : V} (huv : F.Adj u v) :
    F.lineGraph.degree ⟨s(u, v), huv⟩ = F.degree u + F.degree v - 2 := by
  have hne : u ≠ v := F.ne_of_adj huv
  let e₀ : F.edgeSet := ⟨s(u, v), huv⟩
  let A : Finset F.edgeSet := univ.filter fun e => e ≠ e₀ ∧ u ∈ (e : Sym2 V)
  let B : Finset F.edgeSet := univ.filter fun e => e ≠ e₀ ∧ v ∈ (e : Sym2 V)
  have hN : F.lineGraph.neighborFinset e₀ = A ∪ B := by
    ext e
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.lineGraph_adj_iff_exists, mem_union,
      A, B, mem_filter, mem_univ, true_and, e₀, Sym2.mem_iff]
    constructor
    · rintro ⟨h1, x, rfl | rfl, hx⟩
      · exact Or.inl ⟨h1.symm, hx⟩
      · exact Or.inr ⟨h1.symm, hx⟩
    · rintro (⟨h1, hu⟩ | ⟨h1, hv⟩)
      · exact ⟨h1.symm, u, Or.inl rfl, hu⟩
      · exact ⟨h1.symm, v, Or.inr rfl, hv⟩
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    rintro ⟨e, he⟩ hA hB
    obtain ⟨hne', hu⟩ := (mem_filter.mp hA).2
    obtain ⟨_, hv⟩ := (mem_filter.mp hB).2
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hu
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hne rfl
    · exact hne' (Subtype.ext rfl)
  have hcard_star : ∀ (x y : V) (hxy : F.Adj x y) (e₁ : F.edgeSet),
      (e₁ : Sym2 V) = s(x, y) →
      (univ.filter fun e : F.edgeSet => e ≠ e₁ ∧ x ∈ (e : Sym2 V)).card = F.degree x - 1 := by
    intro x y hxy e₁ he₁
    have hcb : (univ.filter fun e : F.edgeSet => e ≠ e₁ ∧ x ∈ (e : Sym2 V)).card =
        ((F.neighborFinset x).erase y).card := by
      symm
      refine card_bij (fun w hw =>
          (⟨s(x, w), (SimpleGraph.mem_neighborFinset _ _ _).mp (mem_of_mem_erase hw)⟩ : F.edgeSet))
        (fun w hw => ?_) (fun w₁ hw₁ _ _ h => ?_) (fun e he => ?_)
      · refine mem_filter.mpr ⟨mem_univ _, fun h => ?_, Sym2.mem_mk_left x w⟩
        have hs : s(x, w) = s(x, y) := (congrArg Subtype.val h).trans he₁
        rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact (mem_erase.mp hw).1 rfl
        · exact F.loopless.irrefl x hxy
      · rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, e⟩ | ⟨_, e⟩
        · exact e
        · have hx1 : F.Adj x w₁ :=
            (SimpleGraph.mem_neighborFinset _ _ _).mp (mem_of_mem_erase hw₁)
          exact (F.ne_of_adj hx1 e.symm).elim
      · rcases e with ⟨e, hadj⟩
        obtain ⟨hne₁, hxe⟩ := (mem_filter.mp he).2
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hxe
        have hwy : w ≠ y := fun h => by subst h; exact hne₁ (Subtype.ext he₁.symm)
        exact ⟨w, mem_erase.mpr ⟨hwy, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩, rfl⟩
    rw [hcb, card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hxy),
      SimpleGraph.card_neighborFinset_eq_degree]
  have hcA : A.card = F.degree u - 1 := hcard_star u v huv e₀ rfl
  have hcB : B.card = F.degree v - 1 := hcard_star v u huv.symm e₀ Sym2.eq_swap
  have hdu : 1 ≤ F.degree u := card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv⟩
  have hdv : 1 ≤ F.degree v :=
    card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv.symm⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hN, card_union_of_disjoint hdisj, hcA, hcB]
  omega

open Classical in
private lemma lineGraph_connected {V : Type*} [Fintype V] {F : SimpleGraph V}
    (hconn : F.Connected) (he : 1 ≤ F.edgeFinset.card) :
    F.lineGraph.Connected := by
  obtain ⟨e₀, he₀⟩ := card_pos.mp (by omega : 0 < F.edgeFinset.card)
  have : Nonempty F.edgeSet := ⟨⟨e₀, SimpleGraph.mem_edgeFinset.mp he₀⟩⟩
  refine SimpleGraph.Connected.mk fun e₁ e₂ => ?_
  rcases e₁ with ⟨⟨u₁, v₁⟩, h₁⟩
  rcases e₂ with ⟨⟨u₂, v₂⟩, h₂⟩
  have hstep : ∀ {a b : V} (p : F.Walk a b) (x y : V) (ha : F.Adj a x) (hb : F.Adj b y),
      F.lineGraph.Reachable ⟨s(a, x), ha⟩ ⟨s(b, y), hb⟩ := by
    intro a b p
    induction p with
    | nil =>
      intro x y ha hb
      by_cases hxy : x = y
      · subst hxy; exact SimpleGraph.Reachable.refl _
      · refine SimpleGraph.Adj.reachable (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨?_, _,
          Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
        intro h
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, e⟩ | ⟨e, _⟩
        · exact hxy e
        · exact F.ne_of_adj hb e
    | @cons a c b hac q ih =>
      intro x y ha hb
      have h1 : F.lineGraph.Reachable ⟨s(a, x), ha⟩ ⟨s(a, c), hac⟩ := by
        by_cases hxc : x = c
        · subst hxc; exact SimpleGraph.Reachable.refl _
        · refine SimpleGraph.Adj.reachable (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨?_, a,
            Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
          intro h
          rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, e⟩ | ⟨e, _⟩
          · exact hxc e
          · exact F.ne_of_adj hac e
      have heq : (⟨s(a, c), hac⟩ : F.edgeSet) = ⟨s(c, a), hac.symm⟩ :=
        Subtype.ext Sym2.eq_swap
      exact h1.trans (heq ▸ ih a y hac.symm hb)
  exact hstep (hconn u₁ u₂).some v₁ v₂ h₁ h₂

open Classical in
/-- Star-clique decomposition of any symmetric degree-pair sum over `E(L(F))`: since `F` is simple,
every pair of distinct intersecting edges meets in a unique vertex `x : V`. -/
private lemma lineGraph_star_sum {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (w : ℕ → ℕ → ℝ)
    (hw : ∀ a b, w a b = w b a) :
    (∑ e ∈ F.lineGraph.edgeFinset,
      Sym2.lift ⟨fun e₁ e₂ => w (F.lineGraph.degree e₁) (F.lineGraph.degree e₂),
        fun _ _ => hw _ _⟩ e) =
    (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ F.neighborFinset x,
      ∑ z ∈ (F.neighborFinset x).erase y,
        w (F.degree x + F.degree y - 2) (F.degree x + F.degree z - 2) := by
  rw [ordered_edge_sum F.lineGraph w hw]
  congr 1
  let T : Finset (V × V × V) := univ.biUnion fun x =>
    (F.neighborFinset x).biUnion fun y =>
      ((F.neighborFinset x).erase y).image fun z => (x, y, z)
  let P : Finset (F.edgeSet × F.edgeSet) :=
    univ.biUnion fun e₁ => (F.lineGraph.neighborFinset e₁).image fun e₂ => (e₁, e₂)
  have hL : (∑ e₁ : F.edgeSet, ∑ e₂ ∈ F.lineGraph.neighborFinset e₁,
      w (F.lineGraph.degree e₁) (F.lineGraph.degree e₂)) =
      ∑ p ∈ P, w (F.lineGraph.degree p.1) (F.lineGraph.degree p.2) := by
    rw [sum_biUnion]
    · refine sum_congr rfl fun e₁ _ => ?_
      rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    · intro a _ b _ hab
      change Disjoint _ _; rw [disjoint_left]
      intro p hpa hpb
      simp only [mem_image] at hpa hpb
      rcases hpa with ⟨_, _, rfl⟩
      rcases hpb with ⟨_, _, h⟩
      exact hab (Prod.mk.inj h).1.symm
  have hR : (∑ x : V, ∑ y ∈ F.neighborFinset x, ∑ z ∈ (F.neighborFinset x).erase y,
      w (F.degree x + F.degree y - 2) (F.degree x + F.degree z - 2)) =
      ∑ t ∈ T, w (F.degree t.1 + F.degree t.2.1 - 2)
        (F.degree t.1 + F.degree t.2.2 - 2) := by
    rw [sum_biUnion]
    · refine sum_congr rfl fun x _ => ?_
      rw [sum_biUnion]
      · refine sum_congr rfl fun y _ => ?_
        rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)]
      · intro y₁ _ y₂ _ hy
        change Disjoint _ _; rw [disjoint_left]
        intro t h1 h2
        simp only [mem_image] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩
        rcases h2 with ⟨_, _, h⟩
        exact hy (Prod.mk.inj (Prod.mk.inj h).2).1.symm
    · intro x₁ _ x₂ _ hx
      change Disjoint _ _; rw [disjoint_left]
      intro t h1 h2
      simp only [mem_biUnion, mem_image] at h1 h2
      rcases h1 with ⟨_, _, _, _, rfl⟩
      rcases h2 with ⟨_, _, _, _, h⟩
      exact hx (Prod.mk.inj h).1.symm
  rw [hL, hR]; symm
  have hmemT : ∀ t : V × V × V, t ∈ T ↔ F.Adj t.1 t.2.1 ∧ F.Adj t.1 t.2.2 ∧ t.2.2 ≠ t.2.1 := by
    rintro ⟨x, y, z⟩
    simp only [T, mem_biUnion, mem_univ, true_and, mem_image, mem_erase,
      SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
    exact ⟨fun ⟨_, _, hb, _, ⟨hcb, hc⟩, rfl, rfl, rfl⟩ => ⟨hb, hc, hcb⟩,
      fun ⟨h1, h2, h3⟩ => ⟨x, y, h1, z, ⟨h3, h2⟩, rfl, rfl, rfl⟩⟩
  have hmemP : ∀ p : F.edgeSet × F.edgeSet, p ∈ P ↔ F.lineGraph.Adj p.1 p.2 := by
    rintro ⟨e₁, e₂⟩
    simp [P, SimpleGraph.mem_neighborFinset]
  refine sum_bij (fun t ht =>
      (⟨s(t.1, t.2.1), ((hmemT t).mp ht).1⟩, ⟨s(t.1, t.2.2), ((hmemT t).mp ht).2.1⟩))
    (fun t ht => ?_) (fun t₁ ht₁ t₂ ht₂ heq => ?_) (fun p hp => ?_) (fun t ht => ?_)
  · rcases t with ⟨x, y, z⟩
    obtain ⟨hxy, hxz, hzy⟩ := (hmemT _).mp ht
    rw [hmemP, SimpleGraph.lineGraph_adj_iff_exists]
    refine ⟨fun h => ?_, x, Sym2.mem_mk_left x y, Sym2.mem_mk_left x z⟩
    have hs := Subtype.mk.inj h
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hs
    rcases hs with ⟨_, e⟩ | ⟨e, _⟩
    · exact hzy e.symm
    · exact F.ne_of_adj hxz e
  · rcases t₁ with ⟨x₁, y₁, z₁⟩
    rcases t₂ with ⟨x₂, y₂, z₂⟩
    obtain ⟨hxy₁, hxz₁, hzy₁⟩ := (hmemT _).mp ht₁
    have h1 := Subtype.mk.inj (Prod.mk.inj heq).1
    have h2 := Subtype.mk.inj (Prod.mk.inj heq).2
    have hx : x₁ = x₂ := by
      by_contra hne
      have hy : y₁ = x₂ := by
        have hm : x₂ ∈ s(x₁, y₁) := h1 ▸ Sym2.mem_mk_left x₂ y₂
        exact ((Sym2.mem_iff.mp hm).resolve_left (Ne.symm hne)).symm
      have hz : z₁ = x₂ := by
        have hm : x₂ ∈ s(x₁, z₁) := h2 ▸ Sym2.mem_mk_left x₂ z₂
        exact ((Sym2.mem_iff.mp hm).resolve_left (Ne.symm hne)).symm
      exact hzy₁ (hz.trans hy.symm)
    subst hx
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h1 h2
    have hy : y₁ = y₂ := h1.elim And.right fun ⟨_, e⟩ => (F.ne_of_adj hxy₁ e.symm).elim
    have hz : z₁ = z₂ := h2.elim And.right fun ⟨_, e⟩ => (F.ne_of_adj hxz₁ e.symm).elim
    rw [hy, hz]
  · rcases p with ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩
    obtain ⟨hne, x, hx₁, hx₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp ((hmemP _).mp hp)
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx₁
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hx₂
    have hzy : z ≠ y := fun h => by subst h; exact hne (Subtype.ext rfl)
    exact ⟨(x, y, z), (hmemT _).mpr ⟨he₁, he₂, hzy⟩, rfl⟩
  · rcases t with ⟨x, y, z⟩
    obtain ⟨hxy, hxz, _⟩ := (hmemT (x, y, z)).mp ht
    exact (congrArg₂ w (lineGraph_degree_of_adj F hxy) (lineGraph_degree_of_adj F hxz)).symm

open Classical in
/-- Ordered star-clique identity: for any vertex `x` whose neighbors are ordered in nondecreasing
order of degree, `R'(L(F))`'s contribution at `x` counts each pair toward the larger degree. -/
private lemma sorted_clique_modifiedRandic {α : Type*} [Fintype α] [DecidableEq α]
    (u : ℕ) (a : α → ℕ)
    (hpos : ∀ i, 1 ≤ u + a i) :
    ∃ f : Fin (Fintype.card α) ≃ α, Monotone (a ∘ f) ∧
      (1 / 2 : ℝ) * (∑ i : α, ∑ j ∈ univ.erase i,
        (1 : ℝ) / ((max (u + a i) (u + a j) : ℕ) : ℝ)) =
      ∑ q : Fin (Fintype.card α), (q.1 : ℝ) / ((u + a (f q) : ℕ) : ℝ) := by
  let e0 : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let l0 : List α := (List.finRange (Fintype.card α)).map e0
  let leB : α → α → Bool := fun i j => Nat.ble (a i) (a j)
  let l : List α := l0.mergeSort leB
  have hperm : l.Perm l0 := List.mergeSort_perm l0 leB
  have hlen : l.length = Fintype.card α := by
    rw [hperm.length_eq]; simp [l0]
  have hnd : l.Nodup := hperm.nodup_iff.mpr ((List.nodup_finRange _).map e0.injective)
  have hpw : l.Pairwise (fun i j => a i ≤ a j) := by
    have hs : l.Pairwise (fun i j => leB i j = true) :=
      List.pairwise_mergeSort (le := leB)
        (fun _ _ _ h1 h2 => Nat.ble_eq.mpr ((Nat.ble_eq.mp h1).trans (Nat.ble_eq.mp h2)))
        (fun i j => Bool.or_eq_true_iff.mpr
          ((le_total (a i) (a j)).imp Nat.ble_eq.mpr Nat.ble_eq.mpr)) l0
    exact hs.imp Nat.ble_eq.mp
  let g : Fin (Fintype.card α) → α := fun q => l[q.1]'(by rw [hlen]; exact q.2)
  have hinj : Function.Injective g := fun q₁ q₂ h =>
    Fin.ext ((hnd.getElem_inj_iff).mp h)
  let f : Fin (Fintype.card α) ≃ α := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, Fintype.card_fin _⟩)
  have hmono : Monotone (a ∘ f) := by
    intro q₁ q₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpw q₁.1 q₂.1 (by rw [hlen]; exact q₁.2)
        (by rw [hlen]; exact q₂.2) hlt
  refine ⟨f, hmono, ?_⟩
  have hrew : (∑ i : α, ∑ j ∈ univ.erase i, (1 : ℝ) / ((max (u + a i) (u + a j) : ℕ) : ℝ)) =
      ∑ p : Fin (Fintype.card α), ∑ q ∈ univ.erase p,
        (1 : ℝ) / ((max (u + a (f p)) (u + a (f q)) : ℕ) : ℝ) := by
    refine Fintype.sum_equiv f.symm _ _ fun i => ?_
    have hi : f (f.symm i) = i := f.apply_symm_apply i
    simp_rw [hi]
    refine sum_bij (fun j _ => f.symm j) (fun j hj => ?_)
      (fun _ _ _ _ h => f.symm.injective h)
      (fun q hq => ⟨f q, mem_erase.mpr ⟨fun h => (mem_erase.mp hq).1
        (by rw [← h, f.symm_apply_apply]), mem_univ _⟩, f.symm_apply_apply q⟩)
      (fun j _ => by rw [f.apply_symm_apply])
    exact mem_erase.mpr ⟨fun h => (mem_erase.mp hj).1 (f.symm.injective h), mem_univ _⟩
  rw [hrew]
  suffices h2 : (∑ p : Fin (Fintype.card α), ∑ q ∈ univ.erase p,
      (1 : ℝ) / ((max (u + a (f p)) (u + a (f q)) : ℕ) : ℝ)) =
      2 * ∑ q : Fin (Fintype.card α), (q.1 : ℝ) / ((u + a (f q) : ℕ) : ℝ) by
    have _ := hpos; linarith
  have hsplit : ∀ p : Fin (Fintype.card α),
      (∑ q ∈ univ.erase p, (1 : ℝ) / ((max (u + a (f p)) (u + a (f q)) : ℕ) : ℝ)) =
      (∑ q ∈ univ.filter (· < p), (1 : ℝ) / ((u + a (f p) : ℕ) : ℝ)) +
      (∑ q ∈ univ.filter (p < ·), (1 : ℝ) / ((u + a (f q) : ℕ) : ℝ)) := by
    intro p
    have hun : univ.erase p = univ.filter (· < p) ∪ univ.filter (p < ·) := by
      ext q; simp only [mem_erase, mem_union, mem_filter, mem_univ, true_and, and_true]
      exact ⟨fun h => lt_or_gt_of_ne h, fun h => h.elim ne_of_lt ne_of_gt⟩
    have hdj : Disjoint (univ.filter (· < p)) (univ.filter (p < ·)) := by
      rw [disjoint_left]; intro q h1 h2
      exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
    rw [hun, sum_union hdj]
    congr 1
    · refine sum_congr rfl fun q hq => ?_
      have hle : a (f q) ≤ a (f p) := hmono (mem_filter.mp hq).2.le
      rw [max_eq_left (Nat.add_le_add_left hle u)]
    · refine sum_congr rfl fun q hq => ?_
      have hle : a (f p) ≤ a (f q) := hmono (mem_filter.mp hq).2.le
      rw [max_eq_right (Nat.add_le_add_left hle u)]
  simp_rw [hsplit, sum_add_distrib]
  have hswap : (∑ p : Fin (Fintype.card α), ∑ q ∈ univ.filter (p < ·),
      (1 : ℝ) / ((u + a (f q) : ℕ) : ℝ)) =
      ∑ q : Fin (Fintype.card α), ∑ p ∈ univ.filter (· < q),
        (1 : ℝ) / ((u + a (f q) : ℕ) : ℝ) := by
    simp_rw [sum_filter]
    exact sum_comm
  rw [hswap, ← two_mul]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  have hcard : (univ.filter (· < q)).card = q.1 := by
    rw [show univ.filter (· < q) = Iio q by ext x; simp, Fin.card_Iio]
  rw [sum_const, hcard, nsmul_eq_mul, mul_one_div]

end Indices

/-! ### Section 2. Explicit simple bipartite counterexamples to Problem 3.6(b) -/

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

private lemma bipWitness_adj {s k m : ℕ} (u v : BipWitnessVert s k m) :
    (BipWitness s k m).Adj u v ↔ match u, v with
      | .inl _, .inr (.inl _) => True
      | .inr (.inl _), .inl _ => True
      | .inr (.inl i), .inr (.inr (.inl p)) => i = p.1
      | .inr (.inr (.inl p)), .inr (.inl i) => i = p.1
      | .inr (.inr (.inl p)), .inr (.inr (.inr q)) => p = q
      | .inr (.inr (.inr q)), .inr (.inr (.inl p)) => p = q
      | _, _ => False := by
  rcases u with a | (i | (p | q)) <;> rcases v with b | (j | (p' | q')) <;>
    simp [BipWitness, SimpleGraph.fromRel_adj, eq_comm]

open Classical in
private lemma bipWitness_degrees {s k m : ℕ} :
    (∀ a : Fin k, (BipWitness s k m).degree (.inl a) = s) ∧
    (∀ i : Fin s, (BipWitness s k m).degree (.inr (.inl i)) = k + m) ∧
    (∀ p : Fin s × Fin m,
      (BipWitness s k m).degree (.inr (.inr (.inl p))) = 2) ∧
    (∀ q : Fin s × Fin m,
      (BipWitness s k m).degree (.inr (.inr (.inr q))) = 1) := by
  refine ⟨fun a => ?_, fun i => ?_, fun p => ?_, fun q => ?_⟩
  · have h : (BipWitness s k m).neighborFinset (.inl a) =
        univ.image (fun i : Fin s => Sum.inr (Sum.inl i)) := by
      ext v; rcases v with b | (j | (p | q)) <;>
        simp [SimpleGraph.mem_neighborFinset, bipWitness_adj]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h,
      card_image_of_injective _ (fun _ _ e => Sum.inl.inj (Sum.inr.inj e)), card_fin]
  · have h : (BipWitness s k m).neighborFinset (.inr (.inl i)) =
        univ.image (fun a : Fin k => (Sum.inl a : BipWitnessVert s k m)) ∪
        univ.image (fun j : Fin m => Sum.inr (Sum.inr (Sum.inl (i, j)))) := by
      ext v; rcases v with b | (j | (⟨i', j'⟩ | q)) <;>
        simp [SimpleGraph.mem_neighborFinset, bipWitness_adj, eq_comm]
    have hdj : Disjoint (univ.image (fun a : Fin k => (Sum.inl a : BipWitnessVert s k m)))
        (univ.image (fun j : Fin m => Sum.inr (Sum.inr (Sum.inl (i, j))))) := by
      rw [disjoint_left]; simp
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h, card_union_of_disjoint hdj,
      card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ (fun _ _ e =>
        (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj e)))).2),
      card_fin, card_fin]
  · have h : (BipWitness s k m).neighborFinset (.inr (.inr (.inl p))) =
        {Sum.inr (Sum.inl p.1), Sum.inr (Sum.inr (Sum.inr p))} := by
      ext v; rcases v with b | (j | (p' | q')) <;>
        simp [SimpleGraph.mem_neighborFinset, bipWitness_adj, eq_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h, card_pair (by simp)]
  · have h : (BipWitness s k m).neighborFinset (.inr (.inr (.inr q))) =
        {Sum.inr (Sum.inr (Sum.inl q))} := by
      ext v; rcases v with b | (j | (p' | q')) <;>
        simp [SimpleGraph.mem_neighborFinset, bipWitness_adj, eq_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h, card_singleton]

open Classical in
/-- For `s, k, m ≥ 1`, `BipWitness s k m` is connected and bipartite, with `k + s + 2 s m`
vertices and `s (k + 2 m)` edges. -/
theorem bipWitness_basic {s k m : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (BipWitness s k m).Connected ∧
    (BipWitness s k m).IsBipartite ∧
    Fintype.card (BipWitnessVert s k m) = k + s + 2 * (s * m) ∧
    (BipWitness s k m).edgeFinset.card = s * (k + 2 * m) := by
  obtain ⟨hdA, hdB, hdC, hdD⟩ := @bipWitness_degrees s k m
  have a0 : Fin k := ⟨0, by omega⟩
  have i0 : Fin s := ⟨0, by omega⟩
  have hr : ∀ v : BipWitnessVert s k m, (BipWitness s k m).Reachable (.inl a0) v := by
    intro v
    rcases v with a | (i | (p | q))
    · have h1 : (BipWitness s k m).Adj (.inl a0) (.inr (.inl i0)) := ⟨by simp, Or.inl trivial⟩
      have h2 : (BipWitness s k m).Adj (.inr (.inl i0)) (.inl a) := ⟨by simp, Or.inr trivial⟩
      exact h1.reachable.trans h2.reachable
    · exact SimpleGraph.Adj.reachable ⟨by simp, Or.inl trivial⟩
    · have h1 : (BipWitness s k m).Adj (.inl a0) (.inr (.inl p.1)) := ⟨by simp, Or.inl trivial⟩
      have h2 : (BipWitness s k m).Adj (.inr (.inl p.1)) (.inr (.inr (.inl p))) :=
        ⟨by simp, Or.inl rfl⟩
      exact h1.reachable.trans h2.reachable
    · have h1 : (BipWitness s k m).Adj (.inl a0) (.inr (.inl q.1)) := ⟨by simp, Or.inl trivial⟩
      have h2 : (BipWitness s k m).Adj (.inr (.inl q.1)) (.inr (.inr (.inl q))) :=
        ⟨by simp, Or.inl rfl⟩
      have h3 : (BipWitness s k m).Adj (.inr (.inr (.inl q))) (.inr (.inr (.inr q))) :=
        ⟨by simp, Or.inl rfl⟩
      exact (h1.reachable.trans h2.reachable).trans h3.reachable
  have : Nonempty (BipWitnessVert s k m) := ⟨.inl a0⟩
  have hconn : (BipWitness s k m).Connected := ⟨fun u v => (hr u).symm.trans (hr v)⟩
  have hbip : (BipWitness s k m).IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun v : BipWitnessVert s k m => match v with
      | .inl _ => (0 : Fin 2)
      | .inr (.inl _) => 1
      | .inr (.inr (.inl _)) => 0
      | .inr (.inr (.inr _)) => 1) ?_⟩
    intro u v huv
    rcases u with a | (i | (p | q)) <;> rcases v with b | (j | (p' | q')) <;>
      simp [bipWitness_adj] at huv ⊢
  have hcard : Fintype.card (BipWitnessVert s k m) = k + s + 2 * (s * m) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hedge : 2 * (BipWitness s k m).edgeFinset.card = 2 * (s * (k + 2 * m)) := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    simp only [Fintype.sum_sum_type, hdA, hdB, hdC, hdD, sum_const, card_univ,
      Fintype.card_fin, Fintype.card_prod, smul_eq_mul]
    ring
  exact ⟨hconn, hbip, hcard, by omega⟩

open Classical in
private lemma bipWitness_star_formula {s k m : ℕ} (w : ℕ → ℕ → ℝ) (hw : ∀ a b, w a b = w b a) :
    (∑ e ∈ (BipWitness s k m).lineGraph.edgeFinset,
      Sym2.lift ⟨fun e₁ e₂ => w ((BipWitness s k m).lineGraph.degree e₁)
        ((BipWitness s k m).lineGraph.degree e₂), fun _ _ => hw _ _⟩ e) =
    (s : ℝ) * (((k : ℝ) * ((s - 1 : ℕ) : ℝ) / 2 + (k : ℝ) * ((k - 1 : ℕ) : ℝ) / 2) *
        w (s + k + m - 2) (s + k + m - 2) +
      ((m : ℝ) * ((m - 1 : ℕ) : ℝ) / 2) * w (k + m) (k + m) +
      (k : ℝ) * (m : ℝ) * w (s + k + m - 2) (k + m) +
      (m : ℝ) * w (k + m) 1) := by
  let F := BipWitness s k m
  obtain ⟨hdA, hdB, hdC, hdD⟩ := @bipWitness_degrees s k m
  rw [lineGraph_star_sum F w hw]
  simp only [Fintype.sum_sum_type]
  have hA : ∀ a : Fin k, (∑ y ∈ F.neighborFinset (.inl a),
      ∑ z ∈ (F.neighborFinset (.inl a)).erase y,
        w (F.degree (.inl a) + F.degree y - 2) (F.degree (.inl a) + F.degree z - 2)) =
      (s : ℝ) * ((s - 1 : ℕ) : ℝ) * w (s + k + m - 2) (s + k + m - 2) := by
    intro a
    have hdeg : ∀ y ∈ F.neighborFinset (.inl a), F.degree y = k + m := by
      intro y hy
      rcases y with b | (j | (p | q))
      · simp [SimpleGraph.mem_neighborFinset, F, bipWitness_adj] at hy
      · exact hdB j
      · simp [SimpleGraph.mem_neighborFinset, F, bipWitness_adj] at hy
      · simp [SimpleGraph.mem_neighborFinset, F, bipWitness_adj] at hy
    have hc : (F.neighborFinset (.inl a)).card = s := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdA]
    calc _ = ∑ y ∈ F.neighborFinset (.inl a), ∑ _z ∈ (F.neighborFinset (.inl a)).erase y,
            w (s + k + m - 2) (s + k + m - 2) :=
          sum_congr rfl fun y hy => sum_congr rfl fun z hz => by
            rw [hdA, hdeg y hy, hdeg z (mem_of_mem_erase hz), ← Nat.add_assoc]
      _ = (s : ℝ) * ((s - 1 : ℕ) : ℝ) * w (s + k + m - 2) (s + k + m - 2) := by
          rw [sum_congr rfl (fun y hy => by rw [sum_const, card_erase_of_mem hy, hc, nsmul_eq_mul]),
            sum_const, hc, nsmul_eq_mul]
          ring
  have hB : ∀ i : Fin s, (∑ y ∈ F.neighborFinset (.inr (.inl i)),
      ∑ z ∈ (F.neighborFinset (.inr (.inl i))).erase y,
        w (F.degree (.inr (.inl i)) + F.degree y - 2)
          (F.degree (.inr (.inl i)) + F.degree z - 2)) =
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) * w (s + k + m - 2) (s + k + m - 2) +
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) * w (k + m) (k + m) +
      2 * (k : ℝ) * (m : ℝ) * w (s + k + m - 2) (k + m) := by
    intro i
    let Kset : Finset (BipWitnessVert s k m) := univ.image Sum.inl
    let Mset : Finset (BipWitnessVert s k m) :=
      univ.image fun j : Fin m => Sum.inr (Sum.inr (Sum.inl (i, j)))
    have hN : F.neighborFinset (.inr (.inl i)) = Kset ∪ Mset := by
      ext v; rcases v with b | (j | (⟨i', j'⟩ | q)) <;>
        simp [SimpleGraph.mem_neighborFinset, F, bipWitness_adj, Kset, Mset,
          eq_comm]
    have hdj : Disjoint Kset Mset := by rw [disjoint_left]; simp [Kset, Mset]
    have hcK : Kset.card = k := by
      rw [card_image_of_injective _ Sum.inl_injective, card_fin]
    have hcM : Mset.card = m := by
      rw [card_image_of_injective _ (fun _ _ e =>
        (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj e)))).2), card_fin]
    have hdK : ∀ y ∈ Kset, F.degree (.inr (.inl i)) + F.degree y - 2 = s + k + m - 2 := by
      intro y hy; simp only [Kset, mem_image, mem_univ, true_and] at hy
      rcases hy with ⟨a, rfl⟩; rw [hdB, hdA]; omega
    have hdM : ∀ y ∈ Mset, F.degree (.inr (.inl i)) + F.degree y - 2 = k + m := by
      intro y hy; simp only [Mset, mem_image, mem_univ, true_and] at hy
      rcases hy with ⟨j, rfl⟩; rw [hdB, hdC]; omega
    rw [hN, sum_union hdj]
    have h1 : (∑ y ∈ Kset, ∑ z ∈ (Kset ∪ Mset).erase y,
        w (F.degree (.inr (.inl i)) + F.degree y - 2)
          (F.degree (.inr (.inl i)) + F.degree z - 2)) =
        (k : ℝ) * ((k - 1 : ℕ) : ℝ) * w (s + k + m - 2) (s + k + m - 2) +
        (k : ℝ) * (m : ℝ) * w (s + k + m - 2) (k + m) := by
      have he : ∀ y ∈ Kset, (Kset ∪ Mset).erase y = Kset.erase y ∪ Mset := fun y hy => by
        rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp hdj hy)]
      calc _ = ∑ y ∈ Kset, (((k - 1 : ℕ) : ℝ) * w (s + k + m - 2) (s + k + m - 2) +
              (m : ℝ) * w (s + k + m - 2) (k + m)) := by
            refine sum_congr rfl fun y hy => ?_
            rw [he y hy, sum_union (hdj.mono_left (erase_subset y Kset)), hdK y hy]
            have hs1 : (∑ z ∈ Kset.erase y, w (s + k + m - 2)
                (F.degree (.inr (.inl i)) + F.degree z - 2)) =
                ((k - 1 : ℕ) : ℝ) * w (s + k + m - 2) (s + k + m - 2) := by
              rw [sum_congr rfl (fun z hz => by rw [hdK z (mem_of_mem_erase hz)]),
                sum_const, card_erase_of_mem hy, hcK, nsmul_eq_mul]
            have hs2 : (∑ z ∈ Mset, w (s + k + m - 2)
                (F.degree (.inr (.inl i)) + F.degree z - 2)) =
                (m : ℝ) * w (s + k + m - 2) (k + m) := by
              rw [sum_congr rfl (fun z hz => by rw [hdM z hz]), sum_const, hcM, nsmul_eq_mul]
            rw [hs1, hs2]
        _ = _ := by rw [sum_const, hcK, nsmul_eq_mul]; ring
    have h2 : (∑ y ∈ Mset, ∑ z ∈ (Kset ∪ Mset).erase y,
        w (F.degree (.inr (.inl i)) + F.degree y - 2)
          (F.degree (.inr (.inl i)) + F.degree z - 2)) =
        (k : ℝ) * (m : ℝ) * w (s + k + m - 2) (k + m) +
        (m : ℝ) * ((m - 1 : ℕ) : ℝ) * w (k + m) (k + m) := by
      have he : ∀ y ∈ Mset, (Kset ∪ Mset).erase y = Kset ∪ Mset.erase y := fun y hy => by
        rw [erase_union_distrib, erase_eq_of_notMem (disjoint_right.mp hdj hy)]
      calc _ = ∑ y ∈ Mset, ((k : ℝ) * w (s + k + m - 2) (k + m) +
              ((m - 1 : ℕ) : ℝ) * w (k + m) (k + m)) := by
            refine sum_congr rfl fun y hy => ?_
            rw [he y hy, sum_union (hdj.mono_right (erase_subset y Mset)), hdM y hy]
            have hs1 : (∑ z ∈ Kset, w (k + m)
                (F.degree (.inr (.inl i)) + F.degree z - 2)) =
                (k : ℝ) * w (s + k + m - 2) (k + m) := by
              rw [sum_congr rfl (fun z hz => by rw [hdK z hz, hw]), sum_const, hcK, nsmul_eq_mul]
            have hs2 : (∑ z ∈ Mset.erase y, w (k + m)
                (F.degree (.inr (.inl i)) + F.degree z - 2)) =
                ((m - 1 : ℕ) : ℝ) * w (k + m) (k + m) := by
              rw [sum_congr rfl (fun z hz => by rw [hdM z (mem_of_mem_erase hz)]),
                sum_const, card_erase_of_mem hy, hcM, nsmul_eq_mul]
            rw [hs1, hs2]
        _ = _ := by rw [sum_const, hcM, nsmul_eq_mul]; ring
    rw [h1, h2]; ring
  have hC : ∀ p : Fin s × Fin m, (∑ y ∈ F.neighborFinset (.inr (.inr (.inl p))),
      ∑ z ∈ (F.neighborFinset (.inr (.inr (.inl p)))).erase y,
        w (F.degree (.inr (.inr (.inl p))) + F.degree y - 2)
          (F.degree (.inr (.inr (.inl p))) + F.degree z - 2)) =
      2 * w (k + m) 1 := by
    intro p
    let u₁ : BipWitnessVert s k m := .inr (.inl p.1)
    let u₂ : BipWitnessVert s k m := .inr (.inr (.inr p))
    have hne : u₁ ≠ u₂ := by simp [u₁, u₂]
    have hN : F.neighborFinset (.inr (.inr (.inl p))) = {u₁, u₂} := by
      ext v; rcases v with b | (j | (p' | q')) <;>
        simp [SimpleGraph.mem_neighborFinset, F, bipWitness_adj, u₁, u₂,
          eq_comm]
    have he1 : ({u₁, u₂} : Finset _).erase u₁ = {u₂} := by simp [hne]
    have he2 : ({u₁, u₂} : Finset _).erase u₂ = {u₁} := by
      rw [pair_comm]; simp [hne.symm]
    rw [hN, sum_pair hne, he1, he2, sum_singleton, sum_singleton, hdC, hdB, hdD]
    have hk1 : 2 + (k + m) - 2 = k + m := by omega
    rw [hk1, show 2 + 1 - 2 = 1 from rfl, hw 1 (k + m)]; ring
  have hD : ∀ q : Fin s × Fin m, (∑ y ∈ F.neighborFinset (.inr (.inr (.inr q))),
      ∑ z ∈ (F.neighborFinset (.inr (.inr (.inr q)))).erase y,
        w (F.degree (.inr (.inr (.inr q))) + F.degree y - 2)
          (F.degree (.inr (.inr (.inr q))) + F.degree z - 2)) = 0 := by
    intro q
    have hN : F.neighborFinset (.inr (.inr (.inr q))) = {.inr (.inr (.inl q))} := by
      ext v; rcases v with b | (j | (p' | q')) <;>
        simp [SimpleGraph.mem_neighborFinset, F, bipWitness_adj, eq_comm]
    simp [hN]
  rw [sum_congr rfl fun a _ => hA a, sum_congr rfl fun i _ => hB i,
    sum_congr rfl fun p _ => hC p, sum_congr rfl fun q _ => hD q]
  simp only [sum_const, card_univ, Fintype.card_fin, Fintype.card_prod,
    nsmul_eq_mul, mul_zero, add_zero]
  push_cast; ring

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
  have ha_nat : ((s + k + m - 2 : ℕ) : ℝ) = (s : ℝ) + k + m - 2 := by
    have : 2 ≤ s + k + m := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  have hb_nat : ((k + m : ℕ) : ℝ) = (k : ℝ) + m := by push_cast; ring
  have hs1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs, Nat.cast_one]
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have ha_pos : (0 : ℝ) < (s : ℝ) + k + m - 2 := by
    rw [← ha_nat]; exact_mod_cast (show 0 < s + k + m - 2 by omega)
  have hb_pos : (0 : ℝ) < (k : ℝ) + m := by
    rw [← hb_nat]; exact_mod_cast (show 0 < k + m by omega)
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have h := @bipWitness_star_formula s k m
      (fun x y => 1 / Real.sqrt ((x * y : ℕ) : ℝ)) (fun x y => by rw [Nat.mul_comm])
    rw [randicIndex_eq_lift, h, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _),
      Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _),
      Nat.cast_mul, Nat.cast_mul, Nat.cast_one, mul_one,
      ha_nat, hb_nat, hs1, hk1, hm1]
    field_simp; ring
  · have h := @bipWitness_star_formula s k m
      (fun x y => 2 / ((x + y : ℕ) : ℝ)) (fun x y => by rw [Nat.add_comm])
    rw [harmonicIndex_eq_lift, h]
    simp only [Nat.cast_add, Nat.cast_one, ha_nat, hb_nat, hs1, hk1, hm1]
    field_simp; ring
  · have h := @bipWitness_star_formula s k m
      (fun x y => 1 / ((max x y : ℕ) : ℝ)) (fun x y => by rw [Nat.max_comm])
    have hmax1 : ((max (k + m) 1 : ℕ) : ℝ) = (k : ℝ) + m := by
      rw [max_eq_left (by omega), hb_nat]
    have hmax2 : ((max (s + k + m - 2) (k + m) : ℕ) : ℝ) =
        max ((s : ℝ) + k + m - 2) ((k : ℝ) + m) := by
      rw [Nat.cast_max, ha_nat, hb_nat]
    rw [modifiedRandicIndex_eq_lift, h, max_self, max_self, hmax1, hmax2,
      ha_nat, hb_nat, hs1, hk1, hm1]
    field_simp; ring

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
  dsimp only
  obtain ⟨hconn, hbip, _, hcard⟩ :=
    @bipWitness_basic 500000 500 1500 (by norm_num) (by norm_num)
  have hE : (BipWitness 500000 500 1500).edgeFinset.card = 1750000000 := by rw [hcard]
  have hR := (@bipWitness_lineGraph_indices 500000 500 1500
    (by norm_num) (by norm_num) (by norm_num)).1
  have hs1 : (31685 : ℝ) < Real.sqrt ((500000 + 500 + 1500 - 2 : ℝ) * (500 + 1500)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 31685)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : (44 : ℝ) < Real.sqrt (500 + 1500 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 44)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hd1 : (500 : ℝ) * 1500 / Real.sqrt ((500000 + 500 + 1500 - 2 : ℝ) * (500 + 1500)) <
      500 * 1500 / 31685 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hs1
  have hd2 : (1500 : ℝ) / Real.sqrt (500 + 1500 : ℝ) < 1500 / 44 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hs2
  have hlt : randicIndex (BipWitness 500000 500 1500).lineGraph <
      ((1750000000 : ℕ) : ℝ) / 4 := by
    rw [hR]; norm_num at hd1 hd2 ⊢; linarith
  obtain ⟨hch1, hch2, _⟩ := index_chain (BipWitness 500000 500 1500).lineGraph
  have hzw : ((1750000000 : ℕ) : ℝ) / 4 < zhangWuBound 1750000000 := by
    unfold zhangWuBound
    rw [if_neg (by norm_num : (1750000000 : ℕ) ≠ 2)]
    have hsq2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h3 : (3 : ℝ) / 4 < 3 / (2 * Real.sqrt 2) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    norm_num; linarith
  rw [hE]
  exact ⟨hconn, hbip, rfl, hlt, hch2.trans_lt hlt, (hch1.trans hch2).trans_lt hlt,
    hlt.trans hzw⟩

open Classical in
/-- Negative answer to the second question of Ilic's Problem 3.6: there exists a finite connected
simple graph `F` with at least two edges such that `R(L(F)) ≤ |E(F)| / 4`. -/
theorem not_lineGraph_randic_gt_quarter :
    ¬ (∀ (V : Type) [Fintype V] (F : SimpleGraph V),
        F.Connected → 2 ≤ F.edgeFinset.card →
          (F.edgeFinset.card : ℝ) / 4 < randicIndex F.lineGraph) := by
  intro h
  obtain ⟨hconn, _, hE, hlt, _⟩ := bipWitness_disproves_quarter
  exact (hlt.trans (h _ (BipWitness 500000 500 1500) hconn (by omega))).false

private lemma bipWitness_glb_tail {rk rm rs a b c L : ℝ}
    (hk4 : 4 < rk) (hc2 : 2 < c) (hm_ub : rm < 4 * rk)
    (ha_gt : rk ^ 3 < a) (hb_gt : (1 + c) * rk ≤ b) (hden_gt : (1 + 2 * c) * rk ≤ rk + 2 * rm)
    (hclim : (1 + c + c ^ 2) / (2 * (1 + c) * (1 + 2 * c)) = L)
    (ht1 : rk * (rs + rk - 2) / (2 * a) < rk / 2)
    (ht2 : rm * (rm - 1) / (2 * b) < (c ^ 2 / (2 * (1 + c))) * rk + 1) :
    (rk * (rs + rk - 2) / (2 * a) + rm * (rm - 1) / (2 * b) +
      rk * rm / Real.sqrt (a * b) + rm / Real.sqrt b) / (rk + 2 * rm) <
    L + 4 / Real.sqrt rk := by
  have hk_pos : 0 < rk := by linarith
  have hsk : 0 < Real.sqrt rk := Real.sqrt_pos.mpr hk_pos
  have hkb : rk < b := lt_of_lt_of_le
    (by simpa only [one_mul] using mul_lt_mul_of_pos_right (by linarith : 1 < 1 + c) hk_pos) hb_gt
  have hb_pos : 0 < b := by linarith
  have ht3 : rk * rm / Real.sqrt (a * b) < 2 * (rk / Real.sqrt rk) := by
    have hab : 4 * rk ^ 3 < a * b :=
      calc 4 * rk ^ 3 = rk ^ 3 * 4 := by ring
        _ < rk ^ 3 * b := mul_lt_mul_of_pos_left (by linarith) (pow_pos hk_pos 3)
        _ < a * b := mul_lt_mul_of_pos_right ha_gt hb_pos
    have h2ksk : 0 < 2 * rk * Real.sqrt rk := by positivity
    have hsab : 2 * rk * Real.sqrt rk < Real.sqrt (a * b) := by
      calc 2 * rk * Real.sqrt rk = Real.sqrt ((2 * rk * Real.sqrt rk) ^ 2) :=
            (Real.sqrt_sq h2ksk.le).symm
        _ < Real.sqrt (a * b) := Real.sqrt_lt_sqrt (sq_nonneg _) (by
            calc (2 * rk * Real.sqrt rk) ^ 2 = 4 * rk ^ 2 * Real.sqrt rk ^ 2 := by ring
              _ = 4 * rk ^ 3 := by rw [Real.sq_sqrt hk_pos.le]; ring
              _ < a * b := hab)
    have hkm : rk * rm < 4 * rk ^ 2 := by
      simpa only [show rk * (4 * rk) = 4 * rk ^ 2 by ring] using mul_lt_mul_of_pos_left hm_ub hk_pos
    have heq : 4 * rk ^ 2 / (2 * rk * Real.sqrt rk) = 2 * (rk / Real.sqrt rk) := by
      field_simp; ring
    rw [← heq]
    have hab_pos : 0 < a * b := lt_trans (by positivity) hab
    exact (div_lt_div_of_pos_right hkm (Real.sqrt_pos.mpr hab_pos)).trans
      (div_lt_div_of_pos_left (by positivity) h2ksk hsab)
  have ht4 : rm / Real.sqrt b < 4 * (rk / Real.sqrt rk) := by
    rw [← mul_div_assoc]
    exact (div_lt_div_of_pos_right hm_ub (Real.sqrt_pos.mpr hb_pos)).trans
      (div_lt_div_of_pos_left (by positivity) hsk (Real.sqrt_lt_sqrt hk_pos.le hkb))
  have h1c : 0 < 1 + c := by linarith
  have h12c : 2 < 1 + 2 * c := by linarith
  have hdk : 0 < (1 + 2 * c) * rk := by positivity
  have hmain : (rk / 2 + (c ^ 2 / (2 * (1 + c))) * rk) / ((1 + 2 * c) * rk) = L := by
    rw [← hclim]; field_simp
  have hq : 0 < rk / Real.sqrt rk := div_pos hk_pos hsk
  have h1k : 1 < rk / Real.sqrt rk := by
    rw [lt_div_iff₀ hsk, one_mul]
    calc Real.sqrt rk < Real.sqrt (rk ^ 2) := Real.sqrt_lt_sqrt hk_pos.le (by nlinarith)
      _ = rk := Real.sqrt_sq hk_pos.le
  have herr : (1 + 2 * (rk / Real.sqrt rk) + 4 * (rk / Real.sqrt rk)) / ((1 + 2 * c) * rk) <
      4 / Real.sqrt rk := by
    have heq : 8 * (rk / Real.sqrt rk) / (2 * rk) = 4 / Real.sqrt rk := by field_simp; ring
    rw [← heq]
    exact (div_lt_div_of_pos_right (by linarith) hdk).trans
      (div_lt_div_of_pos_left (by positivity) (by positivity)
        (mul_lt_mul_of_pos_right h12c hk_pos))
  calc _ < (rk / 2 + (c ^ 2 / (2 * (1 + c))) * rk +
          (1 + 2 * (rk / Real.sqrt rk) + 4 * (rk / Real.sqrt rk))) / (rk + 2 * rm) :=
        div_lt_div_of_pos_right (by linarith) (by linarith)
    _ ≤ (rk / 2 + (c ^ 2 / (2 * (1 + c))) * rk +
          (1 + 2 * (rk / Real.sqrt rk) + 4 * (rk / Real.sqrt rk))) / ((1 + 2 * c) * rk) :=
        div_le_div_of_nonneg_left (by positivity) hdk hden_gt
    _ = (rk / 2 + (c ^ 2 / (2 * (1 + c))) * rk) / ((1 + 2 * c) * rk) +
          (1 + 2 * (rk / Real.sqrt rk) + 4 * (rk / Real.sqrt rk)) / ((1 + 2 * c) * rk) :=
        add_div _ _ _
    _ < L + 4 / Real.sqrt rk := by rw [hmain]; linarith

open Classical in
/-- Exact asymptotic infimum of the two-level simple bipartite family `BipWitness s k m`:
`inf_{s, k, m ≥ 1} R(L(F_{s, k, m})) / |E(F_{s, k, m})| = √3 - 3 / 2`, matching Ilic's two-level
multigraph barrier. -/
theorem isGLB_bipWitness_randicRatio :
    IsGLB {r : ℝ | ∃ s k m : ℕ, 1 ≤ s ∧ 1 ≤ k ∧ 1 ≤ m ∧
      r = lineGraphRatio randicIndex (BipWitness s k m)} (Real.sqrt 3 - 3 / 2) := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs3_gt : (1 : ℝ) < Real.sqrt 3 := by nlinarith
  have hs3_lt : Real.sqrt 3 < 2 := by nlinarith
  have h1sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpoly : ∀ x y : ℝ, 0 < x → 0 ≤ y →
      (x ^ 2 + x * y + y ^ 2) / (2 * (x + y) * (x + 2 * y)) - (Real.sqrt 3 - 3 / 2) =
      ((1 - Real.sqrt 3) * x + (2 - Real.sqrt 3) * y) ^ 2 /
        (2 * (x + y) * (x + 2 * y)) := by
    intro x y hx hy
    field_simp
    have hlin : (x ^ 2 + x * y + y ^ 2 - (Real.sqrt 3 - 3 / 2) * (2 * (x + y) * (x + 2 * y))) -
        ((1 - Real.sqrt 3) * x + (2 - Real.sqrt 3) * y) ^ 2 =
        -(x + y) ^ 2 * (Real.sqrt 3 ^ 2 - 3) := by ring
    rw [h1sq, sub_self, mul_zero] at hlin
    linarith
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, k, m, hs, hk, hm, rfl⟩
    obtain ⟨_, _, _, hE⟩ := @bipWitness_basic s k m hs hk
    have hR := (@bipWitness_lineGraph_indices s k m hs hk hm).1
    dsimp only [lineGraphRatio] at hR ⊢
    rw [hR, hE]
    push_cast
    set rs : ℝ := (s : ℝ)
    set rk : ℝ := (k : ℝ)
    set rm : ℝ := (m : ℝ)
    have hrs : 1 ≤ rs := Nat.one_le_cast.mpr hs
    have hrk : 1 ≤ rk := Nat.one_le_cast.mpr hk
    have hrm : 1 ≤ rm := Nat.one_le_cast.mpr hm
    set a : ℝ := rs + rk + rm - 2
    set b : ℝ := rk + rm
    have ha : 0 < a := by linarith
    have hb : 0 < b := by linarith
    have hden : 0 < rk + 2 * rm := by linarith
    have h1 : rk * (rs + rk - 2) / (2 * a) + rk * rm / Real.sqrt (a * b) ≥ rk / 2 := by
      by_cases hle : a ≤ b
      · have hsab : Real.sqrt (a * b) ≤ b := by
          calc Real.sqrt (a * b) ≤ Real.sqrt (b ^ 2) :=
                Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul_of_nonneg_right hle hb.le)
            _ = b := Real.sqrt_sq hb.le
        have hq : rk * rm / b ≤ rk * rm / Real.sqrt (a * b) :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) hsab
        have hdiff : rk * (rs + rk - 2) / (2 * a) + rk * rm / b - rk / 2 =
            rk * rm * (2 * rs + rk + rm - 4) / (2 * a * b) := by
          have ha' : a = rs + rk + rm - 2 := rfl
          have hb' : b = rk + rm := rfl
          field_simp; rw [ha', hb']; ring
        have hnn : 0 ≤ rk * rm * (2 * rs + rk + rm - 4) / (2 * a * b) :=
          div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
        linarith
      · push Not at hle
        have hsab : Real.sqrt (a * b) ≤ a := by
          calc Real.sqrt (a * b) ≤ Real.sqrt (a ^ 2) :=
                Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul_of_nonneg_left hle.le ha.le)
            _ = a := Real.sqrt_sq ha.le
        have hq : rk * rm / a ≤ rk * rm / Real.sqrt (a * b) :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) hsab
        have hsum : rk * (rs + rk - 2) / (2 * a) + rk * rm / a - rk / 2 =
            rk * rm / (2 * a) := by
          have : a = rs + rk + rm - 2 := rfl
          field_simp; linarith
        have hnn : 0 ≤ rk * rm / (2 * a) := by positivity
        linarith
    have h2 : rm * (rm - 1) / (2 * b) + rm / Real.sqrt b ≥ rm ^ 2 / (2 * b) := by
      have hsb : Real.sqrt b ≤ b := by
        have hb1 : (1 : ℝ) ≤ b := by dsimp only [b]; linarith
        calc Real.sqrt b ≤ Real.sqrt (b ^ 2) :=
              Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_left hb.le hb1)
          _ = b := Real.sqrt_sq hb.le
      have hq : rm / b ≤ rm / Real.sqrt b :=
        div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hb) hsb
      have hsum : rm * (rm - 1) / (2 * b) + rm / b - rm ^ 2 / (2 * b) = rm / (2 * b) := by
        field_simp; ring
      have hnn : 0 ≤ rm / (2 * b) := by positivity
      linarith
    have hnum : rs * (rk * (rs + rk - 2) / (2 * a) + rm * (rm - 1) / (2 * b) +
        rk * rm / Real.sqrt (a * b) + rm / Real.sqrt b) / (rs * (rk + 2 * rm)) ≥
        (rk / 2 + rm ^ 2 / (2 * b)) / (rk + 2 * rm) := by
      rw [mul_div_mul_left _ _ (by positivity : rs ≠ 0)]
      exact div_le_div_of_nonneg_right (by linarith) hden.le
    have hid : (rk / 2 + rm ^ 2 / (2 * b)) / (rk + 2 * rm) =
        (rk ^ 2 + rk * rm + rm ^ 2) / (2 * (rk + rm) * (rk + 2 * rm)) := by
      simp only [b]; field_simp
    have hdiff := hpoly rk rm (by linarith) (by linarith)
    have hnn : 0 ≤ ((1 - Real.sqrt 3) * rk + (2 - Real.sqrt 3) * rm) ^ 2 /
        (2 * (rk + rm) * (rk + 2 * rm)) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith
  · intro y hy
    by_contra hlt
    push Not at hlt
    set ε : ℝ := y - (Real.sqrt 3 - 3 / 2)
    have hε : 0 < ε := sub_pos.mpr hlt
    set c : ℝ := 1 + Real.sqrt 3
    have hc : 2 < c := by simp only [c]; linarith
    have hclim : (1 + c + c ^ 2) / (2 * (1 + c) * (1 + 2 * c)) = Real.sqrt 3 - 3 / 2 := by
      have hd1 : (0 : ℝ) < 1 + c := by linarith
      have hd2 : (0 : ℝ) < 1 + 2 * c := by linarith
      rw [div_eq_iff (by positivity)]
      simp only [c]
      nlinarith [h1sq, hs3]
    obtain ⟨k, hk⟩ := exists_nat_gt (max 4 (16 / (ε ^ 2)))
    have hkr : (4 : ℝ) < k := (le_max_left _ _).trans_lt hk
    have hk1 : 1 ≤ k := by
      have hk1r : (1 : ℝ) ≤ k := by linarith only [hkr]
      exact_mod_cast hk1r
    have hkε : 16 / ε ^ 2 < (k : ℝ) := (le_max_right _ _).trans_lt hk
    have hinv_k : 4 / Real.sqrt k < ε := by
      have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by linarith only [hkr])
      rw [div_lt_iff₀ hsk]
      have hsq : (4 : ℝ) ^ 2 < (ε * Real.sqrt k) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith only [hkr])]
        have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
        have hkε' := (div_lt_iff₀ hε2).mp hkε
        linarith only [hkε']
      nlinarith only [hsq, mul_pos hε hsk]
    let m : ℕ := Nat.ceil (c * k)
    have hmk_lo : c * k ≤ m := Nat.le_ceil _
    have hmk_hi : (m : ℝ) < c * k + 1 := Nat.ceil_lt_add_one (by positivity)
    have hm1 : 1 ≤ m := by
      have hm1r : (1 : ℝ) < m := by nlinarith only [hc, hkr, hmk_lo]
      exact_mod_cast hm1r.le
    let s : ℕ := k ^ 3
    have hs1 : 1 ≤ s := Nat.one_le_pow 3 k hk1
    have hmem : lineGraphRatio randicIndex (BipWitness s k m) ∈
        {r : ℝ | ∃ s k m : ℕ, 1 ≤ s ∧ 1 ≤ k ∧ 1 ≤ m ∧
          r = lineGraphRatio randicIndex (BipWitness s k m)} :=
      ⟨s, k, m, hs1, hk1, hm1, rfl⟩
    have hge : y ≤ lineGraphRatio randicIndex (BipWitness s k m) := hy hmem
    obtain ⟨_, _, _, hE⟩ := @bipWitness_basic s k m hs1 hk1
    have hR := (@bipWitness_lineGraph_indices s k m hs1 hk1 hm1).1
    dsimp only [lineGraphRatio] at hR hge
    rw [hR, hE] at hge
    push_cast at hge
    rw [mul_div_mul_left _ _ (by positivity : (s : ℝ) ≠ 0)] at hge
    set a : ℝ := (s : ℝ) + k + m - 2
    set b : ℝ := (k : ℝ) + m
    have hsr : (s : ℝ) = (k : ℝ) ^ 3 := by simp [s]
    have ha_gt : (k : ℝ) ^ 3 < a := by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m; simp only [a, hsr]; linarith only [hkr, hm0]
    have hb_gt : (1 + c) * k ≤ b := by simp only [b]; linarith only [hmk_lo]
    have hden_gt : (1 + 2 * c) * k ≤ (k : ℝ) + 2 * m := by linarith only [hmk_lo]
    have ht1 : (k : ℝ) * ((s : ℝ) + k - 2) / (2 * a) < (k : ℝ) / 2 := by
      have ha0 : 0 < 2 * a := mul_pos zero_lt_two ((by positivity : (0 : ℝ) < k ^ 3).trans ha_gt)
      rw [div_lt_div_iff₀ ha0 (by norm_num : (0 : ℝ) < 2)]
      have hkm : 0 < (k : ℝ) * m := by positivity
      have hid : (k : ℝ) * (2 * a) - (k : ℝ) * ((s : ℝ) + k - 2) * 2 = 2 * ((k : ℝ) * m) := by
        dsimp only [a]; ring
      linarith only [hkm, hid]
    have hc_lt3 : c < 3 := by dsimp only [c]; linarith only [hs3_lt]
    have hm_ub : (m : ℝ) < 4 * k := lt_of_lt_of_le hmk_hi (by
      have hck3 := mul_le_mul_of_nonneg_right hc_lt3.le (Nat.cast_nonneg k)
      linarith only [hck3, hkr])
    have ht2 : (m : ℝ) * ((m : ℝ) - 1) / (2 * b) < (c ^ 2 / (2 * (1 + c))) * k + 1 := by
      have hm_lt : (m : ℝ) * ((m : ℝ) - 1) < c ^ 2 * (k : ℝ) ^ 2 + 2 * c * k := by
        have hck : 0 < c * k := by positivity
        by_cases hm1' : (1 : ℝ) ≤ m
        · have h1' : (m : ℝ) * ((m : ℝ) - 1) ≤ (c * k + 1) * (c * k) :=
            mul_le_mul hmk_hi.le (by linarith only [hmk_hi])
              (by linarith only [hm1']) (by linarith only [hck])
          have h2' : (c * k + 1) * (c * k) = c ^ 2 * (k : ℝ) ^ 2 + c * k := by ring
          linarith only [h1', h2', hck]
        · have hneg : (m : ℝ) * ((m : ℝ) - 1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (by linarith only [hm1'])
          exact hneg.trans_lt (by positivity)
      have h1 : (m : ℝ) * ((m : ℝ) - 1) / (2 * b) <
          (c ^ 2 * (k : ℝ) ^ 2 + 2 * c * k) / (2 * ((1 + c) * k)) := by
        have h1a := div_lt_div_of_pos_right hm_lt (by positivity : (0 : ℝ) < 2 * b)
        exact h1a.trans_le
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hb_gt]))
      have h2 : (c ^ 2 * (k : ℝ) ^ 2 + 2 * c * k) / (2 * ((1 + c) * k)) =
          (c ^ 2 / (2 * (1 + c))) * k + c / (1 + c) := by
        have hne : 2 * ((1 + c) * (k : ℝ)) ≠ 0 := by positivity
        have hne2 : 2 * (1 + c) ≠ 0 := by linarith only [hc]
        have hne1 : 1 + c ≠ 0 := by linarith only [hc]
        rw [div_eq_iff hne, add_mul,
          show c ^ 2 / (2 * (1 + c)) * k * (2 * ((1 + c) * k)) =
            c ^ 2 * k ^ 2 * (2 * (1 + c)) / (2 * (1 + c)) by ring,
          mul_div_cancel_right₀ _ hne2,
          show c / (1 + c) * (2 * ((1 + c) * k)) = 2 * c * k * (1 + c) / (1 + c) by ring,
          mul_div_cancel_right₀ _ hne1]
      have h3 : c / (1 + c) < 1 := (div_lt_one (by linarith only [hc])).mpr (by linarith only [hc])
      have h4 : (c ^ 2 / (2 * (1 + c))) * k + c / (1 + c) < (c ^ 2 / (2 * (1 + c))) * k + 1 :=
        add_lt_add_right h3 _
      exact h1.trans (h2 ▸ h4)
    have hrat := bipWitness_glb_tail hkr hc hm_ub ha_gt hb_gt hden_gt hclim ht1 ht2
    have hge' : y < Real.sqrt 3 - 3 / 2 + 4 / Real.sqrt k := hge.trans_lt hrat
    linarith only [hge', hinv_k, show ε = y - (Real.sqrt 3 - 3 / 2) from rfl]

end BipWitness

/-! ### Section 3. Universal sharp `2 / 9` lower bound for Krausz `(2, 1)`-clique covers -/

section TwoNinthsLower

open Classical in
/-- Asymmetric incidence charge `φ(a, b)` satisfying `φ(a, b) + φ(b, a) = 2 / 9` for all
`(a, b) ≠ (0, 0)`. -/
private noncomputable def phi9 (a b : ℕ) : ℝ :=
  if a = 0 then 0
  else if b = 0 then 2 / 9
  else (2 / 9 : ℝ) * (2 * (a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ))

open Classical in
private lemma phi9_add {a b : ℕ} (h : a ≠ 0 ∨ b ≠ 0) : phi9 a b + phi9 b a = 2 / 9 := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := h.resolve_left (not_not.mpr ha)
    simp [phi9, ha, hb]
  · by_cases hb : b = 0
    · simp [phi9, ha, hb]
    · simp only [phi9, ha, hb, ↓reduceIte]
      have hpos : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by positivity
      field_simp; ring

open Classical in
/-- Strict star-discharging inequality for the `2 / 9` bound: for every `u ≥ 1` and every
nondecreasing sequence `a : Fin (u + 1) → ℕ`, `∑_{j = 0}^u (j / (u + a_j) - φ(u, a_j)) > 0`. -/
private lemma star_surplus_two_ninths_pos {u : ℕ} (hu : 1 ≤ u) (a : Fin (u + 1) → ℕ)
    (hmono : Monotone a) :
    0 < ∑ j : Fin (u + 1), ((j.1 : ℝ) / ((u + a j : ℕ) : ℝ) - phi9 u (a j)) := by
  have hu0 : u ≠ 0 := by omega
  have hur : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have hge1 : ∀ b : Fin (u + 1) → ℕ, (∀ j, 1 ≤ b j) →
      0 < ∑ j : Fin (u + 1), ((j.1 : ℝ) / ((u + b j : ℕ) : ℝ) - phi9 u (b j)) := by
    intro b hb
    let m : ℕ := (2 * u + 2) / 3
    have hm1 : 2 * u ≤ 3 * m := by omega
    have hm2 : 3 * m ≤ 2 * u + 2 := by omega
    have hmu : m ≤ u + 1 := by omega
    have hterm : ∀ j : Fin (u + 1),
        (if j.1 < m then ((3 * (j.1 : ℝ) - 2 * (u : ℝ)) / (3 * ((u : ℝ) + 1))) else 0) + 2 / 9 ≤
        (j.1 : ℝ) / ((u + b j : ℕ) : ℝ) - phi9 u (b j) := by
      intro j
      have hbj0 : b j ≠ 0 := by have := hb j; omega
      have hbj1 : (1 : ℝ) ≤ b j := by exact_mod_cast hb j
      have hden : (0 : ℝ) < (u : ℝ) + b j := by linarith
      have hid : (j.1 : ℝ) / ((u + b j : ℕ) : ℝ) - phi9 u (b j) =
          (3 * (j.1 : ℝ) - 2 * (u : ℝ)) / (3 * ((u : ℝ) + b j)) + 2 / 9 := by
        simp only [phi9, hu0, hbj0, ↓reduceIte, Nat.cast_add]
        field_simp; ring
      rw [hid]
      by_cases hlt : j.1 < m
      · rw [if_pos hlt]
        have hneg : 3 * (j.1 : ℝ) - 2 * (u : ℝ) ≤ 0 := by
          have : 3 * j.1 ≤ 2 * u := by omega
          exact_mod_cast (show (3 * (j.1 : ℤ) - 2 * (u : ℤ)) ≤ 0 by omega)
        have hle : (3 * (j.1 : ℝ) - 2 * (u : ℝ)) / (3 * ((u : ℝ) + 1)) ≤
            (3 * (j.1 : ℝ) - 2 * (u : ℝ)) / (3 * ((u : ℝ) + b j)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
        linarith
      · rw [if_neg hlt]
        have hnn : 0 ≤ 3 * (j.1 : ℝ) - 2 * (u : ℝ) := by
          have : 2 * u ≤ 3 * j.1 := by omega
          have : (2 * (u : ℝ)) ≤ 3 * (j.1 : ℝ) := by exact_mod_cast this
          linarith
        have hdiv : 0 ≤ (3 * (j.1 : ℝ) - 2 * (u : ℝ)) / (3 * ((u : ℝ) + b j)) :=
          div_nonneg hnn (by linarith)
        linarith
    have hsum_m : (∑ j : Fin (u + 1),
        ((if j.1 < m then ((3 * (j.1 : ℝ) - 2 * (u : ℝ)) / (3 * ((u : ℝ) + 1))) else 0) +
          2 / 9)) =
        ((3 * (m : ℝ) - 2 * (u : ℝ)) ^ 2 + (8 * (u : ℝ) + 4 - 9 * (m : ℝ))) /
          (18 * ((u : ℝ) + 1)) := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hrange : (∑ j : Fin (u + 1),
          if j.1 < m then ((3 * (j.1 : ℝ) - 2 * (u : ℝ)) / (3 * ((u : ℝ) + 1))) else 0) =
          ∑ k ∈ range m, (3 * (k : ℝ) - 2 * (u : ℝ)) / (3 * ((u : ℝ) + 1)) := by
        rw [← sum_filter]
        refine sum_bij (fun j _ => j.1)
          (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, (mem_range.mp hk).trans_le hmu⟩,
            mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩)
          (fun _ _ => rfl)
      have harith : (∑ k ∈ range m, (3 * (k : ℝ) - 2 * (u : ℝ))) =
          3 * ((m : ℝ) * ((m : ℝ) - 1) / 2) - 2 * (m : ℝ) * (u : ℝ) := by
        induction m with
        | zero => simp
        | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
      rw [hrange, ← Finset.sum_div, harith]
      have hu1 : (0 : ℝ) < (u : ℝ) + 1 := by linarith
      field_simp; push_cast; ring
    have hnum_pos : 0 < (3 * (m : ℝ) - 2 * (u : ℝ)) ^ 2 + (8 * (u : ℝ) + 4 - 9 * (m : ℝ)) := by
      by_cases hu1 : u = 1
      · have hm_eq : m = 1 := by omega
        subst hu1; rw [hm_eq]; norm_num
      · have hu2 : (2 : ℝ) ≤ u := by exact_mod_cast (show 2 ≤ u by omega)
        have hm2r : 3 * (m : ℝ) ≤ 2 * (u : ℝ) + 2 := by exact_mod_cast hm2
        nlinarith [sq_nonneg (3 * (m : ℝ) - 2 * (u : ℝ))]
    exact lt_of_lt_of_le (by rw [hsum_m]; exact div_pos hnum_pos (by linarith))
      (sum_le_sum fun j _ => hterm j)
  by_cases hu1 : u = 1
  · subst hu1
    rw [Fin.sum_univ_two]
    by_cases h0 : a 0 = 0
    · by_cases h1 : a 1 = 0
      · simp [phi9, h0, h1]; norm_num
      · have ha1 : (0 : ℝ) < a 1 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h1)
        simp only [phi9, one_ne_zero, h0, h1, ↓reduceIte, Fin.val_zero, Fin.val_one,
          Nat.cast_zero, zero_div, zero_sub, Nat.cast_add, Nat.cast_one]
        have hid : -(2 / 9 : ℝ) + (1 / (1 + (a 1 : ℝ)) -
            2 / 9 * (2 * 1 - (a 1 : ℝ)) / (1 + (a 1 : ℝ))) = 1 / (3 * (1 + (a 1 : ℝ))) := by
          have : (0 : ℝ) < 1 + (a 1 : ℝ) := by positivity
          field_simp; ring
        rw [hid]; positivity
    · have h1 : 1 ≤ a 1 := (Nat.pos_of_ne_zero h0).trans_le (hmono (Fin.zero_le 1))
      have hpos := hge1 a fun j => by
        rcases j with ⟨_ | _ | _, hj⟩
        · exact Nat.pos_of_ne_zero h0
        · exact h1
        · omega
      rwa [Fin.sum_univ_two] at hpos
  · have hu2 : (2 : ℝ) ≤ u := by exact_mod_cast (show 2 ≤ u by omega)
    let b : Fin (u + 1) → ℕ := fun j => max (a j) 1
    refine lt_of_lt_of_le (hge1 b fun j => le_max_right _ _) (sum_le_sum fun j _ => ?_)
    by_cases hj : a j = 0
    · have hbj : b j = 1 := by simp [b, hj]
      simp only [phi9, hu0, hj, hbj, one_ne_zero, ↓reduceIte, add_zero, Nat.cast_add,
        Nat.cast_one]
      have hdiff : ((j.1 : ℝ) / (u : ℝ) - 2 / 9) -
          ((j.1 : ℝ) / ((u : ℝ) + 1) - 2 / 9 * (2 * (u : ℝ) - 1) / ((u : ℝ) + 1)) =
          (9 * (j.1 : ℝ) + 2 * (u : ℝ) * ((u : ℝ) - 2)) / (9 * (u : ℝ) * ((u : ℝ) + 1)) := by
        field_simp; ring
      have hnn : 0 ≤ (9 * (j.1 : ℝ) + 2 * (u : ℝ) * ((u : ℝ) - 2)) /
          (9 * (u : ℝ) * ((u : ℝ) + 1)) :=
        div_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) j.1]) (by positivity)
      linarith
    · have hbj : b j = a j := max_eq_left (Nat.pos_of_ne_zero hj)
      rw [hbj]

open Classical in
/-- Parallel-bundle monotonicity: in a Krausz `(2, 1)`-clique cover, a shared bundle of `r ≥ 1`
vertices with non-shared counts `ex ≥ 1` and `a` always has nonnegative gain over `r` singleton
incidences with parameter `a`. -/
private lemma bundle_gain_nonneg {u r ex a : ℕ} (hu : u + 1 = ex + r) (hex : 1 ≤ ex) :
    (r : ℝ) * phi9 ex a +
      (if a = 0 then 0
        else ((r : ℝ) * ((r : ℝ) - 1) / 2) *
          ((a : ℝ) / (((ex : ℝ) + (a : ℝ)) * ((u : ℝ) + (a : ℝ))))) ≤
    (r : ℝ) * phi9 u a := by
  by_cases hr : r = 0
  · simp [hr]
  have hu1 : 1 ≤ u := by omega
  have hu0 : u ≠ 0 := by omega
  have hex0 : ex ≠ 0 := by omega
  by_cases ha : a = 0
  · simp [phi9, ha, hu0, hex0]
  · have har : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
    have hexr : (0 : ℝ) < ex := by exact_mod_cast (show 0 < ex by omega)
    have hur : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
    have hur_eq : (u : ℝ) - (ex : ℝ) = (r : ℝ) - 1 := by
      have : (u : ℝ) + 1 = (ex : ℝ) + (r : ℝ) := by exact_mod_cast hu
      linarith
    simp only [phi9, hu0, hex0, ha, ↓reduceIte]
    have hdiff : (r : ℝ) * (2 / 9 * (2 * (u : ℝ) - (a : ℝ)) / ((u : ℝ) + (a : ℝ))) -
        ((r : ℝ) * (2 / 9 * (2 * (ex : ℝ) - (a : ℝ)) / ((ex : ℝ) + (a : ℝ))) +
          (r : ℝ) * ((r : ℝ) - 1) / 2 * ((a : ℝ) / (((ex : ℝ) + (a : ℝ)) * ((u : ℝ) + (a : ℝ))))) =
        (r : ℝ) * ((r : ℝ) - 1) * (a : ℝ) / (6 * ((ex : ℝ) + (a : ℝ)) * ((u : ℝ) + (a : ℝ))) := by
      field_simp; nlinarith [hur_eq]
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero hr
    have hnn : 0 ≤ (r : ℝ) * ((r : ℝ) - 1) * (a : ℝ) /
        (6 * ((ex : ℝ) + (a : ℝ)) * ((u : ℝ) + (a : ℝ))) :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) har.le) (by positivity)
    linarith

open Classical in
/-- Universal sharp `2 / 9` lower bound: every finite nonempty simple graph `G` without isolated
vertices that admits a Krausz `(2, 1)`-clique cover (in particular every connected loopless
multigraph line graph of order at least `2` and every connected simple line graph with at least two
edges) satisfies the strict inequality `(2 / 9) |V(G)| < R'(G)`. -/
theorem krauszCover_modifiedRandic_gt_two_ninths {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hK : IsKrauszCover G) (hdeg : ∀ v : V, 1 ≤ G.degree v) :
    (2 / 9 : ℝ) * (Fintype.card V : ℝ) < modifiedRandicIndex G := by
  rcases hK with ⟨k, C, hcl, hcov, hle⟩
  -- Pad vertices lying in only one clique with a private singleton clique so every vertex lies in
  -- exactly two cliques indexed by `ι := Fin k ⊕ V`.
  let ι := Fin k ⊕ V
  let K : ι → Finset V := fun α => match α with
    | .inl i => C i
    | .inr v => if (univ.filter (fun i => v ∈ C i)).card = 1 then {v} else ∅
  have hKcl : ∀ α : ι, G.IsClique (K α : Set V) := by
    rintro (i | v)
    · exact hcl i
    · dsimp only [K]
      split_ifs
      · simp
      · simp
  have hKcov : ∀ ⦃u v : V⦄, G.Adj u v → ∃ α : ι, u ∈ K α ∧ v ∈ K α := fun u v h => by
    obtain ⟨i, hu, hv⟩ := hcov h
    exact ⟨.inl i, hu, hv⟩
  let S : V → Finset ι := fun v => univ.filter (fun α => v ∈ K α)
  have hS2 : ∀ v : V, (S v).card = 2 := by
    intro v
    obtain ⟨w, hvw⟩ := card_pos.mp (hdeg v)
    obtain ⟨i₀, hvi₀, _⟩ := hcov ((SimpleGraph.mem_neighborFinset _ _ _).mp hvw)
    have hc1 : 1 ≤ (univ.filter (fun i => v ∈ C i)).card :=
      card_pos.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ _, hvi₀⟩⟩
    have hc2 : (univ.filter (fun i => v ∈ C i)).card ≤ 2 := hle v
    have hsplit : (S v).card = (univ.filter (fun i => v ∈ C i)).card +
        (univ.filter fun u : V => v ∈ K (.inr u)).card := by
      have heq : S v = (univ.filter (fun i => v ∈ C i)).image Sum.inl ∪
          (univ.filter fun u : V => v ∈ K (.inr u)).image Sum.inr := by
        ext x; constructor <;> intro hx
        · rcases x with i | u
          · exact mem_union_left _ (mem_image_of_mem Sum.inl
              (mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hx).2⟩))
          · exact mem_union_right _ (mem_image_of_mem Sum.inr
              (mem_filter.mpr ⟨mem_univ u, (mem_filter.mp hx).2⟩))
        · rcases mem_union.mp hx with h | h
          · rcases mem_image.mp h with ⟨i, hi, rfl⟩
            exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
          · rcases mem_image.mp h with ⟨u, hu, rfl⟩
            exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
      rw [heq, card_union_of_disjoint (by rw [disjoint_left]; simp),
        card_image_of_injective _ Sum.inl_injective,
        card_image_of_injective _ Sum.inr_injective]
    rw [hsplit]
    by_cases h1 : (univ.filter (fun i => v ∈ C i)).card = 1
    · have hr : (univ.filter fun u : V => v ∈ K (.inr u)) = {v} := by
        ext u; simp only [mem_filter, mem_univ, true_and, K, mem_singleton]
        split_ifs with hu
        · simp [eq_comm]
        · exact ⟨by simp, fun h => (hu (h ▸ h1)).elim⟩
      rw [h1, hr, card_singleton]
    · have h2 : (univ.filter (fun i => v ∈ C i)).card = 2 := by omega
      have hr : (univ.filter fun u : V => v ∈ K (.inr u)) = ∅ := by
        ext u; simp only [mem_filter, mem_univ, true_and, K, notMem_empty, iff_false]
        split_ifs with hu
        · simp only [mem_singleton]; intro h; subst h; omega
        · simp
      rw [h2, hr, card_empty]
  -- Partner clique `mate α v` for `v ∈ K α` (unique element of `(S v).erase α`).
  have hmate_ex : ∀ α v, v ∈ K α → ∃ β : ι, S v = {α, β} ∧ α ≠ β := by
    intro α v hv
    have hα : α ∈ S v := mem_filter.mpr ⟨mem_univ _, hv⟩
    have hc1 : ((S v).erase α).card = 1 := by rw [card_erase_of_mem hα, hS2 v]
    obtain ⟨β, hβ⟩ := card_eq_one.mp hc1
    have hβm : β ∈ (S v).erase α := hβ ▸ mem_singleton_self β
    refine ⟨β, ?_, (mem_erase.mp hβm).1.symm⟩
    ext γ; constructor
    · intro hγ
      by_cases hγα : γ = α
      · simp [hγα]
      · have : γ ∈ ({β} : Finset ι) := hβ ▸ mem_erase.mpr ⟨hγα, hγ⟩
        simp [mem_singleton.mp this]
    · simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl) <;> [exact hα; exact mem_of_mem_erase hβm]
  let mate : ι → V → ι := fun α v =>
    if h : v ∈ K α then (hmate_ex α v h).choose else α
  have hmate_spec : ∀ α v (h : v ∈ K α), S v = {α, mate α v} ∧ α ≠ mate α v := by
    intro α v h; simp only [mate, dif_pos h]; exact (hmate_ex α v h).choose_spec
  have hmate_mem : ∀ α v, v ∈ K α → v ∈ K (mate α v) := by
    intro α v h
    have hm : mate α v ∈ S v := by rw [(hmate_spec α v h).1]; simp
    exact (mem_filter.mp hm).2
  have hmate_inv : ∀ α v (h : v ∈ K α), mate (mate α v) v = α := by
    intro α v h
    obtain ⟨hs1, hne1⟩ := hmate_spec α v h
    obtain ⟨hs2, hne2⟩ := hmate_spec (mate α v) v (hmate_mem α v h)
    have hm : mate (mate α v) v ∈ ({α, mate α v} : Finset ι) := by
      rw [← hs1, hs2]; simp
    simp only [mem_insert, mem_singleton] at hm
    exact hm.resolve_right hne2.symm
  -- Exact degree formula `G.degree v = (|K α| - 1) + |K β \ K α|` for `S v = {α, β}`, `α ≠ β`.
  let exCnt : ι → ι → ℕ := fun α β => (K α \ K β).card
  have hdeg_eq : ∀ α v (h : v ∈ K α),
      G.degree v = (K α).card - 1 + exCnt (mate α v) α := by
    intro α v h
    set β := mate α v
    obtain ⟨hSv, hne⟩ := hmate_spec α v h
    have hvβ : v ∈ K β := hmate_mem α v h
    have hN : G.neighborFinset v = (K α ∪ K β).erase v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, mem_erase, mem_union]
      constructor
      · intro hvw
        obtain ⟨γ, hvγ, hwγ⟩ := hKcov hvw
        have hγ : γ ∈ ({α, β} : Finset ι) := hSv ▸ mem_filter.mpr ⟨mem_univ _, hvγ⟩
        simp only [mem_insert, mem_singleton] at hγ
        refine ⟨(G.ne_of_adj hvw).symm, ?_⟩
        rcases hγ with rfl | rfl <;> [exact Or.inl hwγ; exact Or.inr hwγ]
      · rintro ⟨hwv, hw | hw⟩
        · exact hKcl α h hw hwv.symm
        · exact hKcl β hvβ hw hwv.symm
    have hun : K α ∪ K β = K α ∪ (K β \ K α) := union_sdiff_self_eq_union.symm
    have hdj : Disjoint (K α) (K β \ K α) := disjoint_sdiff_self_right
    have hc1 : 1 ≤ (K α).card := card_pos.mpr ⟨v, h⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hN,
      card_erase_of_mem (mem_union_left _ h), hun, card_union_of_disjoint hdj]
    dsimp only [exCnt]; omega
  -- Edge weight share `ew α v w` and vertex charge `vc α v` at clique `α`.
  let ew : ι → V → V → ℝ := fun α v w =>
    (if mate α v = mate α w then
      (if exCnt α (mate α v) + exCnt (mate α v) α = 0 then (1 / 2 : ℝ)
        else (exCnt α (mate α v) : ℝ) /
          ((exCnt α (mate α v) : ℝ) + (exCnt (mate α v) α : ℝ)))
      else 1) / ((max (G.degree v) (G.degree w) : ℕ) : ℝ)
  let vc : ι → V → ℝ := fun α v =>
    if exCnt α (mate α v) + exCnt (mate α v) α = 0 then 1 / 9
    else phi9 (exCnt α (mate α v)) (exCnt (mate α v) α)
  -- Partition of `2 / 9` per vertex across its two cliques.
  have hvc_sum : (∑ α : ι, ∑ v ∈ K α, vc α v) = (2 / 9 : ℝ) * (Fintype.card V : ℝ) := by
    have hfl : ∀ α : ι, (∑ v ∈ K α, vc α v) = ∑ v ∈ univ.filter (fun v => v ∈ K α), vc α v :=
      fun α => congrArg (fun s => ∑ v ∈ s, vc α v) (by ext v; simp)
    simp_rw [hfl, sum_filter]
    rw [sum_comm]
    simp_rw [← sum_filter]
    have hv : ∀ v : V, (∑ α ∈ S v, vc α v) = 2 / 9 := by
      intro v
      obtain ⟨α, hα⟩ := card_pos.mp (by rw [hS2 v]; norm_num)
      have hvα : v ∈ K α := (mem_filter.mp hα).2
      obtain ⟨hSv, hne⟩ := hmate_spec α v hvα
      set β := mate α v
      have hinv : mate β v = α := hmate_inv α v hvα
      rw [hSv, sum_pair hne]
      dsimp only [vc]
      rw [hinv]
      by_cases hz : exCnt α β = 0 ∧ exCnt β α = 0
      · have h1 : exCnt α β + exCnt β α = 0 := by rw [hz.1, hz.2]
        have h2 : exCnt β α + exCnt α β = 0 := by rw [hz.1, hz.2]
        rw [if_pos h1, if_pos h2]; norm_num
      · have h1 : exCnt α β + exCnt β α ≠ 0 := fun h => hz ⟨by omega, by omega⟩
        have h2 : exCnt β α + exCnt α β ≠ 0 := fun h => hz ⟨by omega, by omega⟩
        rw [if_neg h1, if_neg h2]
        exact phi9_add (not_and_or.mp hz)
    calc (∑ v : V, ∑ α ∈ S v, vc α v) = ∑ _v : V, (2 / 9 : ℝ) := sum_congr rfl fun v _ => hv v
      _ = (2 / 9 : ℝ) * (Fintype.card V : ℝ) := by
          rw [sum_const, card_univ, nsmul_eq_mul]; ring
  -- Partition of `modifiedRandicIndex G` across cliques.
  have hew_sum : (1 / 2 : ℝ) * (∑ α : ι, ∑ v ∈ K α, ∑ w ∈ (K α).erase v, ew α v w) =
      modifiedRandicIndex G := by
    rw [modifiedRandicIndex_eq_lift,
      ordered_edge_sum G (fun a b => 1 / ((max a b : ℕ) : ℝ)) (fun a b => by rw [Nat.max_comm])]
    congr 1
    have hpair : ∀ v : V, ∀ w ∈ G.neighborFinset v,
        (∑ α ∈ univ.filter (fun α : ι => v ∈ K α ∧ w ∈ K α), ew α v w) =
        1 / ((max (G.degree v) (G.degree w) : ℕ) : ℝ) := by
      intro v w hvw
      have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hvw
      have hne_vw : v ≠ w := G.ne_of_adj hadj
      obtain ⟨α, hvα, hwα⟩ := hKcov hadj
      obtain ⟨hSv, hne_α⟩ := hmate_spec α v hvα
      set β := mate α v
      let I := univ.filter (fun γ : ι => v ∈ K γ ∧ w ∈ K γ)
      have hsub : I ⊆ {α, β} := by
        intro γ hγ; rw [← hSv]
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hγ).2.1⟩
      by_cases hwβ : w ∈ K β
      · have hI : I = {α, β} := Subset.antisymm hsub fun γ hγ => by
          simp only [mem_insert, mem_singleton] at hγ
          rcases hγ with rfl | rfl
          · exact mem_filter.mpr ⟨mem_univ _, hvα, hwα⟩
          · exact mem_filter.mpr ⟨mem_univ _, hmate_mem α v hvα, hwβ⟩
        have hSw : S w = {α, β} := (eq_of_subset_of_card_le (s := ({α, β} : Finset ι)) (by
          intro γ hγ
          simp only [mem_insert, mem_singleton] at hγ
          rcases hγ with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩)
          (by rw [hS2 w, card_pair hne_α])).symm
        have hmwα : mate α w = β := by
          obtain ⟨hs, hne'⟩ := hmate_spec α w hwα
          have : mate α w ∈ ({α, β} : Finset ι) :=
            hSw ▸ hs ▸ mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at this
          exact this.resolve_left hne'.symm
        have hmvβ : mate β v = α := hmate_inv α v hvα
        have hmwβ : mate β w = α := by rw [← hmwα]; exact hmate_inv α w hwα
        change (∑ γ ∈ I, ew γ v w) = _
        rw [hI, sum_pair hne_α]
        simp only [ew, show mate α v = β from rfl, hmwα, hmvβ, hmwβ, ↓reduceIte]
        by_cases hz : exCnt α β + exCnt β α = 0
        · rw [if_pos hz, if_pos (by omega : exCnt β α + exCnt α β = 0)]; ring
        · rw [if_neg hz, if_neg (by omega : exCnt β α + exCnt α β ≠ 0), ← add_div]
          have hne_d : (exCnt α β : ℝ) + (exCnt β α : ℝ) ≠ 0 :=
            ne_of_gt (by exact_mod_cast Nat.pos_of_ne_zero hz)
          have h1 : (exCnt α β : ℝ) / ((exCnt α β : ℝ) + (exCnt β α : ℝ)) +
              (exCnt β α : ℝ) / ((exCnt β α : ℝ) + (exCnt α β : ℝ)) = 1 := by
            rw [add_comm (exCnt β α : ℝ), ← add_div, div_self hne_d]
          rw [h1, one_div]
      · have hI : I = {α} := Subset.antisymm (fun γ hγ => by
            have := hsub hγ
            simp only [mem_insert, mem_singleton] at this ⊢
            exact this.resolve_right fun h => hwβ (h ▸ (mem_filter.mp hγ).2.2))
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hvα, hwα⟩))
        have hmw_ne : β ≠ mate α w := fun h => hwβ (h ▸ hmate_mem α w hwα)
        change (∑ γ ∈ I, ew γ v w) = _
        rw [hI, sum_singleton]
        simp only [ew, show mate α v = β from rfl, hmw_ne, ↓reduceIte]
    calc (∑ α : ι, ∑ v ∈ K α, ∑ w ∈ (K α).erase v, ew α v w)
        = ∑ α : ι, ∑ v : V, ∑ w : V,
            if v ∈ K α ∧ w ∈ K α ∧ w ≠ v then ew α v w else 0 := by
          refine sum_congr rfl fun α _ => by
            have h1 : ∀ v : V, (∑ w : V, if v ∈ K α ∧ w ∈ K α ∧ w ≠ v then ew α v w else 0) =
                if v ∈ K α then ∑ w ∈ (K α).erase v, ew α v w else 0 := fun v => by
              by_cases hv : v ∈ K α
              · simp only [hv, true_and, ← sum_filter, ↓reduceIte]
                exact congrArg (fun s => ∑ w ∈ s, ew α v w)
                  (by ext w; simp [mem_erase, and_comm])
              · simp [hv]
            simp_rw [h1, ← sum_filter]
            exact congrArg (fun s => ∑ v ∈ s, ∑ w ∈ (K α).erase v, ew α v w) (by ext v; simp)
      _ = ∑ v : V, ∑ w : V, ∑ α : ι,
            if v ∈ K α ∧ w ∈ K α ∧ w ≠ v then ew α v w else 0 := by
          rw [sum_comm]; refine sum_congr rfl fun v _ => sum_comm
      _ = ∑ v : V, ∑ w ∈ G.neighborFinset v,
            1 / ((max (G.degree v) (G.degree w) : ℕ) : ℝ) := by
          refine sum_congr rfl fun v _ => ?_
          have hrhs : (∑ w ∈ G.neighborFinset v,
              1 / ((max (G.degree v) (G.degree w) : ℕ) : ℝ)) =
              ∑ w : V, if w ∈ G.neighborFinset v then
                1 / ((max (G.degree v) (G.degree w) : ℕ) : ℝ) else 0 := by
            rw [← sum_filter, filter_mem_eq_inter, univ_inter]
          rw [hrhs]
          refine sum_congr rfl fun w _ => ?_
          by_cases hvw : G.Adj v w
          · have hne : w ≠ v := (G.ne_of_adj hvw).symm
            have hmw : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw
            simp only [hmw, ↓reduceIte]
            rw [← sum_filter, show (univ.filter fun α : ι => v ∈ K α ∧ w ∈ K α ∧ w ≠ v) =
              univ.filter fun α : ι => v ∈ K α ∧ w ∈ K α by ext α; simp [hne]]
            exact hpair v w hmw
          · have h0 : ∀ α : ι, ¬ (v ∈ K α ∧ w ∈ K α ∧ w ≠ v) := fun α ⟨hv, hw, hne⟩ =>
              hvw (hKcl α hv hw hne.symm)
            have hmw : w ∉ G.neighborFinset v := fun h =>
              hvw ((SimpleGraph.mem_neighborFinset _ _ _).mp h)
            simp only [hmw, h0, ↓reduceIte, sum_const_zero]
  -- Clique-by-clique surplus `surp α ≥ 0`, with strict positivity on at least one clique.
  let surp : ι → ℝ := fun α =>
    (1 / 2 : ℝ) * (∑ v ∈ K α, ∑ w ∈ (K α).erase v, ew α v w) - ∑ v ∈ K α, vc α v
  have htotal : modifiedRandicIndex G - (2 / 9 : ℝ) * (Fintype.card V : ℝ) =
      ∑ α : ι, surp α := by
    simp only [surp, sum_sub_distrib, ← mul_sum, hew_sum, hvc_sum]
  have hsurp : ∀ α : ι, 0 ≤ surp α ∧
      ((∃ v ∈ K α, exCnt α (mate α v) + exCnt (mate α v) α = 0 ∨ 1 ≤ exCnt α (mate α v)) →
        0 < surp α) := by
    intro α
    by_cases hneK : (K α).Nonempty
    · by_cases hall0 : ∃ v₀ ∈ K α, exCnt α (mate α v₀) = 0
      · rcases hall0 with ⟨v₀, hv₀, hex0⟩
        set β := mate α v₀
        have hsub : K α ⊆ K β := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hex0)
        have hmate_all : ∀ v ∈ K α, mate α v = β := by
          intro v hv
          obtain ⟨hSv, hne'⟩ := hmate_spec α v hv
          have hβS : β ∈ ({α, mate α v} : Finset ι) :=
            hSv ▸ mem_filter.mpr ⟨mem_univ _, hsub hv⟩
          simp only [mem_insert, mem_singleton] at hβS
          exact (hβS.resolve_left (hmate_spec α v₀ hv₀).2.symm).symm
        by_cases hey0 : exCnt β α = 0
        · -- Isolated complete-graph component `K α = K β` of size `r ≥ 2`: surplus `5 r / 36 > 0`.
          set r := (K α).card
          have hd0 : G.degree v₀ = r - 1 := by
            have := hdeg_eq α v₀ hv₀
            simpa only [show mate α v₀ = β from rfl, hey0, add_zero] using this
          have hr2 : 2 ≤ r := by have := hdeg v₀; omega
          have hdeg_all : ∀ v ∈ K α, G.degree v = r - 1 := fun v hv => by
            rw [hdeg_eq α v hv, hmate_all v hv, hey0, add_zero]
          have hew_eq : (1 / 2 : ℝ) * (∑ v ∈ K α, ∑ w ∈ (K α).erase v, ew α v w) =
              (r : ℝ) / 4 := by
            have h1 : ∀ v ∈ K α, ∀ w ∈ (K α).erase v, ew α v w = 1 / (2 * ((r - 1 : ℕ) : ℝ)) := by
              intro v hv w hw
              have hw' := mem_of_mem_erase hw
              simp only [ew, hmate_all v hv, hmate_all w hw', hex0, hey0, add_zero, ↓reduceIte,
                hdeg_all v hv, hdeg_all w hw', max_self]
              ring
            calc _ = (1 / 2 : ℝ) * ∑ v ∈ K α, ∑ _w ∈ (K α).erase v,
                    1 / (2 * ((r - 1 : ℕ) : ℝ)) := by
                  congr 1; exact sum_congr rfl fun v hv => sum_congr rfl fun w hw => h1 v hv w hw
              _ = (r : ℝ) / 4 := by
                  rw [sum_congr rfl (fun v hv => by
                      rw [sum_const, card_erase_of_mem hv, show (K α).card = r from rfl,
                        nsmul_eq_mul]),
                    sum_const, show (K α).card = r from rfl, nsmul_eq_mul]
                  have hr1 : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
                    exact_mod_cast (show 0 < r - 1 by omega)
                  field_simp; ring
          have hvc_eq : (∑ v ∈ K α, vc α v) = (r : ℝ) / 9 := by
            calc _ = ∑ _v ∈ K α, (1 / 9 : ℝ) := sum_congr rfl fun v hv => by
                  simp [vc, hmate_all v hv, hex0, hey0]
              _ = (r : ℝ) / 9 := by
                  rw [sum_const, show (K α).card = r from rfl, nsmul_eq_mul]; ring
          have hpos : 0 < surp α := by
            simp only [surp, hew_eq, hvc_eq]
            have : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
            linarith
          exact ⟨hpos.le, fun _ => hpos⟩
        · -- `K α ⊊ K β`: `ew = 0` and `vc = 0`, so `surp α = 0`.
          have h0 : surp α = 0 := by
            simp only [surp]
            have he0 : ∀ v ∈ K α, ∀ w ∈ (K α).erase v, ew α v w = 0 := fun v hv w hw => by
              dsimp only [ew];
                rw [hmate_all v hv, hmate_all w (mem_of_mem_erase hw), if_pos rfl,
                  if_neg (by omega), hex0]; simp
            have hv0' : ∀ v ∈ K α, vc α v = 0 := fun v hv => by
              simp [vc, phi9, hmate_all v hv, hex0, hey0]
            rw [sum_congr rfl (fun v hv => by
                rw [sum_congr rfl (fun w hw => he0 v hv w hw), sum_const_zero]),
              sum_const_zero, sum_congr rfl hv0', sum_const_zero, mul_zero, sub_zero]
          refine ⟨h0.ge, fun ⟨v, hv, hor⟩ => ?_⟩
          rw [hmate_all v hv, hex0] at hor; omega
      · -- Every vertex of `K α` has `1 ≤ exCnt α (mate α v)`: compare against singleton bundles!
        push Not at hall0
        obtain ⟨v₀, hv₀⟩ := hneK
        have hex0 : 1 ≤ exCnt α (mate α v₀) := Nat.pos_of_ne_zero (hall0 v₀ hv₀)
        have hcard2 : 2 ≤ (K α).card := by
          obtain ⟨v₁, hv₁⟩ := card_pos.mp hex0
          have hv₁α : v₁ ∈ K α := (mem_sdiff.mp hv₁).1
          have hne01 : v₀ ≠ v₁ := fun h => (mem_sdiff.mp hv₁).2 (h ▸ hmate_mem α v₀ hv₀)
          exact (card_pair hne01 ▸ card_le_card (by
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption))
        let u : ℕ := (K α).card - 1
        have hu1 : 1 ≤ u := by omega
        have hucard : (K α).card = u + 1 := by omega
        let aFn : K α → ℕ := fun v => exCnt (mate α v.1) α
        have hdegK : ∀ v : K α, G.degree v.1 = u + aFn v := fun v => hdeg_eq α v.1 v.2
        -- Loss from shared bundles grouped by partner clique `β`.
        have hloss : (1 / 2 : ℝ) * (∑ v ∈ K α, ∑ w ∈ (K α).erase v,
            (1 / ((max (G.degree v) (G.degree w) : ℕ) : ℝ) - ew α v w)) +
            ∑ v ∈ K α, vc α v ≤ ∑ v ∈ K α, phi9 u (exCnt (mate α v) α) := by
          let B : ι → Finset V := fun β => (K α).filter (fun v => mate α v = β)
          have hpart : ∀ g : V → ℝ, (∑ v ∈ K α, g v) = ∑ β : ι, ∑ v ∈ B β, g v := fun g =>
            (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) g).symm
          have hdiff_ew : (1 / 2 : ℝ) * (∑ v ∈ K α, ∑ w ∈ (K α).erase v,
              (1 / ((max (G.degree v) (G.degree w) : ℕ) : ℝ) - ew α v w)) =
              ∑ β : ι, (1 / 2 : ℝ) * ∑ v ∈ B β, ∑ w ∈ (B β).erase v,
                (if exCnt β α = 0 then (0 : ℝ)
                  else (exCnt β α : ℝ) / (((exCnt α β : ℝ) + (exCnt β α : ℝ)) *
                    ((u : ℝ) + (exCnt β α : ℝ)))) := by
            rw [hpart, mul_sum]
            refine sum_congr rfl fun β _ => ?_
            congr 1
            refine sum_congr rfl fun v hv => ?_
            have hvα : v ∈ K α := (mem_filter.mp hv).1
            have hmβ : mate α v = β := (mem_filter.mp hv).2
            have hexβ : 1 ≤ exCnt α β := hmβ ▸ Nat.pos_of_ne_zero (hall0 v hvα)
            have hsub : (B β).erase v ⊆ (K α).erase v :=
              erase_subset_erase v (filter_subset _ _)
            rw [← sum_subset hsub]
            · refine sum_congr rfl fun w hw => ?_
              have hwB := mem_of_mem_erase hw
              have hwα : w ∈ K α := (mem_filter.mp hwB).1
              have hmw : mate α w = β := (mem_filter.mp hwB).2
              have hdv : G.degree v = u + exCnt β α := hmβ ▸ hdeg_eq α v hvα
              have hdw : G.degree w = u + exCnt β α := hmw ▸ hdeg_eq α w hwα
              have hnz : exCnt α β + exCnt β α ≠ 0 := by omega
              dsimp only [ew];
                rw [hmβ, hmw, if_pos rfl, if_neg hnz, hdv, hdw, max_self, Nat.cast_add]
              by_cases ha0 : exCnt β α = 0
              · simp only [ha0, ↓reduceIte, Nat.cast_zero, add_zero]
                have hexp : (exCnt α β : ℝ) ≠ 0 := by exact_mod_cast (by omega : exCnt α β ≠ 0)
                rw [div_self hexp, sub_self]
              · simp only [ha0, ↓reduceIte]
                have h1 : ((exCnt α β : ℝ) + (exCnt β α : ℝ)) ≠ 0 :=
                  ne_of_gt (by exact_mod_cast (show 0 < exCnt α β + exCnt β α by omega))
                have h2 : ((u : ℝ) + (exCnt β α : ℝ)) ≠ 0 :=
                  ne_of_gt (by exact_mod_cast (show 0 < u + exCnt β α by omega))
                field_simp [h1, h2]; ring
            · intro w hw hwn
              have hne_wv : w ≠ v := (mem_erase.mp hw).1
              have hwα : w ∈ K α := (mem_erase.mp hw).2
              have hmw : mate α w ≠ β := fun h =>
                hwn (mem_erase.mpr ⟨hne_wv, mem_filter.mpr ⟨hwα, h⟩⟩)
              simp [ew, hmβ, hmw.symm]
          rw [hdiff_ew, hpart (vc α), hpart (fun v => phi9 u (exCnt (mate α v) α)),
            ← sum_add_distrib]
          refine sum_le_sum fun β _ => ?_
          by_cases hBne : (B β).Nonempty
          · obtain ⟨v₁, hv₁⟩ := hBne
            have hv₁α : v₁ ∈ K α := (mem_filter.mp hv₁).1
            have hm₁ : mate α v₁ = β := (mem_filter.mp hv₁).2
            have hexβ : 1 ≤ exCnt α β := hm₁ ▸ Nat.pos_of_ne_zero (hall0 v₁ hv₁α)
            have hB_eq : B β = K α ∩ K β := by
              ext w; simp only [B, mem_filter, mem_inter]
              refine ⟨fun ⟨hw, hm⟩ => ⟨hw, hm ▸ hmate_mem α w hw⟩, fun ⟨hwα, hwβ⟩ => ⟨hwα, ?_⟩⟩
              obtain ⟨hSw, _⟩ := hmate_spec α w hwα
              have hβS : β ∈ ({α, mate α w} : Finset ι) :=
                hSw ▸ mem_filter.mpr ⟨mem_univ _, hwβ⟩
              simp only [mem_insert, mem_singleton] at hβS
              have hne_αβ : α ≠ β := hm₁ ▸ (hmate_spec α v₁ hv₁α).2
              exact (hβS.resolve_left hne_αβ.symm).symm
            set r := (B β).card
            have hu_eq : u + 1 = exCnt α β + r := by
              rw [← hucard]; dsimp only [exCnt, r]; rw [hB_eq]
              exact (card_sdiff_add_card_inter (K α) (K β)).symm
            have h1 : (1 / 2 : ℝ) * (∑ v ∈ B β, ∑ _w ∈ (B β).erase v,
                (if exCnt β α = 0 then (0 : ℝ)
                  else (exCnt β α : ℝ) / (((exCnt α β : ℝ) + (exCnt β α : ℝ)) *
                    ((u : ℝ) + (exCnt β α : ℝ))))) =
                if exCnt β α = 0 then 0
                else ((r : ℝ) * ((r : ℝ) - 1) / 2) *
                  ((exCnt β α : ℝ) / (((exCnt α β : ℝ) + (exCnt β α : ℝ)) *
                    ((u : ℝ) + (exCnt β α : ℝ)))) := by
              by_cases ha0 : exCnt β α = 0
              · simp [ha0]
              · have hr1 : 1 ≤ r := card_pos.mpr ⟨v₁, hv₁⟩
                simp only [ha0, ↓reduceIte]
                rw [sum_congr rfl (fun v hv => by
                    rw [sum_const, card_erase_of_mem hv, show (B β).card = r from rfl,
                      nsmul_eq_mul]),
                  sum_const, show (B β).card = r from rfl, nsmul_eq_mul,
                  Nat.cast_sub hr1, Nat.cast_one]
                ring
            have h2 : (∑ v ∈ B β, vc α v) = (r : ℝ) * phi9 (exCnt α β) (exCnt β α) := by
              have hnz : ¬ (exCnt α β = 0 ∧ exCnt β α = 0) := by omega
              calc _ = ∑ _v ∈ B β, phi9 (exCnt α β) (exCnt β α) := sum_congr rfl fun v hv => by
                    simp only [vc, (mem_filter.mp hv).2, Nat.add_eq_zero_iff, hnz, ↓reduceIte]
                _ = _ := by rw [sum_const, show (B β).card = r from rfl, nsmul_eq_mul]
            have h3 : (∑ v ∈ B β, phi9 u (exCnt (mate α v) α)) = (r : ℝ) * phi9 u (exCnt β α) := by
              calc _ = ∑ _v ∈ B β, phi9 u (exCnt β α) := sum_congr rfl fun v hv => by
                    rw [(mem_filter.mp hv).2]
                _ = _ := by rw [sum_const, show (B β).card = r from rfl, nsmul_eq_mul]
            rw [h1, h2, h3, add_comm]
            exact bundle_gain_nonneg hu_eq hexβ
          · rw [not_nonempty_iff_eq_empty.mp hBne]; simp
        -- Apply `sorted_clique_modifiedRandic` and `star_surplus_two_ninths_pos`!
        obtain ⟨f, hmono, hsort⟩ := sorted_clique_modifiedRandic u aFn
          (fun _ => by omega)
        have hcf : Fintype.card (K α) = u + 1 := by rw [Fintype.card_coe, hucard]
        let f' : Fin (u + 1) ≃ K α := (finCongr hcf.symm).trans f
        have hmono' : Monotone (aFn ∘ f') := fun i j hij => hmono hij
        have hstar : (1 / 2 : ℝ) * (∑ v ∈ K α, ∑ w ∈ (K α).erase v,
            (1 : ℝ) / ((max (G.degree v) (G.degree w) : ℕ) : ℝ)) -
            ∑ v ∈ K α, phi9 u (exCnt (mate α v) α) =
            ∑ j : Fin (u + 1), ((j.1 : ℝ) / ((u + aFn (f' j) : ℕ) : ℝ) -
              phi9 u (aFn (f' j))) := by
          have hsub1 : (∑ v ∈ K α, ∑ w ∈ (K α).erase v,
              (1 : ℝ) / ((max (G.degree v) (G.degree w) : ℕ) : ℝ)) =
              ∑ v : K α, ∑ w ∈ univ.erase v,
                (1 : ℝ) / ((max (u + aFn v) (u + aFn w) : ℕ) : ℝ) := by
            rw [← sum_attach (K α)]
            refine sum_congr rfl fun v _ => ?_
            rw [← hdegK v]
            refine sum_bij (fun w hw => ⟨w, mem_of_mem_erase hw⟩)
              (fun w hw => mem_erase.mpr ⟨fun h => (mem_erase.mp hw).1 (congrArg Subtype.val h),
                mem_univ _⟩)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun w hw => ⟨w.1, mem_erase.mpr ⟨fun h => (mem_erase.mp hw).1 (Subtype.ext h),
                w.2⟩, rfl⟩)
              (fun w hw => by rw [hdegK ⟨w, mem_of_mem_erase hw⟩])
          have hsub2 : (∑ v ∈ K α, phi9 u (exCnt (mate α v) α)) =
              ∑ j : Fin (u + 1), phi9 u (aFn (f' j)) := by
            rw [← sum_attach (K α)]
            exact (Fintype.sum_equiv f' _ _ fun _ => rfl).symm
          have hsub3 : (∑ q : Fin (Fintype.card (K α)),
              (q.1 : ℝ) / ((u + aFn (f q) : ℕ) : ℝ)) =
              ∑ j : Fin (u + 1), (j.1 : ℝ) / ((u + aFn (f' j) : ℕ) : ℝ) :=
            Fintype.sum_equiv (finCongr hcf) _ _ fun _ => rfl
          have hsub1' : (1 / 2 : ℝ) * (∑ v ∈ K α, ∑ w ∈ (K α).erase v,
              (1 : ℝ) / ((max (G.degree v) (G.degree w) : ℕ) : ℝ)) =
              ∑ q : Fin (Fintype.card (K α)), (q.1 : ℝ) / ((u + aFn (f q) : ℕ) : ℝ) :=
            (congrArg ((1 / 2 : ℝ) * ·) hsub1).trans hsort
          rw [hsub1', hsub3, hsub2, ← sum_sub_distrib]
        have hpos_star := star_surplus_two_ninths_pos hu1 (aFn ∘ f') hmono'
        have hge_surp : (1 / 2 : ℝ) * (∑ v ∈ K α, ∑ w ∈ (K α).erase v,
            (1 : ℝ) / ((max (G.degree v) (G.degree w) : ℕ) : ℝ)) -
            ∑ v ∈ K α, phi9 u (exCnt (mate α v) α) ≤ surp α := by
          have hsplit : (∑ v ∈ K α, ∑ w ∈ (K α).erase v,
              (1 / ((max (G.degree v) (G.degree w) : ℕ) : ℝ) - ew α v w)) =
              (∑ v ∈ K α, ∑ w ∈ (K α).erase v,
                1 / ((max (G.degree v) (G.degree w) : ℕ) : ℝ)) -
              (∑ v ∈ K α, ∑ w ∈ (K α).erase v, ew α v w) := by
            simp_rw [sum_sub_distrib]
          rw [hsplit, mul_sub] at hloss
          change _ ≤ (1 / 2 : ℝ) * _ - _; linarith
        have hpos : 0 < surp α := lt_of_lt_of_le (hstar.symm ▸ hpos_star) hge_surp
        exact ⟨hpos.le, fun _ => hpos⟩
    · have hKe : K α = ∅ := not_nonempty_iff_eq_empty.mp hneK
      have hs0 : surp α = 0 := by simp [surp, hKe]
      refine ⟨hs0.ge, ?_⟩
      rintro ⟨v, hv, _⟩
      rw [hKe] at hv; exact (notMem_empty v hv).elim
  -- Exhibit a strictly positive clique from any vertex `v₀ : V`.
  let v₀ : V := Classical.arbitrary V
  obtain ⟨w₀, hw₀⟩ := card_pos.mp (hdeg v₀)
  obtain ⟨α₀, hvα₀, _⟩ := hKcov ((SimpleGraph.mem_neighborFinset _ _ _).mp hw₀)
  set β₀ := mate α₀ v₀
  have hpos_ex : ∃ γ : ι, 0 < surp γ := by
    by_cases hz : exCnt α₀ β₀ + exCnt β₀ α₀ = 0
    · exact ⟨α₀, (hsurp α₀).2 ⟨v₀, hvα₀, Or.inl hz⟩⟩
    · by_cases h1 : 1 ≤ exCnt α₀ β₀
      · exact ⟨α₀, (hsurp α₀).2 ⟨v₀, hvα₀, Or.inr h1⟩⟩
      · have h2 : 1 ≤ exCnt β₀ α₀ := by omega
        refine ⟨β₀, (hsurp β₀).2 ⟨v₀, hmate_mem α₀ v₀ hvα₀, Or.inr ?_⟩⟩
        rwa [hmate_inv α₀ v₀ hvα₀]
  rcases hpos_ex with ⟨γ, hγ⟩
  have hsum_pos : 0 < ∑ α : ι, surp α :=
    sum_pos' (fun α _ => (hsurp α).1) ⟨γ, mem_univ γ, hγ⟩
  linarith

open Classical in
/-- For every finite connected simple graph `F` with at least two edges, all three topological
indices of `L(F)` strictly exceed `(2 / 9) |E(F)|`:
`(2 / 9) |E(F)| < R'(L(F)) ≤ H(L(F)) ≤ R(L(F))`. -/
theorem lineGraph_indices_gt_two_ninths {V : Type*} [Fintype V] (F : SimpleGraph V)
    (hconn : F.Connected) (he : 2 ≤ F.edgeFinset.card) :
    (2 / 9 : ℝ) * (F.edgeFinset.card : ℝ) < modifiedRandicIndex F.lineGraph ∧
    modifiedRandicIndex F.lineGraph ≤ harmonicIndex F.lineGraph ∧
    harmonicIndex F.lineGraph ≤ randicIndex F.lineGraph := by
  have hLc : F.lineGraph.Connected := lineGraph_connected hconn (by omega)
  obtain ⟨e₁, he₁⟩ := card_pos.mp (by omega : 0 < F.edgeFinset.card)
  have : Nonempty F.edgeSet := ⟨⟨e₁, SimpleGraph.mem_edgeFinset.mp he₁⟩⟩
  have hdegL : ∀ e : F.edgeSet, 1 ≤ F.lineGraph.degree e := by
    intro e
    obtain ⟨e', he'⟩ := Fintype.exists_ne_of_one_lt_card (by rw [lineGraph_card]; omega) e
    obtain ⟨p⟩ := hLc e e'
    cases p with
    | nil => exact (he'.symm rfl).elim
    | @cons _ w _ hadj _ =>
      exact card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
  have hgt := krauszCover_modifiedRandic_gt_two_ninths F.lineGraph
    (lineGraph_isKrauszCover F) hdegL
  rw [lineGraph_card] at hgt
  obtain ⟨h1, h2, _⟩ := index_chain F.lineGraph
  exact ⟨hgt, h1, h2⟩

end TwoNinthsLower

/-! ### Section 4. Multi-level simple bipartite cascades and exact universal `IsGLB = 2 / 9` -/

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

open Classical in
private def layeredStepAdj (c k m B : ℕ) (j₁ j₂ : Fin (m + 1))
    (x : Fin (c ^ j₁.1 * k * B ^ (m + 1 + j₁.1)))
    (y : Fin (c ^ j₂.1 * k * B ^ (m + 1 + j₂.1))) : Prop :=
  j₂.1 = j₁.1 + 1 ∧ x.1 / (k * B ^ (m - j₂.1)) = y.1 / (c * (k * B ^ (m - j₁.1)))

open Classical in
private lemma layeredBip_adj {c : ℕ} {leaf : Bool} {k m B : ℕ}
    (u v : LayeredBipVert c leaf k m B) :
    (LayeredBip c leaf k m B).Adj u v ↔ match u, v with
      | .inl _, .inr (.inl ⟨j, _⟩) => j.1 = 0
      | .inr (.inl ⟨j, _⟩), .inl _ => j.1 = 0
      | .inr (.inl ⟨j₁, x⟩), .inr (.inl ⟨j₂, y⟩) =>
          layeredStepAdj c k m B j₁ j₂ x y ∨ layeredStepAdj c k m B j₂ j₁ y x
      | .inr (.inl ⟨j, x⟩), .inr (.inr z) =>
          match leaf, z with
          | true, w => j.1 = m ∧ x.1 = w.1
          | false, e => Fin.elim0 e
      | .inr (.inr z), .inr (.inl ⟨j, x⟩) =>
          match leaf, z with
          | true, w => j.1 = m ∧ x.1 = w.1
          | false, e => Fin.elim0 e
      | _, _ => False := by
  rcases u with a | (⟨j₁, x⟩ | z₁) <;> rcases v with b | (⟨j₂, y⟩ | z₂)
  · simp [LayeredBip, SimpleGraph.fromRel_adj]
  · simp [LayeredBip, SimpleGraph.fromRel_adj]
  · cases leaf <;> [exact Fin.elim0 z₂; simp [LayeredBip, SimpleGraph.fromRel_adj]]
  · simp [LayeredBip, SimpleGraph.fromRel_adj]
  · simp only [LayeredBip, SimpleGraph.fromRel_adj, layeredStepAdj, ne_eq, Sum.inr.injEq,
      Sum.inl.injEq, and_iff_right_iff_imp]
    rintro (⟨h, _⟩ | ⟨h, _⟩) heq <;> (have := congrArg (fun s => s.1.1) heq; dsimp at this; omega)
  · cases leaf <;> [exact Fin.elim0 z₂; simp [LayeredBip, SimpleGraph.fromRel_adj]]
  · cases leaf <;> [exact Fin.elim0 z₁; simp [LayeredBip, SimpleGraph.fromRel_adj]]
  · cases leaf <;> [exact Fin.elim0 z₁; simp [LayeredBip, SimpleGraph.fromRel_adj]]
  · cases leaf <;> [exact Fin.elim0 z₁; simp [LayeredBip, SimpleGraph.fromRel_adj]]

/-- The binary `(m + 1)`-level simple bipartite cascade approaching `2 / 9` (`c = 2`, pendant leaf
layer enabled, `k = 1`). -/
abbrev BipCascade (m B : ℕ) : SimpleGraph (LayeredBipVert 2 true 1 m B) :=
  LayeredBip 2 true 1 m B

/-- The equal-split `(m + 1)`-level simple bipartite cascade of minimum degree `k` approaching
`1 / 4` (`c = 1`, no pendant leaf layer). -/
abbrev MinDegCascade (k m B : ℕ) : SimpleGraph (LayeredBipVert 1 false k m B) :=
  LayeredBip 1 false k m B

open Classical in
private lemma card_block_fiber {M d : ℕ} (hd : 0 < d) (q : ℕ) (hq : q < M) :
    (univ.filter fun y : Fin (M * d) => y.1 / d = q).card = d := by
  have hgoal : (univ.filter fun y : Fin (M * d) => y.1 / d = q).card =
      (univ : Finset (Fin d)).card := by
    refine card_bij (fun (y : Fin (M * d)) _ => (⟨y.1 % d, Nat.mod_lt y.1 hd⟩ : Fin d))
      (fun _ _ => mem_univ _) (fun y₁ hy₁ y₂ hy₂ h => ?_) (fun r _ => ?_)
    · apply Fin.ext
      have h1 := (mem_filter.mp hy₁).2
      have h2 := (mem_filter.mp hy₂).2
      have hm : y₁.1 % d = y₂.1 % d := congrArg Fin.val h
      have e1 := Nat.div_add_mod y₁.1 d
      have e2 := Nat.div_add_mod y₂.1 d
      rw [h1, hm] at e1; rw [h2] at e2; omega
    · have hlt : q * d + r.1 < M * d := by
        have : (q + 1) * d ≤ M * d := Nat.mul_le_mul_right d (by omega)
        have := r.2; linarith
      refine ⟨⟨q * d + r.1, hlt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · dsimp only
        rw [Nat.add_comm, Nat.mul_comm q d, Nat.add_mul_div_left _ _ hd,
          Nat.div_eq_of_lt r.2, zero_add]
      · apply Fin.ext; dsimp only
        rw [Nat.add_comm, Nat.mul_comm q d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
  simpa only [card_univ, Fintype.card_fin] using hgoal

open Classical in
private lemma layered_factor_down {c k m B j : ℕ} (hj : j < m) :
    c ^ j * k * B ^ (m + 1 + j) = (c ^ j * B ^ (2 * j + 2)) * (k * B ^ (m - (j + 1))) := by
  have he : m + 1 + j = (2 * j + 2) + (m - (j + 1)) := by omega
  rw [he, pow_add]; ring

open Classical in
private lemma layered_factor_up {c k m B j : ℕ} (hj : j < m) :
    c ^ (j + 1) * k * B ^ (m + 1 + (j + 1)) =
      (c ^ j * B ^ (2 * j + 2)) * (c * (k * B ^ (m - j))) := by
  have he : m + 1 + (j + 1) = (2 * j + 2) + (m - j) := by omega
  rw [he, pow_add, pow_succ]; ring

open Classical in
private lemma layered_up_card {c k m B : ℕ}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hB : 1 ≤ B) {j : Fin (m + 1)} (hj : j.1 < m)
    (x : Fin (c ^ j.1 * k * B ^ (m + 1 + j.1))) :
    let j' : Fin (m + 1) := ⟨j.1 + 1, by omega⟩
    (univ.filter fun y : Fin (c ^ j'.1 * k * B ^ (m + 1 + j'.1)) =>
      layeredStepAdj c k m B j j' x y).card = c * (k * B ^ (m - j.1)) := by
  intro j'
  set M := c ^ j.1 * B ^ (2 * j.1 + 2)
  set d₁ := k * B ^ (m - (j.1 + 1))
  set d₂ := c * (k * B ^ (m - j.1))
  have hd₁ : 0 < d₁ := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hd₂ : 0 < d₂ := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
  have hq : x.1 / d₁ < M := Nat.div_lt_of_lt_mul (by
    have hx := x.2; have hf := layered_factor_down (c := c) (k := k) (B := B) hj
    rw [Nat.mul_comm d₁ M]; exact lt_of_lt_of_eq hx hf)
  have heq : c ^ j'.1 * k * B ^ (m + 1 + j'.1) = M * d₂ := layered_factor_up hj
  have hcard := card_block_fiber hd₂ (x.1 / d₁) hq
  rw [← hcard]
  refine card_bij (fun y _ => Fin.cast heq y)
    (fun y hy => mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hy).2).2.symm⟩)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun y hy => ⟨Fin.cast heq.symm y,
      mem_filter.mpr ⟨mem_univ _, rfl, (mem_filter.mp hy).2.symm⟩, rfl⟩)

open Classical in
private lemma layered_down_card {c k m B : ℕ}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hB : 1 ≤ B) {j : Fin (m + 1)} (hj : 1 ≤ j.1)
    (y : Fin (c ^ j.1 * k * B ^ (m + 1 + j.1))) :
    let j₀ : Fin (m + 1) := ⟨j.1 - 1, by omega⟩
    (univ.filter fun x : Fin (c ^ j₀.1 * k * B ^ (m + 1 + j₀.1)) =>
      layeredStepAdj c k m B j₀ j x y).card = k * B ^ (m - j.1) := by
  intro j₀
  have hj₀ : j₀.1 < m := by dsimp [j₀]; omega
  have hjj : j₀.1 + 1 = j.1 := by dsimp [j₀]; omega
  set M := c ^ j₀.1 * B ^ (2 * j₀.1 + 2)
  set d₁ := k * B ^ (m - j.1)
  set d₂ := c * (k * B ^ (m - j₀.1))
  have hd₁ : 0 < d₁ := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hd₂ : 0 < d₂ := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
  have hq : y.1 / d₂ < M := Nat.div_lt_of_lt_mul (by
    have h1 := layered_factor_up (c := c) (k := k) (B := B) hj₀
    rw [hjj] at h1
    rw [Nat.mul_comm d₂ M]; exact lt_of_lt_of_eq y.2 h1)
  have heq : c ^ j₀.1 * k * B ^ (m + 1 + j₀.1) = M * d₁ := by
    have h1 := layered_factor_down (c := c) (k := k) (B := B) hj₀
    rwa [hjj] at h1
  rw [← card_block_fiber hd₁ (y.1 / d₂) hq]
  refine card_bij (fun x _ => Fin.cast heq x)
    (fun x hx => mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hx).2).2⟩)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun x hx => ⟨Fin.cast heq.symm x,
      mem_filter.mpr ⟨mem_univ _, hjj.symm, (mem_filter.mp hx).2⟩, rfl⟩)

open Classical in
/-- Decomposition of the neighbor set of each intermediate vertex `(j, x)` into its lower
neighbors `downN` (size `q_j = k B^{m - j}`) and upper neighbors `upN` (size `c q_j` for `j < m`,
`1` for `j = m` with `leaf = true`, `0` for `j = m` with `leaf = false`). -/
private noncomputable def downN (c : ℕ) (leaf : Bool) (k m B : ℕ) (j : Fin (m + 1))
    (x : Fin (c ^ j.1 * k * B ^ (m + 1 + j.1))) : Finset (LayeredBipVert c leaf k m B) := by
  exact if hj : j.1 = 0 then univ.image Sum.inl
  else
    let j₀ : Fin (m + 1) := ⟨j.1 - 1, by omega⟩
    (univ.filter fun w : Fin (c ^ j₀.1 * k * B ^ (m + 1 + j₀.1)) =>
      layeredStepAdj c k m B j₀ j w x).image fun w => .inr (.inl ⟨j₀, w⟩)

open Classical in
private noncomputable def upN (c : ℕ) (leaf : Bool) (k m B : ℕ) (j : Fin (m + 1))
    (x : Fin (c ^ j.1 * k * B ^ (m + 1 + j.1))) : Finset (LayeredBipVert c leaf k m B) := by
  exact if hj : j.1 < m then
    let j' : Fin (m + 1) := ⟨j.1 + 1, by omega⟩
    (univ.filter fun y : Fin (c ^ j'.1 * k * B ^ (m + 1 + j'.1)) =>
      layeredStepAdj c k m B j j' x y).image fun y => .inr (.inl ⟨j', y⟩)
  else
    match leaf with
    | true =>
      have he : c ^ j.1 * k * B ^ (m + 1 + j.1) = c ^ m * k * B ^ (2 * m + 1) := by
        have hjm : j.1 = m := by omega
        rw [hjm, show m + 1 + m = 2 * m + 1 by omega]
      {Sum.inr (Sum.inr (Fin.cast he x))}
    | false => ∅

open Classical in
private lemma layered_mid_neighbors {c : ℕ} {leaf : Bool} {k m B : ℕ}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hB : 1 ≤ B) (j : Fin (m + 1))
    (x : Fin (c ^ j.1 * k * B ^ (m + 1 + j.1))) :
    (LayeredBip c leaf k m B).neighborFinset (.inr (.inl ⟨j, x⟩)) =
      downN c leaf k m B j x ∪ upN c leaf k m B j x ∧
    Disjoint (downN c leaf k m B j x) (upN c leaf k m B j x) ∧
    (downN c leaf k m B j x).card = k * B ^ (m - j.1) ∧
    (upN c leaf k m B j x).card =
      (if j.1 < m then c * (k * B ^ (m - j.1)) else if leaf then 1 else 0) := by
  have hN : (LayeredBip c leaf k m B).neighborFinset (.inr (.inl ⟨j, x⟩)) =
      downN c leaf k m B j x ∪ upN c leaf k m B j x := by
    ext v
    simp only [mem_union]
    rcases v with a | (⟨j₂, y⟩ | z) <;> simp only [SimpleGraph.mem_neighborFinset, layeredBip_adj]
    · simp only [downN, upN]
      constructor
      · intro hj0; left; rw [dif_pos hj0]; exact mem_image_of_mem _ (mem_univ a)
      · rintro (hd | hu)
        · by_cases hj0 : j.1 = 0
          · exact hj0
          · rw [dif_neg hj0] at hd; simp at hd
        · by_cases hjm : j.1 < m
          · rw [dif_pos hjm] at hu; simp at hu
          · rw [dif_neg hjm] at hu; cases leaf <;> simp at hu
    · simp only [downN, upN]
      constructor
      · rintro (hup | hdn)
        · right
          have hjm : j.1 < m := by have := hup.1; omega
          rw [dif_pos hjm]
          have hj2 : j₂ = ⟨j.1 + 1, by omega⟩ := Fin.ext hup.1
          subst hj2
          exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hup⟩, rfl⟩
        · left
          have hj0 : j.1 ≠ 0 := by have := hdn.1; omega
          rw [dif_neg hj0]
          have hj2 : j₂ = ⟨j.1 - 1, by omega⟩ := Fin.ext (by have := hdn.1; dsimp only; omega)
          subst hj2
          exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hdn⟩, rfl⟩
      · rintro (hd | hu)
        · by_cases hj0 : j.1 = 0
          · rw [dif_pos hj0] at hd; simp at hd
          · rw [dif_neg hj0] at hd
            simp only [mem_image, mem_filter, mem_univ, true_and] at hd
            rcases hd with ⟨w, hw, heq⟩
            obtain ⟨h1, h2⟩ := Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj heq))
            subst h1; cases eq_of_heq h2; exact Or.inr hw
        · by_cases hjm : j.1 < m
          · rw [dif_pos hjm] at hu
            simp only [mem_image, mem_filter, mem_univ, true_and] at hu
            rcases hu with ⟨w, hw, heq⟩
            obtain ⟨h1, h2⟩ := Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj heq))
            subst h1; cases eq_of_heq h2; exact Or.inl hw
          · rw [dif_neg hjm] at hu; cases leaf <;> simp at hu
    · cases leaf
      · exact Fin.elim0 z
      · simp only [downN, upN]
        constructor
        · rintro ⟨hjm, hxz⟩
          right; rw [dif_neg (by omega)]
          simp only [mem_singleton, Sum.inr.injEq]
          exact Fin.ext hxz.symm
        · rintro (hd | hu)
          · by_cases hj0 : j.1 = 0 <;> [rw [dif_pos hj0] at hd; rw [dif_neg hj0] at hd] <;>
              simp at hd
          · by_cases hjm : j.1 < m
            · rw [dif_pos hjm] at hu; simp at hu
            · rw [dif_neg hjm] at hu
              have hjm' : j.1 = m := by omega
              simp only [mem_singleton, Sum.inr.injEq] at hu
              exact ⟨hjm', by subst hu; rfl⟩
  have hdj : Disjoint (downN c leaf k m B j x) (upN c leaf k m B j x) := by
    rw [disjoint_left]
    intro v hd hu
    simp only [downN, upN] at hd hu
    by_cases hj0 : j.1 = 0 <;> [rw [dif_pos hj0] at hd; rw [dif_neg hj0] at hd] <;>
    (by_cases hjm : j.1 < m <;> [rw [dif_pos hjm] at hu; rw [dif_neg hjm] at hu])
    · simp only [mem_image, mem_univ, true_and] at hd
      simp only [mem_image] at hu
      rcases hd with ⟨a, rfl⟩; rcases hu with ⟨y, _, h⟩; cases h
    · simp only [mem_image, mem_univ, true_and] at hd
      rcases hd with ⟨a, rfl⟩
      cases leaf
      · exact (notMem_empty _ hu).elim
      · have h := mem_singleton.mp hu; cases h
    · simp only [mem_image] at hd hu
      rcases hd with ⟨w, _, rfl⟩
      rcases hu with ⟨y, _, h⟩
      have hj_eq : j.1 + 1 = j.1 - 1 := congrArg (fun p => p.1.1) (Sum.inl.inj (Sum.inr.inj h))
      omega
    · cases leaf
      · simp at hu
      · simp only [mem_singleton] at hu
        simp only [mem_image] at hd
        rcases hd with ⟨w, _, h⟩
        exact absurd (h.trans hu) (by simp)
  have hcd : (downN c leaf k m B j x).card = k * B ^ (m - j.1) := by
    simp only [downN]
    by_cases hj0 : j.1 = 0
    · rw [dif_pos hj0, hj0, Nat.sub_zero, card_image_of_injective _ Sum.inl_injective, card_fin]
    · rw [dif_neg hj0]
      refine (card_image_of_injective _ ?_).trans
        (layered_down_card hc hk hB (by omega) x)
      intro a b h; exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2
  have hcu : (upN c leaf k m B j x).card =
      (if j.1 < m then c * (k * B ^ (m - j.1)) else if leaf then 1 else 0) := by
    simp only [upN]
    by_cases hjm : j.1 < m
    · rw [dif_pos hjm, if_pos hjm]
      refine (card_image_of_injective _ ?_).trans
        (layered_up_card hc hk hB hjm x)
      intro a b h; exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2
    · rw [dif_neg hjm, if_neg hjm]
      cases leaf <;> simp
  exact ⟨hN, hdj, hcd, hcu⟩

open Classical in
private lemma layered_degrees {c : ℕ} {leaf : Bool} {k m B : ℕ}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hB : 1 ≤ B) :
    let F := LayeredBip c leaf k m B
    (∀ a : Fin (k * B ^ m),
      F.degree (.inl a) = k * B ^ (m + 1)) ∧
    (∀ (j : Fin (m + 1)) (x : Fin (c ^ j.1 * k * B ^ (m + 1 + j.1))),
      F.degree (.inr (.inl ⟨j, x⟩)) =
        if j.1 < m then (1 + c) * (k * B ^ (m - j.1))
        else k + (if leaf then 1 else 0)) ∧
    (∀ z : Fin (if leaf then c ^ m * k * B ^ (2 * m + 1) else 0),
      F.degree (.inr (.inr z)) = 1) := by
  refine ⟨fun a => ?_, fun j x => ?_, fun z => ?_⟩
  · let j0 : Fin (m + 1) := ⟨0, by omega⟩
    have h : (LayeredBip c leaf k m B).neighborFinset (.inl a) =
        univ.image (fun x : Fin (c ^ j0.1 * k * B ^ (m + 1 + j0.1)) =>
          (Sum.inr (Sum.inl ⟨j0, x⟩) : LayeredBipVert c leaf k m B)) := by
      ext v; rcases v with b | (⟨j, x⟩ | z)
      · simp [SimpleGraph.mem_neighborFinset, layeredBip_adj]
      · simp only [SimpleGraph.mem_neighborFinset, layeredBip_adj, mem_image, mem_univ,
          true_and, Sum.inr.injEq, Sum.inl.injEq]
        constructor
        · intro hj; have : j = j0 := Fin.ext hj; subst this; exact ⟨x, rfl⟩
        · rintro ⟨_, h⟩; exact congrArg Fin.val (Sigma.mk.inj h).1.symm
      · cases leaf <;> [exact Fin.elim0 z;
          simp [SimpleGraph.mem_neighborFinset, layeredBip_adj]]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h,
      card_image_of_injective _ (fun _ _ e =>
        eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj e))).2), card_fin]
    simp [j0]
  · obtain ⟨hN, hdj, hcd, hcu⟩ := layered_mid_neighbors (leaf := leaf) hc hk hB j x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hN, card_union_of_disjoint hdj, hcd, hcu]
    by_cases hjm : j.1 < m
    · rw [if_pos hjm, if_pos hjm]; ring
    · have hjm' : j.1 = m := by omega
      rw [if_neg hjm, if_neg hjm, hjm', Nat.sub_self, pow_zero, mul_one]
  · cases leaf
    · exact Fin.elim0 z
    · let jm : Fin (m + 1) := ⟨m, by omega⟩
      have he : c ^ m * k * B ^ (2 * m + 1) = c ^ jm.1 * k * B ^ (m + 1 + jm.1) := by
        simp [jm, show 2 * m + 1 = m + 1 + m by omega]
      have h : (LayeredBip c true k m B).neighborFinset (.inr (.inr z)) =
          {(Sum.inr (Sum.inl ⟨jm, Fin.cast he z⟩) : LayeredBipVert c true k m B)} := by
        ext v; rcases v with b | (⟨j, x⟩ | w)
        · simp [SimpleGraph.mem_neighborFinset, layeredBip_adj]
        · simp only [SimpleGraph.mem_neighborFinset, layeredBip_adj, mem_singleton,
            Sum.inr.injEq, Sum.inl.injEq]
          constructor
          · rintro ⟨hjm, hxz⟩
            have : j = jm := Fin.ext hjm; subst this
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hxz))
          · intro h; obtain ⟨h1, h2⟩ := Sigma.mk.inj h
            subst h1; cases eq_of_heq h2; exact ⟨rfl, rfl⟩
        · simp [SimpleGraph.mem_neighborFinset, layeredBip_adj]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, h, card_singleton]

open Classical in
private lemma layered_basic {c : ℕ} {leaf : Bool} {k m B : ℕ}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hB : 1 ≤ B) :
    let F := LayeredBip c leaf k m B
    F.Connected ∧
    F.IsBipartite ∧
    F.edgeFinset.card =
      (∑ j ∈ range (m + 1), c ^ j) * (k ^ 2 * B ^ (2 * m + 1)) +
        (if leaf then c ^ m * k * B ^ (2 * m + 1) else 0) := by
  let F := LayeredBip c leaf k m B
  obtain ⟨hdT, hdM, hdL⟩ := layered_degrees (c := c) (leaf := leaf) (k := k) (m := m) (B := B)
    hc hk hB
  have a0 : Fin (k * B ^ m) := ⟨0, Nat.mul_pos (by omega) (Nat.pow_pos (by omega))⟩
  have hrM : ∀ (n : ℕ) (hn : n ≤ m) (x : Fin (c ^ n * k * B ^ (m + 1 + n))),
      F.Reachable (.inl a0) (.inr (.inl ⟨⟨n, by omega⟩, x⟩)) := by
    intro n
    induction n with
    | zero => intro _ x; exact SimpleGraph.Adj.reachable ((layeredBip_adj _ _).mpr rfl)
    | succ n ih =>
      intro hn x
      obtain ⟨_, _, hcd, _⟩ :=
        layered_mid_neighbors (c := c) (leaf := leaf) hc hk hB ⟨n + 1, by omega⟩ x
      have hpos : 0 < (downN c leaf k m B ⟨n + 1, by omega⟩ x).card := by
        rw [hcd]; exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      obtain ⟨u, hu⟩ := card_pos.mp hpos
      simp only [downN, Nat.succ_ne_zero, ↓reduceDIte, mem_image,
        mem_filter, mem_univ, true_and] at hu
      rcases hu with ⟨w, hw, rfl⟩
      have hadj : F.Adj (.inr (.inl ⟨⟨n, by omega⟩, w⟩))
          (.inr (.inl ⟨⟨n + 1, by omega⟩, x⟩)) := (layeredBip_adj _ _).mpr (Or.inl hw)
      exact (ih (by omega) w).trans hadj.reachable
  have hr : ∀ v : LayeredBipVert c leaf k m B, F.Reachable (.inl a0) v := by
    rintro (a | (⟨j, x⟩ | z))
    · have x0 : Fin (c ^ 0 * k * B ^ (m + 1 + 0)) :=
        ⟨0, by simp only [pow_zero, one_mul, add_zero]; exact
          Nat.mul_pos (by omega) (Nat.pow_pos (by omega))⟩
      have h1 : F.Adj (.inl a0) (.inr (.inl ⟨⟨0, by omega⟩, x0⟩)) := (layeredBip_adj _ _).mpr rfl
      have h2 : F.Adj (.inr (.inl ⟨⟨0, by omega⟩, x0⟩)) (.inl a) := (layeredBip_adj _ _).mpr rfl
      exact h1.reachable.trans h2.reachable
    · exact hrM j.1 (by omega) x
    · cases leaf
      · exact Fin.elim0 z
      · have he : c ^ m * k * B ^ (2 * m + 1) = c ^ m * k * B ^ (m + 1 + m) := by
          rw [show 2 * m + 1 = m + 1 + m by omega]
        have hadj : F.Adj (.inr (.inl ⟨⟨m, by omega⟩, Fin.cast he z⟩)) (.inr (.inr z)) :=
          (layeredBip_adj _ _).mpr ⟨rfl, rfl⟩
        exact (hrM m le_rfl (Fin.cast he z)).trans hadj.reachable
  have hbip : F.IsBipartite := by
    have h01 : (0 : Fin 2) ≠ 1 := by norm_num
    refine ⟨SimpleGraph.Coloring.mk (fun v : LayeredBipVert c leaf k m B => match v with
      | .inl _ => (1 : Fin 2)
      | .inr (.inl ⟨j, _⟩) => if j.1 % 2 = 0 then 0 else 1
      | .inr (.inr _) => if (m + 1) % 2 = 0 then 0 else 1) ?_⟩
    intro u v huv
    have hadj : (LayeredBip c leaf k m B).Adj u v := huv
    rw [layeredBip_adj] at hadj
    rcases u with a | (⟨j₁, x⟩ | z₁) <;> rcases v with b | (⟨j₂, y⟩ | z₂)
    · exact hadj.elim
    · dsimp only at hadj ⊢; rw [hadj]; exact h01.symm
    · cases leaf <;> [exact Fin.elim0 z₂; exact hadj.elim]
    · dsimp only at hadj ⊢; rw [hadj]; exact h01
    · simp only [layeredStepAdj] at hadj; dsimp only
      rcases hadj with ⟨hj, _⟩ | ⟨hj, _⟩ <;>
        (rw [hj]; split_ifs <;> first | exact h01 | exact h01.symm | omega)
    · cases leaf
      · exact Fin.elim0 z₂
      · dsimp only at hadj ⊢; rw [hadj.1]
        split_ifs <;> first | exact h01 | exact h01.symm | omega
    · cases leaf <;> [exact Fin.elim0 z₁; exact hadj.elim]
    · cases leaf
      · exact Fin.elim0 z₁
      · dsimp only at hadj ⊢; rw [hadj.1]
        split_ifs <;> first | exact h01 | exact h01.symm | omega
    · cases leaf <;> [exact Fin.elim0 z₁; exact hadj.elim]
  have hedge : 2 * F.edgeFinset.card =
      2 * ((∑ j ∈ range (m + 1), c ^ j) * (k ^ 2 * B ^ (2 * m + 1)) +
        (if leaf then c ^ m * k * B ^ (2 * m + 1) else 0)) := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma]
    dsimp only [F]
    simp only [hdT, hdM, hdL, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hmid : (∑ j : Fin (m + 1), (c ^ j.1 * k * B ^ (m + 1 + j.1)) *
        (if j.1 < m then (1 + c) * (k * B ^ (m - j.1)) else k + (if leaf then 1 else 0))) =
        (∑ j ∈ range m, (c ^ j + c ^ (j + 1)) * (k ^ 2 * B ^ (2 * m + 1))) +
        c ^ m * (k ^ 2 * B ^ (2 * m + 1)) +
        (if leaf then c ^ m * k * B ^ (2 * m + 1) else 0) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_self_iff_false]
      have h1 : (∑ i : Fin m, c ^ i.1 * k * B ^ (m + 1 + i.1) *
          ((1 + c) * (k * B ^ (m - i.1)))) =
          ∑ j ∈ range m, (c ^ j + c ^ (j + 1)) * (k ^ 2 * B ^ (2 * m + 1)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun i _ => ?_
        have he : (m + 1 + i.1) + (m - i.1) = 2 * m + 1 := by have := i.2; omega
        calc c ^ i.1 * k * B ^ (m + 1 + i.1) * ((1 + c) * (k * B ^ (m - i.1)))
            = (c ^ i.1 + c ^ i.1 * c) * (k ^ 2 * (B ^ (m + 1 + i.1) * B ^ (m - i.1))) := by ring
          _ = (c ^ i.1 + c ^ (i.1 + 1)) * (k ^ 2 * B ^ (2 * m + 1)) := by
              rw [← pow_add, he, ← pow_succ]
      have h2 : c ^ m * k * B ^ (m + 1 + m) * (k + if leaf then 1 else 0) =
          c ^ m * (k ^ 2 * B ^ (2 * m + 1)) +
          (if leaf then c ^ m * k * B ^ (2 * m + 1) else 0) := by
        rw [show m + 1 + m = 2 * m + 1 by omega]
        cases leaf <;> simp <;> ring
      rw [h1, h2, add_assoc]
    have htel : (k * B ^ m) * (k * B ^ (m + 1)) +
        (∑ j ∈ range m, (c ^ j + c ^ (j + 1)) * (k ^ 2 * B ^ (2 * m + 1))) +
        c ^ m * (k ^ 2 * B ^ (2 * m + 1)) =
        2 * ((∑ j ∈ range (m + 1), c ^ j) * (k ^ 2 * B ^ (2 * m + 1))) := by
      have htop : (k * B ^ m) * (k * B ^ (m + 1)) = c ^ 0 * (k ^ 2 * B ^ (2 * m + 1)) := by
        rw [pow_zero, one_mul, show 2 * m + 1 = m + (m + 1) by omega, pow_add]; ring
      simp_rw [add_mul]
      rw [htop, sum_add_distrib, ← sum_mul, ← sum_mul]
      have hs1 : (∑ j ∈ range (m + 1), c ^ j) = (∑ j ∈ range m, c ^ j) + c ^ m :=
        sum_range_succ _ m
      have hs2 : (∑ j ∈ range (m + 1), c ^ j) = c ^ 0 + ∑ j ∈ range m, c ^ (j + 1) := by
        rw [sum_range_succ' (fun j => c ^ j) m, add_comm]
      set K := k ^ 2 * B ^ (2 * m + 1)
      calc c ^ 0 * K + ((∑ j ∈ range m, c ^ j) * K + (∑ j ∈ range m, c ^ (j + 1)) * K) + c ^ m * K
          = ((∑ j ∈ range m, c ^ j) + c ^ m) * K + (c ^ 0 + ∑ j ∈ range m, c ^ (j + 1)) * K := by
            ring
        _ = 2 * ((∑ j ∈ range (m + 1), c ^ j) * K) := by rw [← hs1, ← hs2]; ring
    rw [hmid, mul_one]
    cases leaf <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  have : Nonempty (LayeredBipVert c leaf k m B) := ⟨.inl a0⟩
  exact ⟨⟨fun u v => (hr u).symm.trans (hr v)⟩, hbip, Nat.eq_of_mul_eq_mul_left (by omega) hedge⟩

open Classical in
private lemma star_split_upper {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    (v : V) (D U : Finset V) (dD dU : ℕ)
    (hN : F.neighborFinset v = D ∪ U) (hdj : Disjoint D U) (hdD : 0 < dD) (hdU : 0 < dU)
    (hgeD : ∀ y ∈ D, dD ≤ F.degree v + F.degree y - 2)
    (hgeU : ∀ y ∈ U, dU ≤ F.degree v + F.degree y - 2) :
    (1 / 2 : ℝ) * (∑ y ∈ F.neighborFinset v, ∑ z ∈ (F.neighborFinset v).erase y,
      (1 : ℝ) / Real.sqrt
        (((F.degree v + F.degree y - 2) * (F.degree v + F.degree z - 2) : ℕ) : ℝ)) ≤
    (D.card : ℝ) * ((D.card - 1 : ℕ) : ℝ) / (2 * (dD : ℝ)) +
    (U.card : ℝ) * ((U.card - 1 : ℕ) : ℝ) / (2 * (dU : ℝ)) +
    (D.card : ℝ) * (U.card : ℝ) / Real.sqrt ((dD : ℝ) * (dU : ℝ)) := by
  let w : ℕ → ℕ → ℝ := fun a b => 1 / Real.sqrt ((a * b : ℕ) : ℝ)
  have hw : ∀ a b, w a b = w b a := fun a b => by dsimp only [w]; rw [Nat.mul_comm]
  have hw_mono : ∀ {a₁ b₁ a₂ b₂ : ℕ}, 0 < a₁ → 0 < b₁ → a₁ ≤ a₂ → b₁ ≤ b₂ →
      w a₂ b₂ ≤ w a₁ b₁ := fun ha hb h1 h2 =>
    div_le_div_of_nonneg_left zero_le_one
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos ha hb)))
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.mul_le_mul h1 h2)))
  have hw_diag : ∀ {a : ℕ}, w a a = 1 / (a : ℝ) := fun {a} => by
    dsimp only [w]; rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg a)]
  change (1 / 2 : ℝ) * (∑ y ∈ F.neighborFinset v, ∑ z ∈ (F.neighborFinset v).erase y,
    w (F.degree v + F.degree y - 2) (F.degree v + F.degree z - 2)) ≤ _
  rw [hN, sum_union hdj]
  have h1 : (∑ y ∈ D, ∑ z ∈ (D ∪ U).erase y,
      w (F.degree v + F.degree y - 2) (F.degree v + F.degree z - 2)) ≤
      (D.card : ℝ) * ((D.card - 1 : ℕ) : ℝ) * w dD dD +
      (D.card : ℝ) * (U.card : ℝ) * w dD dU := by
    calc _ ≤ ∑ _y ∈ D, (((D.card - 1 : ℕ) : ℝ) * w dD dD + (U.card : ℝ) * w dD dU) := by
          refine sum_le_sum fun y hy => ?_
          rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp hdj hy),
            sum_union (hdj.mono_left (erase_subset y D))]
          refine add_le_add ?_ ?_
          · exact (sum_le_sum fun z hz =>
              hw_mono hdD hdD (hgeD y hy) (hgeD z (mem_of_mem_erase hz))).trans_eq
              (by rw [sum_const, card_erase_of_mem hy, nsmul_eq_mul])
          · exact (sum_le_sum fun z hz => hw_mono hdD hdU (hgeD y hy) (hgeU z hz)).trans_eq
              (by rw [sum_const, nsmul_eq_mul])
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have h2 : (∑ y ∈ U, ∑ z ∈ (D ∪ U).erase y,
      w (F.degree v + F.degree y - 2) (F.degree v + F.degree z - 2)) ≤
      (D.card : ℝ) * (U.card : ℝ) * w dD dU +
      (U.card : ℝ) * ((U.card - 1 : ℕ) : ℝ) * w dU dU := by
    calc _ ≤ ∑ _y ∈ U, ((D.card : ℝ) * w dD dU + ((U.card - 1 : ℕ) : ℝ) * w dU dU) := by
          refine sum_le_sum fun y hy => ?_
          rw [erase_union_distrib, erase_eq_of_notMem (disjoint_right.mp hdj hy),
            sum_union (hdj.mono_right (erase_subset y U))]
          refine add_le_add ?_ ?_
          · calc (∑ z ∈ D, w (F.degree v + F.degree y - 2) (F.degree v + F.degree z - 2))
                ≤ ∑ _z ∈ D, w dD dU := sum_le_sum fun z hz => by
                  rw [hw]; exact hw_mono hdD hdU (hgeD z hz) (hgeU y hy)
              _ = (D.card : ℝ) * w dD dU := by rw [sum_const, nsmul_eq_mul]
          · exact (sum_le_sum fun z hz =>
              hw_mono hdU hdU (hgeU y hy) (hgeU z (mem_of_mem_erase hz))).trans_eq
              (by rw [sum_const, card_erase_of_mem hy, nsmul_eq_mul])
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hwd : w dD dU = 1 / Real.sqrt ((dD : ℝ) * (dU : ℝ)) := by simp [w]
  rw [hw_diag, hwd, mul_one_div, mul_one_div] at h1
  rw [hw_diag, hwd, mul_one_div, mul_one_div] at h2
  calc (1 / 2 : ℝ) * (_ + _)
      ≤ (1 / 2 : ℝ) * ((D.card : ℝ) * ((D.card - 1 : ℕ) : ℝ) / (dD : ℝ) +
          (D.card : ℝ) * (U.card : ℝ) / Real.sqrt ((dD : ℝ) * (dU : ℝ)) +
          ((D.card : ℝ) * (U.card : ℝ) / Real.sqrt ((dD : ℝ) * (dU : ℝ)) +
            (U.card : ℝ) * ((U.card - 1 : ℕ) : ℝ) / (dU : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)
    _ = _ := by ring

private lemma layered_mid_arith {c B Nj qj dD dU i : ℕ} {E0 : ℝ}
    (hc : 1 ≤ c) (hB : 2 ≤ B) (hqj : 0 < qj) (hdD : 0 < dD) (hdU : 0 < dU) (hE0 : 0 < E0)
    (hNq : (Nj : ℝ) * (qj : ℝ) = (c : ℝ) ^ i * E0)
    (hdD_ge : (B : ℝ) * (qj : ℝ) ≤ (dD : ℝ))
    (hdU_eq : (dU : ℝ) = (1 + (c : ℝ)) * (qj : ℝ))
    (hB_le : 1 / (B : ℝ) ≤ 1 / Real.sqrt B) :
    (Nj : ℝ) * ((qj : ℝ) * ((qj - 1 : ℕ) : ℝ) / (2 * (dD : ℝ))) +
    (Nj : ℝ) * (((c * qj : ℕ) : ℝ) * ((c * qj - 1 : ℕ) : ℝ) / (2 * (dU : ℝ))) +
    (Nj : ℝ) * ((qj : ℝ) * ((c * qj : ℕ) : ℝ) / Real.sqrt ((dD : ℝ) * (dU : ℝ))) ≤
    (((c : ℝ) / (2 * (1 + (c : ℝ))) * (c : ℝ) ^ (i + 1)) +
      ((c : ℝ) ^ i + (c : ℝ) ^ (i + 1)) / Real.sqrt B) * E0 := by
  have hcr : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr (by linarith)
  have hqj_pos : (0 : ℝ) < qj := Nat.cast_pos.mpr hqj
  have _ : (0 : ℝ) < dD := Nat.cast_pos.mpr hdD
  have _ : (0 : ℝ) < dU := Nat.cast_pos.mpr hdU
  have h1 : (Nj : ℝ) * ((qj : ℝ) * ((qj - 1 : ℕ) : ℝ) / (2 * (dD : ℝ))) ≤
      ((c : ℝ) ^ i / Real.sqrt B) * E0 := by
    have hqle : ((qj - 1 : ℕ) : ℝ) ≤ qj := by exact_mod_cast Nat.sub_le qj 1
    calc (Nj : ℝ) * ((qj : ℝ) * ((qj - 1 : ℕ) : ℝ) / (2 * (dD : ℝ)))
        ≤ (Nj : ℝ) * ((qj : ℝ) * (qj : ℝ) / (1 * ((B : ℝ) * (qj : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqle hqj_pos.le)
              (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)))
            (Nat.cast_nonneg _)
      _ = ((Nj : ℝ) * (qj : ℝ)) * (1 / (B : ℝ)) := by field_simp
      _ = (c : ℝ) ^ i * E0 * (1 / (B : ℝ)) := by rw [hNq]
      _ ≤ (c : ℝ) ^ i * E0 * (1 / Real.sqrt B) :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
      _ = ((c : ℝ) ^ i / Real.sqrt B) * E0 := by ring
  have h2 : (Nj : ℝ) * (((c * qj : ℕ) : ℝ) * ((c * qj - 1 : ℕ) : ℝ) / (2 * (dU : ℝ))) ≤
      ((c : ℝ) / (2 * (1 + (c : ℝ))) * (c : ℝ) ^ (i + 1)) * E0 := by
    have hcle : ((c * qj - 1 : ℕ) : ℝ) ≤ (c : ℝ) * qj := by exact_mod_cast Nat.sub_le (c * qj) 1
    rw [hdU_eq, Nat.cast_mul]
    calc (Nj : ℝ) * ((c : ℝ) * qj * ((c * qj - 1 : ℕ) : ℝ) / (2 * ((1 + (c : ℝ)) * qj)))
        ≤ (Nj : ℝ) * ((c : ℝ) * qj * ((c : ℝ) * qj) / (2 * ((1 + (c : ℝ)) * qj))) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcle (by positivity))
              (by positivity)) (Nat.cast_nonneg _)
      _ = (c : ℝ) / (2 * (1 + (c : ℝ))) * ((c : ℝ) * ((Nj : ℝ) * qj)) := by field_simp
      _ = ((c : ℝ) / (2 * (1 + (c : ℝ))) * (c : ℝ) ^ (i + 1)) * E0 := by
          rw [hNq, pow_succ]; ring
  have h3 : (Nj : ℝ) * ((qj : ℝ) * ((c * qj : ℕ) : ℝ) / Real.sqrt ((dD : ℝ) * (dU : ℝ))) ≤
      ((c : ℝ) ^ (i + 1) / Real.sqrt B) * E0 := by
    have hsq_ge : (qj : ℝ) * Real.sqrt B ≤ Real.sqrt ((dD : ℝ) * (dU : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (qj : ℝ) * Real.sqrt B)]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt (by linarith), hdU_eq]
      have hmul : (B : ℝ) * qj * ((1 + (c : ℝ)) * qj) ≤ (dD : ℝ) * ((1 + (c : ℝ)) * qj) :=
        mul_le_mul_of_nonneg_right hdD_ge (by positivity)
      have h12 : (B : ℝ) * qj ^ 2 ≤ (B : ℝ) * qj * ((1 + (c : ℝ)) * qj) := by
        have : (1 : ℝ) * ((B : ℝ) * qj ^ 2) ≤ (1 + (c : ℝ)) * ((B : ℝ) * qj ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      linarith
    rw [Nat.cast_mul]
    calc (Nj : ℝ) * ((qj : ℝ) * ((c : ℝ) * qj) / Real.sqrt ((dD : ℝ) * (dU : ℝ)))
        ≤ (Nj : ℝ) * ((qj : ℝ) * ((c : ℝ) * qj) / ((qj : ℝ) * Real.sqrt B)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_ge)
            (Nat.cast_nonneg _)
      _ = (c : ℝ) * ((Nj : ℝ) * qj) / Real.sqrt B := by field_simp
      _ = ((c : ℝ) ^ (i + 1) / Real.sqrt B) * E0 := by rw [hNq, pow_succ]; ring
  have hsum := add_le_add (add_le_add h1 h2) h3
  have hrhs : ((c : ℝ) ^ i / Real.sqrt B) * E0 +
      ((c : ℝ) / (2 * (1 + (c : ℝ))) * (c : ℝ) ^ (i + 1)) * E0 +
      ((c : ℝ) ^ (i + 1) / Real.sqrt B) * E0 =
      (((c : ℝ) / (2 * (1 + (c : ℝ))) * (c : ℝ) ^ (i + 1)) +
        ((c : ℝ) ^ i + (c : ℝ) ^ (i + 1)) / Real.sqrt B) * E0 := by ring
  linarith

open Classical in
private lemma layered_top_leaf_upper {c : ℕ} {leaf : Bool} {k m B : ℕ}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hm : 1 ≤ m) (hB : 2 ≤ B) :
    let F := LayeredBip c leaf k m B
    let w : ℕ → ℕ → ℝ := fun a b => 1 / Real.sqrt ((a * b : ℕ) : ℝ)
    (1 / 2 : ℝ) * (∑ a : Fin (k * B ^ m), ∑ y ∈ F.neighborFinset (.inl a),
      ∑ z ∈ (F.neighborFinset (.inl a)).erase y,
        w (F.degree (.inl a) + F.degree y - 2) (F.degree (.inl a) + F.degree z - 2)) <
      (1 / 2 : ℝ) * ((k ^ 2 * B ^ (2 * m + 1) : ℕ) : ℝ) ∧
    (1 / 2 : ℝ) *
      (∑ z : Fin (if leaf then c ^ m * k * B ^ (2 * m + 1) else 0),
        ∑ y ∈ F.neighborFinset (.inr (.inr z)),
          ∑ u ∈ (F.neighborFinset (.inr (.inr z))).erase y,
            w (F.degree (.inr (.inr z)) + F.degree y - 2)
              (F.degree (.inr (.inr z)) + F.degree u - 2)) = 0 := by
  intro F w
  set E0 : ℝ := ((k ^ 2 * B ^ (2 * m + 1) : ℕ) : ℝ)
  obtain ⟨hdT, hdM, hdL⟩ :=
    layered_degrees (c := c) (leaf := leaf) (k := k) (m := m) (B := B) hc hk (by omega)
  refine ⟨?_, ?_⟩
  · have ha : ∀ a : Fin (k * B ^ m),
        (1 / 2 : ℝ) * (∑ y ∈ F.neighborFinset (.inl a), ∑ z ∈ (F.neighborFinset (.inl a)).erase y,
          w (F.degree (.inl a) + F.degree y - 2) (F.degree (.inl a) + F.degree z - 2)) ≤
        ((k * B ^ (m + 1) : ℕ) : ℝ) * ((k * B ^ (m + 1) - 1 : ℕ) : ℝ) /
          (2 * ((k * B ^ (m + 1) : ℕ) : ℝ)) := by
      intro a
      have hcN : (F.neighborFinset (.inl a)).card = k * B ^ (m + 1) := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdT]
      have hge : ∀ y ∈ F.neighborFinset (.inl a),
          k * B ^ (m + 1) ≤ F.degree (.inl a) + F.degree y - 2 := by
        intro y hy
        rcases y with b | (⟨j, x⟩ | z)
        · simp [F, layeredBip_adj] at hy
        · have hj0 : j.1 = 0 := by
            have hadj : F.Adj (.inl a) (.inr (.inl ⟨j, x⟩)) :=
              (SimpleGraph.mem_neighborFinset _ _ _).mp hy
            simpa [F, layeredBip_adj] using hadj
          rw [hdT, hdM, if_pos (by omega : j.1 < m)]
          have : 2 ≤ (1 + c) * (k * B ^ (m - j.1)) :=
            Nat.mul_le_mul (by omega : 2 ≤ 1 + c)
              (Nat.mul_pos hk (Nat.pow_pos (by omega : 0 < B)))
          omega
        · cases leaf <;> [exact Fin.elim0 z; simp [F, layeredBip_adj] at hy]
      have h0 := star_split_upper F (.inl a) (F.neighborFinset (.inl a)) ∅ (k * B ^ (m + 1)) 1
        (union_empty _).symm (disjoint_empty_right _)
        (Nat.mul_pos hk (Nat.pow_pos (by omega))) Nat.one_pos hge
        (fun _ h => (notMem_empty _ h).elim)
      rw [hcN, card_empty] at h0
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero] at h0
      exact h0
    have hd_pos : 0 < k * B ^ (m + 1) := Nat.mul_pos hk (Nat.pow_pos (by omega))
    have hlt_one : ((k * B ^ (m + 1) - 1 : ℕ) : ℝ) < ((k * B ^ (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_lt hd_pos Nat.one_pos
    have hpos_top : (0 : ℝ) < ((k * B ^ m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos hk (Nat.pow_pos (by omega)))
    have hpos_d : (0 : ℝ) < ((k * B ^ (m + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hd_pos
    have hE0_eq : ((k * B ^ m : ℕ) : ℝ) * ((k * B ^ (m + 1) : ℕ) : ℝ) = E0 := by
      dsimp only [E0]; push_cast
      rw [show 2 * m + 1 = m + (m + 1) by omega, pow_add]; ring
    calc _ = ∑ a : Fin (k * B ^ m), (1 / 2 : ℝ) * ∑ y ∈ F.neighborFinset (.inl a),
            ∑ z ∈ (F.neighborFinset (.inl a)).erase y,
              w (F.degree (.inl a) + F.degree y - 2) (F.degree (.inl a) + F.degree z - 2) :=
          mul_sum _ _ _
      _ ≤ ∑ _a : Fin (k * B ^ m),
            ((k * B ^ (m + 1) : ℕ) : ℝ) * ((k * B ^ (m + 1) - 1 : ℕ) : ℝ) /
              (2 * ((k * B ^ (m + 1) : ℕ) : ℝ)) := sum_le_sum fun a _ => ha a
      _ = ((k * B ^ m : ℕ) : ℝ) * ((k * B ^ (m + 1) - 1 : ℕ) : ℝ) / 2 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
      _ < ((k * B ^ m : ℕ) : ℝ) * ((k * B ^ (m + 1) : ℕ) : ℝ) / 2 :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt_one hpos_top) two_pos
      _ = (1 / 2 : ℝ) * E0 := by rw [hE0_eq]; ring
  · suffices ∀ z, (∑ y ∈ F.neighborFinset (.inr (.inr z)),
        ∑ u ∈ (F.neighborFinset (.inr (.inr z))).erase y,
          w (F.degree (.inr (.inr z)) + F.degree y - 2)
            (F.degree (.inr (.inr z)) + F.degree u - 2)) = 0 by
      simp [this]
    intro z
    refine sum_eq_zero fun y hy => ?_
    have hc0 : ((F.neighborFinset (.inr (.inr z))).erase y).card = 0 := by
      rw [card_erase_of_mem hy, SimpleGraph.card_neighborFinset_eq_degree, hdL z]
    rw [card_eq_zero.mp hc0, sum_empty]

private lemma layered_err_bound {c m : ℕ} {leaf : Bool} {B E0 cardE : ℝ}
    (hcr : (1 : ℝ) ≤ c) (hsB : 0 < Real.sqrt B) (hE0 : 0 < E0)
    (hEr : cardE =
      ((∑ j ∈ range (m + 1), (c : ℝ) ^ j) + (if leaf then (c : ℝ) ^ m else 0)) * E0) :
    (((∑ j ∈ range m, ((c : ℝ) ^ j + (c : ℝ) ^ (j + 1))) + (c : ℝ) ^ m +
      (if leaf then (c : ℝ) ^ m else 0)) / Real.sqrt B) * E0 ≤
    (2 / Real.sqrt B) * cardE := by
  have hs1 : (∑ j ∈ range m, (c : ℝ) ^ j) + (c : ℝ) ^ m = ∑ j ∈ range (m + 1), (c : ℝ) ^ j :=
    (sum_range_succ _ m).symm
  have hs2 : (∑ j ∈ range m, (c : ℝ) ^ (j + 1)) ≤ ∑ j ∈ range (m + 1), (c : ℝ) ^ j := by
    rw [sum_range_succ' (fun j => (c : ℝ) ^ j) m]; simp
  rw [hEr, sum_add_distrib]
  have hlf_nn : (0 : ℝ) ≤ if leaf then (c : ℝ) ^ m else 0 := by
    cases leaf <;> [exact le_rfl; exact pow_nonneg (by linarith) m]
  have hcoef : (∑ j ∈ range m, (c : ℝ) ^ j) + (∑ j ∈ range m, (c : ℝ) ^ (j + 1)) +
      (c : ℝ) ^ m + (if leaf then (c : ℝ) ^ m else 0) ≤
      2 * ((∑ j ∈ range (m + 1), (c : ℝ) ^ j) + (if leaf then (c : ℝ) ^ m else 0)) := by
    linarith
  calc _ = (((∑ j ∈ range m, (c : ℝ) ^ j) + (∑ j ∈ range m, (c : ℝ) ^ (j + 1)) +
          (c : ℝ) ^ m + (if leaf then (c : ℝ) ^ m else 0)) * E0) / Real.sqrt B := by ring
    _ ≤ (2 * ((∑ j ∈ range (m + 1), (c : ℝ) ^ j) + (if leaf then (c : ℝ) ^ m else 0)) * E0) /
          Real.sqrt B :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hE0.le) hsB.le
    _ = _ := by ring

open Classical in
private lemma layered_bot_upper {c : ℕ} {leaf : Bool} {k m B : ℕ}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hm : 1 ≤ m) (hB : 2 ≤ B) (hkl : leaf = false ∨ k = 1)
    (hbot : 2 ≤ k + (if leaf then 1 else 0)) (hB_le : 1 / (B : ℝ) ≤ 1 / Real.sqrt B) :
    let F := LayeredBip c leaf k m B
    let jm : Fin (m + 1) := Fin.last m
    let E0 : ℝ := ((k ^ 2 * B ^ (2 * m + 1) : ℕ) : ℝ)
    (1 / 2 : ℝ) * (∑ x : Fin (c ^ jm.1 * k * B ^ (m + 1 + jm.1)),
      ∑ y ∈ F.neighborFinset (.inr (.inl ⟨jm, x⟩)),
        ∑ z ∈ (F.neighborFinset (.inr (.inl ⟨jm, x⟩))).erase y,
          (1 : ℝ) / Real.sqrt
            (((F.degree (.inr (.inl ⟨jm, x⟩)) + F.degree y - 2) *
              (F.degree (.inr (.inl ⟨jm, x⟩)) + F.degree z - 2) : ℕ) : ℝ)) ≤
    ((c : ℝ) ^ m / Real.sqrt B + (if leaf then (c : ℝ) ^ m / Real.sqrt B else 0)) * E0 := by
  intro F jm E0
  have hB1 : 1 ≤ B := by omega
  have hcr : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr (by linarith)
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨_, hdM, hdL⟩ :=
    layered_degrees (c := c) (leaf := leaf) (k := k) (m := m) (B := B) hc hk hB1
  let dDm : ℕ := (1 + c) * (k * B)
  have hdDm_pos : 0 < dDm := Nat.mul_pos (by omega) (Nat.mul_pos hk (by omega))
  have hdn_m : ∀ (x : Fin (c ^ jm.1 * k * B ^ (m + 1 + jm.1))) (y : LayeredBipVert c leaf k m B),
      y ∈ downN c leaf k m B jm x →
      dDm ≤ F.degree (.inr (.inl ⟨jm, x⟩)) + F.degree y - 2 := by
    intro x y hy
    have hm0 : jm.1 ≠ 0 := by simp only [jm, Fin.val_last]; omega
    simp only [downN, hm0, ↓reduceDIte, mem_image, mem_filter, mem_univ, true_and] at hy
    rcases hy with ⟨w, _, rfl⟩
    have hlt_m : (⟨jm.1 - 1, by omega⟩ : Fin (m + 1)).1 < m := by
      change jm.1 - 1 < m; simp only [jm, Fin.val_last]; omega
    rw [hdM, if_neg (by simp [jm]), hdM, if_pos hlt_m]
    have hm1 : (⟨jm.1 - 1, by omega⟩ : Fin (m + 1)).1 = m - 1 := rfl
    rw [hm1, show m - (m - 1) = 1 by omega, pow_one]
    dsimp only [dDm]; omega
  have hup_m : ∀ (x : Fin (c ^ jm.1 * k * B ^ (m + 1 + jm.1))) (y : LayeredBipVert c leaf k m B),
      y ∈ upN c leaf k m B jm x →
      1 ≤ F.degree (.inr (.inl ⟨jm, x⟩)) + F.degree y - 2 := by
    intro x y hy
    simp only [upN, jm, Fin.val_last, lt_self_iff_false, ↓reduceDIte] at hy
    cases leaf
    · exact (notMem_empty _ hy).elim
    · rw [mem_singleton.mp hy, hdM, if_neg (by simp [jm]), hdL]; simp only [↓reduceIte]; omega
  let Nm : ℕ := c ^ jm.1 * k * B ^ (m + 1 + jm.1)
  have hNk : (Nm : ℝ) * (k : ℝ) = (c : ℝ) ^ m * E0 := by
    dsimp only [Nm, jm, Fin.val_last, E0]; push_cast
    rw [show m + 1 + m = 2 * m + 1 by omega]; ring
  have hdDm : (B : ℝ) * (k : ℝ) ≤ (dDm : ℝ) := by
    dsimp only [dDm]; push_cast
    have : (1 : ℝ) * ((k : ℝ) * B) ≤ (1 + (c : ℝ)) * ((k : ℝ) * B) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h1 : (Nm : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) / (2 * (dDm : ℝ))) ≤
      ((c : ℝ) ^ m / Real.sqrt B) * E0 := by
    have hkle : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    have _ : (0 : ℝ) < dDm := Nat.cast_pos.mpr hdDm_pos
    calc (Nm : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) / (2 * (dDm : ℝ)))
        ≤ (Nm : ℝ) * ((k : ℝ) * (k : ℝ) / (1 * ((B : ℝ) * (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkle (by positivity))
              (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)))
            (Nat.cast_nonneg _)
      _ = ((Nm : ℝ) * (k : ℝ)) * (1 / (B : ℝ)) := by field_simp
      _ = (c : ℝ) ^ m * E0 * (1 / (B : ℝ)) := by rw [hNk]
      _ ≤ (c : ℝ) ^ m * E0 * (1 / Real.sqrt B) :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
      _ = ((c : ℝ) ^ m / Real.sqrt B) * E0 := by ring
  have h2 : (Nm : ℝ) * ((k : ℝ) * (if leaf then (1 : ℝ) else 0) / Real.sqrt ((dDm : ℝ) * 1)) ≤
      (if leaf then (c : ℝ) ^ m / Real.sqrt B else 0) * E0 := by
    rcases hkl with hlf | hk1
    · subst hlf; simp
    · cases leaf
      · simp
      · subst hk1; simp only [↓reduceIte, Nat.cast_one, mul_one] at hdDm hNk ⊢
        calc (Nm : ℝ) * (1 / Real.sqrt (dDm : ℝ))
            ≤ (Nm : ℝ) * (1 / Real.sqrt B) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left zero_le_one hsB (Real.sqrt_le_sqrt hdDm))
                (Nat.cast_nonneg _)
          _ = ((c : ℝ) ^ m / Real.sqrt B) * E0 := by rw [hNk]; ring
  calc _ = ∑ x : Fin Nm, (1 / 2 : ℝ) * ∑ y ∈ F.neighborFinset (.inr (.inl ⟨jm, x⟩)),
          ∑ z ∈ (F.neighborFinset (.inr (.inl ⟨jm, x⟩))).erase y,
            (1 : ℝ) / Real.sqrt
              (((F.degree (.inr (.inl ⟨jm, x⟩)) + F.degree y - 2) *
                (F.degree (.inr (.inl ⟨jm, x⟩)) + F.degree z - 2) : ℕ) : ℝ) := mul_sum _ _ _
    _ ≤ ∑ _x : Fin Nm,
          ((k : ℝ) * ((k - 1 : ℕ) : ℝ) / (2 * (dDm : ℝ)) + 0 +
           (k : ℝ) * (if leaf then (1 : ℝ) else 0) / Real.sqrt ((dDm : ℝ) * 1)) := by
        refine sum_le_sum fun x _ => ?_
        obtain ⟨hN, hdj, hcd, hcu⟩ := layered_mid_neighbors hc hk hB1 jm x
        simp only [jm, Fin.val_last, Nat.sub_self, pow_zero, mul_one,
          lt_self_iff_false, ↓reduceIte] at hcd hcu
        have h0 := star_split_upper F (.inr (.inl ⟨jm, x⟩)) _ _ dDm 1 hN hdj hdDm_pos Nat.one_pos
          (hdn_m x) (hup_m x)
        rw [hcd, hcu] at h0
        cases leaf <;> simpa using h0
    _ = (Nm : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) / (2 * (dDm : ℝ))) +
        (Nm : ℝ) * ((k : ℝ) * (if leaf then (1 : ℝ) else 0) / Real.sqrt ((dDm : ℝ) * 1)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ _ := by have := add_le_add h1 h2; linarith

open Classical in
private lemma layered_mid_one_upper {c : ℕ} {leaf : Bool} {k m B : ℕ}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hB : 2 ≤ B)
    (hbot : 2 ≤ k + (if leaf then 1 else 0))
    (hB_le : 1 / (B : ℝ) ≤ 1 / Real.sqrt B) (i : Fin m) :
    let F := LayeredBip c leaf k m B
    let E0 : ℝ := ((k ^ 2 * B ^ (2 * m + 1) : ℕ) : ℝ)
    (1 / 2 : ℝ) * (∑ x : Fin (c ^ i.1 * k * B ^ (m + 1 + i.1)),
      ∑ y ∈ F.neighborFinset (.inr (.inl ⟨i.castSucc, x⟩)),
        ∑ z ∈ (F.neighborFinset (.inr (.inl ⟨i.castSucc, x⟩))).erase y,
          (1 : ℝ) / Real.sqrt
            (((F.degree (.inr (.inl ⟨i.castSucc, x⟩)) + F.degree y - 2) *
              (F.degree (.inr (.inl ⟨i.castSucc, x⟩)) + F.degree z - 2) : ℕ) : ℝ)) ≤
    ((c : ℝ) / (2 * (1 + (c : ℝ))) * (c : ℝ) ^ (i.1 + 1) +
      ((c : ℝ) ^ i.1 + (c : ℝ) ^ (i.1 + 1)) / Real.sqrt B) * E0 := by
  intro F E0
  have hB1 : 1 ≤ B := by omega
  have hcr : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hE0 : 0 < E0 :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos hk) (Nat.pow_pos (by omega)))
  obtain ⟨hdT, hdM, _⟩ :=
    layered_degrees (c := c) (leaf := leaf) (k := k) (m := m) (B := B) hc hk hB1
  let j : Fin (m + 1) := i.castSucc
  have hj : j.1 < m := by simp only [j, Fin.val_castSucc]; exact i.2
  let dD : ℕ := if j.1 = 0 then k * B ^ (m + 1) else (1 + c) * (k * B ^ (m - (j.1 - 1)))
  let qj : ℕ := k * B ^ (m - j.1)
  let dU : ℕ := (1 + c) * qj
  have hqj_pos : 0 < qj := Nat.mul_pos hk (Nat.pow_pos (by omega))
  have hdD_pos : 0 < dD := by
    dsimp only [dD]; split_ifs
    · exact Nat.mul_pos hk (Nat.pow_pos (by omega))
    · exact Nat.mul_pos (by omega) (Nat.mul_pos hk (Nat.pow_pos (by omega)))
  have hdU_pos : 0 < dU := Nat.mul_pos (by omega) hqj_pos
  have hdn_ge : ∀ (x : Fin (c ^ j.1 * k * B ^ (m + 1 + j.1))) {y},
      y ∈ downN c leaf k m B j x → dD ≤ F.degree (.inr (.inl ⟨j, x⟩)) + F.degree y - 2 := by
    intro x y hy; simp only [downN] at hy
    by_cases hj0 : j.1 = 0
    · rw [dif_pos hj0] at hy; simp only [mem_image, mem_univ, true_and] at hy
      rcases hy with ⟨a, rfl⟩
      rw [hdM, if_pos hj, hdT]; simp only [dD, hj0, ↓reduceIte]
      have : 2 ≤ (1 + c) * (k * B ^ (m - 0)) :=
        Nat.mul_le_mul (by omega : 2 ≤ 1 + c) (Nat.mul_pos hk (Nat.pow_pos (by omega : 0 < B)))
      omega
    · rw [dif_neg hj0] at hy; simp only [mem_image, mem_filter, mem_univ, true_and] at hy
      rcases hy with ⟨u, _, rfl⟩
      rw [hdM, if_pos hj, hdM, if_pos (by dsimp only; omega)]
      simp only [dD, hj0, ↓reduceIte]
      have : 2 ≤ (1 + c) * qj := Nat.mul_le_mul (by omega : 2 ≤ 1 + c) hqj_pos
      dsimp only [qj] at this; omega
  have hup_ge : ∀ (x : Fin (c ^ j.1 * k * B ^ (m + 1 + j.1))) {y},
      y ∈ upN c leaf k m B j x → dU ≤ F.degree (.inr (.inl ⟨j, x⟩)) + F.degree y - 2 := by
    intro x y hy
    simp only [upN, dif_pos hj, mem_image, mem_filter, mem_univ, true_and] at hy
    rcases hy with ⟨u, _, rfl⟩
    rw [hdM, if_pos hj, hdM]; dsimp only [dU, qj]
    by_cases hj' : j.1 + 1 < m
    · rw [if_pos hj']
      have : 2 ≤ (1 + c) * (k * B ^ (m - (j.1 + 1))) :=
        Nat.mul_le_mul (by omega : 2 ≤ 1 + c) (Nat.mul_pos hk (Nat.pow_pos (by omega : 0 < B)))
      omega
    · rw [if_neg hj']; omega
  let Nj : ℕ := c ^ i.1 * k * B ^ (m + 1 + i.1)
  have hNq : (Nj : ℝ) * (qj : ℝ) = (c : ℝ) ^ i.1 * E0 := by
    simp only [Nj, qj, j, Fin.val_castSucc, E0]; push_cast
    have he : m + 1 + i.1 + (m - i.1) = 2 * m + 1 := by omega
    calc (c : ℝ) ^ i.1 * k * (B : ℝ) ^ (m + 1 + i.1) * (k * (B : ℝ) ^ (m - i.1))
        = (c : ℝ) ^ i.1 * ((k : ℝ) ^ 2 * ((B : ℝ) ^ (m + 1 + i.1) * (B : ℝ) ^ (m - i.1))) := by
          ring
      _ = _ := by rw [← pow_add, he]
  have hdD_ge : (B : ℝ) * (qj : ℝ) ≤ (dD : ℝ) := by
    simp only [dD, qj]
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceIte, Nat.sub_zero]; push_cast; rw [pow_succ]; linarith
    · simp only [hj0, ↓reduceIte]; push_cast
      rw [show m - (j.1 - 1) = (m - j.1) + 1 by omega, pow_succ]
      have hqp : (0 : ℝ) < (k : ℝ) * (B : ℝ) ^ (m - j.1) * B := by positivity
      have : (1 : ℝ) * ((k : ℝ) * (B : ℝ) ^ (m - j.1) * B) ≤
          (1 + (c : ℝ)) * ((k : ℝ) * (B : ℝ) ^ (m - j.1) * B) :=
        mul_le_mul_of_nonneg_right (by linarith) hqp.le
      linarith
  have hdU_eq : (dU : ℝ) = (1 + (c : ℝ)) * (qj : ℝ) := by dsimp only [dU]; push_cast; ring
  have hcomb := layered_mid_arith hc hB hqj_pos hdD_pos hdU_pos hE0 hNq hdD_ge hdU_eq hB_le
  calc _ = ∑ x : Fin Nj, (1 / 2 : ℝ) * ∑ y ∈ F.neighborFinset (.inr (.inl ⟨j, x⟩)),
          ∑ z ∈ (F.neighborFinset (.inr (.inl ⟨j, x⟩))).erase y,
            (1 : ℝ) / Real.sqrt
              (((F.degree (.inr (.inl ⟨j, x⟩)) + F.degree y - 2) *
                (F.degree (.inr (.inl ⟨j, x⟩)) + F.degree z - 2) : ℕ) : ℝ) := mul_sum _ _ _
    _ ≤ ∑ _x : Fin Nj,
          ((qj : ℝ) * ((qj - 1 : ℕ) : ℝ) / (2 * (dD : ℝ)) +
           ((c * qj : ℕ) : ℝ) * ((c * qj - 1 : ℕ) : ℝ) / (2 * (dU : ℝ)) +
           (qj : ℝ) * ((c * qj : ℕ) : ℝ) / Real.sqrt ((dD : ℝ) * (dU : ℝ))) := by
        refine sum_le_sum fun x _ => ?_
        obtain ⟨hN, hdj, hcd, hcu⟩ := layered_mid_neighbors hc hk hB1 j x
        rw [if_pos hj] at hcu
        have h0 := star_split_upper F (.inr (.inl ⟨j, x⟩)) _ _ dD dU hN hdj hdD_pos hdU_pos
          (fun _ hy => hdn_ge x hy) (fun _ hy => hup_ge x hy)
        simpa only [hcd, hcu, qj] using h0
    _ = (Nj : ℝ) * ((qj : ℝ) * ((qj - 1 : ℕ) : ℝ) / (2 * (dD : ℝ))) +
        (Nj : ℝ) * (((c * qj : ℕ) : ℝ) * ((c * qj - 1 : ℕ) : ℝ) / (2 * (dU : ℝ))) +
        (Nj : ℝ) * ((qj : ℝ) * ((c * qj : ℕ) : ℝ) / Real.sqrt ((dD : ℝ) * (dU : ℝ))) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ _ := by have _ := hcomb; linarith

open Classical in
/-- General closed-form Randić upper bound for `L(LayeredBip c leaf k m B)` (`1 ≤ m`, `2 ≤ B`,
`leaf = true → k = 1`): dividing by `E₀ = k² B^{2 m + 1}`, the top clique gives `< 1 / 2`, each
intermediate branching clique `1 ≤ j ≤ m` gives `< c^{j + 1} / (2 (1 + c))`, and all lower-side
cliques plus cross-layer edges give strictly less than `(2 / √B)` times `|E(F)|`. -/
private lemma layered_randic_upper {c : ℕ} {leaf : Bool} {k m B : ℕ}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hm : 1 ≤ m) (hB : 2 ≤ B) (hkl : leaf = false ∨ k = 1)
    (hbot : 2 ≤ k + (if leaf then 1 else 0)) :
    randicIndex (LayeredBip c leaf k m B).lineGraph <
      (1 / 2 + (c : ℝ) / (2 * (1 + (c : ℝ))) * (∑ j ∈ range m, (c : ℝ) ^ (j + 1))) *
        ((k ^ 2 * B ^ (2 * m + 1) : ℕ) : ℝ) +
      (2 / Real.sqrt B) * ((LayeredBip c leaf k m B).edgeFinset.card : ℝ) := by
  let F := LayeredBip c leaf k m B
  let E0 : ℝ := ((k ^ 2 * B ^ (2 * m + 1) : ℕ) : ℝ)
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr (by linarith)
  have hcr : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hE0 : 0 < E0 :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos hk) (Nat.pow_pos (by omega)))
  obtain ⟨_, _, hEcard⟩ :=
    layered_basic (c := c) (leaf := leaf) (k := k) (m := m) (B := B) hc hk (by omega)
  let w : ℕ → ℕ → ℝ := fun a b => 1 / Real.sqrt ((a * b : ℕ) : ℝ)
  have hB_le : 1 / (B : ℝ) ≤ 1 / Real.sqrt B :=
    div_le_div_of_nonneg_left zero_le_one hsB (by
      calc Real.sqrt B ≤ Real.sqrt ((B : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_left (by linarith) (by linarith))
        _ = B := Real.sqrt_sq (by linarith))
  have hR : randicIndex F.lineGraph =
      (1 / 2 : ℝ) * ∑ x : LayeredBipVert c leaf k m B, ∑ y ∈ F.neighborFinset x,
        ∑ z ∈ (F.neighborFinset x).erase y,
          w (F.degree x + F.degree y - 2) (F.degree x + F.degree z - 2) :=
    (randicIndex_eq_lift F.lineGraph).trans
      (lineGraph_star_sum F w (fun a b => by dsimp only [w]; rw [Nat.mul_comm]))
  rw [hR, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, mul_add, mul_add]
  obtain ⟨htop, hleaf0⟩ := layered_top_leaf_upper (c := c) (leaf := leaf) hc hk hm hB
  have hlayer_m := layered_bot_upper (c := c) (leaf := leaf) hc hk hm hB hkl hbot hB_le
  have hsum_lt : (∑ i : Fin m, (1 / 2 : ℝ) * ∑ x : Fin (c ^ i.1 * k * B ^ (m + 1 + i.1)),
      ∑ y ∈ F.neighborFinset (.inr (.inl ⟨i.castSucc, x⟩)),
        ∑ z ∈ (F.neighborFinset (.inr (.inl ⟨i.castSucc, x⟩))).erase y,
          w (F.degree (.inr (.inl ⟨i.castSucc, x⟩)) + F.degree y - 2)
            (F.degree (.inr (.inl ⟨i.castSucc, x⟩)) + F.degree z - 2)) ≤
      ((c : ℝ) / (2 * (1 + (c : ℝ))) * (∑ j ∈ range m, (c : ℝ) ^ (j + 1))) * E0 +
      ((∑ j ∈ range m, ((c : ℝ) ^ j + (c : ℝ) ^ (j + 1))) / Real.sqrt B) * E0 := by
    calc _ ≤ ∑ i : Fin m, (((c : ℝ) / (2 * (1 + (c : ℝ))) * (c : ℝ) ^ (i.1 + 1) +
            ((c : ℝ) ^ i.1 + (c : ℝ) ^ (i.1 + 1)) / Real.sqrt B) * E0) :=
          sum_le_sum fun i _ =>
            layered_mid_one_upper (c := c) (leaf := leaf) hc hk hB hbot hB_le i
      _ = _ := by
          rw [← sum_mul, sum_add_distrib, ← mul_sum, ← Finset.sum_div,
            Fin.sum_univ_eq_sum_range (fun j => (c : ℝ) ^ (j + 1)),
            Fin.sum_univ_eq_sum_range (fun j => (c : ℝ) ^ j + (c : ℝ) ^ (j + 1)), add_mul]
  have hEr : (F.edgeFinset.card : ℝ) =
      ((∑ j ∈ range (m + 1), (c : ℝ) ^ j) + (if leaf then (c : ℝ) ^ m else 0)) * E0 := by
    rw [hEcard]; rcases hkl with hlf | hk1
    · subst hlf; simp [E0]
    · subst hk1; cases leaf <;> simp [E0, add_mul]
  have herr_le := layered_err_bound hcr hsB hE0 hEr
  have hmid : (1 / 2 : ℝ) * (∑ j : Fin (m + 1), ∑ x : Fin (c ^ j.1 * k * B ^ (m + 1 + j.1)),
      ∑ y ∈ F.neighborFinset (.inr (.inl ⟨j, x⟩)),
        ∑ z ∈ (F.neighborFinset (.inr (.inl ⟨j, x⟩))).erase y,
          w (F.degree (.inr (.inl ⟨j, x⟩)) + F.degree y - 2)
            (F.degree (.inr (.inl ⟨j, x⟩)) + F.degree z - 2)) ≤
      ((c : ℝ) / (2 * (1 + (c : ℝ))) * (∑ j ∈ range m, (c : ℝ) ^ (j + 1))) * E0 +
      (2 / Real.sqrt B) * (F.edgeFinset.card : ℝ) := by
    rw [Fin.sum_univ_castSucc, mul_add, mul_sum]
    calc _ ≤ (((c : ℝ) / (2 * (1 + (c : ℝ))) * (∑ j ∈ range m, (c : ℝ) ^ (j + 1))) * E0 +
            ((∑ j ∈ range m, ((c : ℝ) ^ j + (c : ℝ) ^ (j + 1))) / Real.sqrt B) * E0) +
            ((c : ℝ) ^ m / Real.sqrt B + (if leaf then (c : ℝ) ^ m / Real.sqrt B else 0)) * E0 :=
          add_le_add hsum_lt hlayer_m
      _ = ((c : ℝ) / (2 * (1 + (c : ℝ))) * (∑ j ∈ range m, (c : ℝ) ^ (j + 1))) * E0 +
          (((∑ j ∈ range m, ((c : ℝ) ^ j + (c : ℝ) ^ (j + 1))) + (c : ℝ) ^ m +
            (if leaf then (c : ℝ) ^ m else 0)) / Real.sqrt B) * E0 := by
          cases leaf <;> simp <;> ring
      _ ≤ _ := add_le_add_right herr_le _
  linarith [htop, hleaf0, hmid]

open Classical in
private lemma geom_two_sum (m : ℕ) : (∑ j ∈ range m, (2 : ℕ) ^ j) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

open Classical in
private lemma geom_two_sum_real (m : ℕ) : (∑ j ∈ range m, (2 : ℝ) ^ (j + 1)) = 2 ^ (m + 1) - 2 := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, pow_succ, pow_succ]; ring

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
  obtain ⟨hconn, hbip, hE⟩ :=
    layered_basic (c := 2) (leaf := true) (k := 1) (m := m) (B := B) (by omega) le_rfl (by omega)
  have hgeom := geom_two_sum (m + 1)
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  have hE' : (BipCascade m B).edgeFinset.card = (3 * 2 ^ m - 1) * B ^ (2 * m + 1) := by
    simp only [↓reduceIte, one_pow, one_mul, mul_one] at hE
    have hcoeff : (∑ j ∈ range (m + 1), 2 ^ j) + 2 ^ m = 3 * 2 ^ m - 1 := by
      rw [pow_succ] at hgeom; omega
    rw [hE, ← add_mul, hcoeff]
  have hub := layered_randic_upper (c := 2) (leaf := true) (k := 1) (m := m) (B := B)
    (by omega) le_rfl hm hB (Or.inr rfl) (by simp)
  dsimp only [BipCascade] at hE' ⊢
  have hE_pos : (0 : ℝ) < ((BipCascade m B).edgeFinset.card : ℝ) := by
    rw [hE']; exact_mod_cast Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hB_pos : (0 : ℝ) < ((B ^ (2 * m + 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  have hden_pos : (0 : ℝ) < 3 * (2 : ℝ) ^ m - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h2m
    linarith
  have hEr : ((BipCascade m B).edgeFinset.card : ℝ) =
      (3 * (2 : ℝ) ^ m - 1) * ((B ^ (2 * m + 1) : ℕ) : ℝ) := by
    rw [hE', Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have hrat : lineGraphRatio randicIndex (BipCascade m B) <
      2 / 9 + 1 / (18 * (3 * (2 : ℝ) ^ m - 1)) + 2 / Real.sqrt B := by
    dsimp only [lineGraphRatio]
    rw [div_lt_iff₀ hE_pos]
    have hmain : (2 / 9 + 1 / (18 * (3 * (2 : ℝ) ^ m - 1))) * (3 * (2 : ℝ) ^ m - 1) =
        1 / 2 + (2 : ℝ) / (2 * (1 + 2)) * (∑ j ∈ range m, (2 : ℝ) ^ (j + 1)) := by
      rw [geom_two_sum_real, pow_succ]; field_simp; ring
    have heq : (2 / 9 + 1 / (18 * (3 * (2 : ℝ) ^ m - 1)) + 2 / Real.sqrt B) *
        ((BipCascade m B).edgeFinset.card : ℝ) =
        (1 / 2 + (2 : ℝ) / (2 * (1 + 2)) * (∑ j ∈ range m, (2 : ℝ) ^ (j + 1))) *
          ((1 ^ 2 * B ^ (2 * m + 1) : ℕ) : ℝ) +
        (2 / Real.sqrt B) * ((BipCascade m B).edgeFinset.card : ℝ) := by
      simp only [one_pow, one_mul]; rw [add_mul]
      congr 1
      rw [hEr, ← mul_assoc, hmain]
    rw [heq]; exact hub
  exact ⟨hconn, hbip, hE', hrat⟩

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
  dsimp only
  obtain ⟨hconn, hbip, hE, hrat⟩ :=
    @bipCascade_properties 2 1000000 (by norm_num) (by norm_num)
  have hsq : Real.sqrt (1000000 : ℕ) = 1000 := by
    rw [show ((1000000 : ℕ) : ℝ) = (1000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlt : lineGraphRatio randicIndex (BipCascade 2 1000000) < 23 / 100 := by
    rw [hsq] at hrat; norm_num at hrat; linarith
  have hs3 : (23 / 100 : ℝ) < Real.sqrt 3 - 3 / 2 := by
    have : (173 / 100 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 173 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact ⟨hconn, hbip, by rw [hE]; norm_num, hlt, hs3⟩

open Classical in
private lemma exists_bipCascade_lt_two_ninths_add {ε : ℝ} (hε : 0 < ε) :
    ∃ (m B : ℕ), 1 ≤ m ∧ 2 ≤ B ∧
      lineGraphRatio randicIndex (BipCascade m B) < 2 / 9 + ε := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / (9 * ε) + 1)
  let m : ℕ := m₀ + 1
  have hm1 : 1 ≤ m := by omega
  have h2m : (m : ℝ) < (2 : ℝ) ^ m := by
    have : m < 2 ^ m := Nat.lt_two_pow_self
    exact_mod_cast this
  have h32 : 1 / (9 * ε) < 3 * (2 : ℝ) ^ m - 1 := by
    have hm_gt : 1 / (9 * ε) + 1 < (m : ℝ) := by dsimp [m]; push_cast; linarith
    linarith
  have ht1 : 1 / (18 * (3 * (2 : ℝ) ^ m - 1)) < ε / 2 := by
    have hpos : 0 < 3 * (2 : ℝ) ^ m - 1 := lt_trans (by positivity) h32
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have := (div_lt_iff₀ (by positivity : 0 < 9 * ε)).mp h32
    linarith
  obtain ⟨B₀, hB₀⟩ := exists_nat_gt (16 / ε ^ 2)
  let B : ℕ := max B₀ 2
  have hB2 : 2 ≤ B := le_max_right _ _
  have hBr : 16 / ε ^ 2 < (B : ℝ) := hB₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
  have ht2 : 2 / Real.sqrt B < ε / 2 := by
    have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < B by omega))
    rw [div_lt_div_iff₀ hsB (by norm_num : (0 : ℝ) < 2)]
    have hsq : (4 : ℝ) ^ 2 < (ε * Real.sqrt B) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg B)]
      have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hBr
      linarith
    nlinarith [mul_pos hε hsB]
  obtain ⟨_, _, _, hrat⟩ := @bipCascade_properties m B hm1 hB2
  exact ⟨m, B, hm1, hB2, by linarith⟩

open Classical in
private lemma isGLB_two_ninths_of_sandwich
    (I : ∀ {W : Type} [Fintype W], SimpleGraph W → ℝ)
    (hlo : ∀ {W : Type} [Fintype W] (G : SimpleGraph W),
      modifiedRandicIndex G ≤ I G)
    (hhi : ∀ {W : Type} [Fintype W] (G : SimpleGraph W),
      I G ≤ randicIndex G) :
    IsGLB {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
      F.Connected ∧ F.IsBipartite ∧ 2 ≤ F.edgeFinset.card ∧
      r = lineGraphRatio I F} (2 / 9) ∧
    IsGLB {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
      F.Connected ∧ 2 ≤ F.edgeFinset.card ∧
      r = lineGraphRatio I F} (2 / 9) ∧
    IsGLB {r : ℝ | ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      G.Connected ∧ IsKrauszCover G ∧ 2 ≤ Fintype.card W ∧
      r = I G / (Fintype.card W : ℝ)} (2 / 9) := by
  have hlb_krausz : (2 / 9 : ℝ) ∈ lowerBounds
      {r : ℝ | ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
        G.Connected ∧ IsKrauszCover G ∧ 2 ≤ Fintype.card W ∧
        r = I G / (Fintype.card W : ℝ)} := by
    have haux : ∀ {W : Type} [Fintype W] (G : SimpleGraph W),
        G.Connected → IsKrauszCover G → 2 ≤ Fintype.card W →
        2 / 9 ≤ I G / (Fintype.card W : ℝ) := by
      intro W _ G hconn hK h2
      have : Nonempty W := hconn.nonempty
      have hdeg : ∀ v : W, 1 ≤ G.degree v := fun v => by
        obtain ⟨w, hvw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
        obtain ⟨p⟩ := hconn v w
        cases p with
        | nil => exact (hvw.symm rfl).elim
        | @cons _ u _ hadj _ => exact card_pos.mpr ⟨u,
          (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
      have hgt := (krauszCover_modifiedRandic_gt_two_ninths G hK hdeg).trans_le (hlo G)
      have hpos : (0 : ℝ) < Fintype.card W := by
        exact_mod_cast (show 0 < Fintype.card W by omega)
      exact (le_div_iff₀ hpos).mpr hgt.le
    rintro _ ⟨W, hW, G, hconn, hK, h2, rfl⟩; exact @haux W hW G hconn hK h2
  have hlb_simple : (2 / 9 : ℝ) ∈ lowerBounds
      {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
        F.Connected ∧ 2 ≤ F.edgeFinset.card ∧ r = lineGraphRatio I F} := by
    have hl2k : ∀ {V : Type} [Fintype V] (F : SimpleGraph V),
        F.Connected → 2 ≤ F.edgeFinset.card →
        lineGraphRatio I F ∈ {r : ℝ | ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
          G.Connected ∧ IsKrauszCover G ∧ 2 ≤ Fintype.card W ∧
          r = I G / (Fintype.card W : ℝ)} := fun F hc h2 =>
      ⟨F.edgeSet, inferInstance, F.lineGraph, lineGraph_connected hc (by omega),
        lineGraph_isKrauszCover F, by rw [lineGraph_card]; exact h2,
        by rw [lineGraphRatio, lineGraph_card]⟩
    rintro _ ⟨V, hV, F, hconn, h2, rfl⟩
    exact hlb_krausz (@hl2k V hV F hconn h2)
  have hlb_bip : (2 / 9 : ℝ) ∈ lowerBounds
      {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
        F.Connected ∧ F.IsBipartite ∧ 2 ≤ F.edgeFinset.card ∧ r = lineGraphRatio I F} :=
    fun _ ⟨V, hV, F, hc, _, h2, hr⟩ => hlb_simple ⟨V, hV, F, hc, h2, hr⟩
  have hub_bip : ∀ y : ℝ, (∀ r, (∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
      F.Connected ∧ F.IsBipartite ∧ 2 ≤ F.edgeFinset.card ∧ r = lineGraphRatio I F) → y ≤ r) →
      y ≤ 2 / 9 := by
    intro y hy
    by_contra hlt; push Not at hlt
    obtain ⟨m, B, hm1, hB2, hrat⟩ := exists_bipCascade_lt_two_ninths_add (sub_pos.mpr hlt)
    obtain ⟨hconn, hbip, hE, _⟩ := @bipCascade_properties m B hm1 hB2
    have h2 : 2 ≤ (BipCascade m B).edgeFinset.card := by
      rw [hE]
      have h1 : 2 ≤ 3 * 2 ^ m - 1 := by have := Nat.one_le_pow m 2 (by omega); omega
      have h2' : 1 ≤ B ^ (2 * m + 1) := Nat.one_le_pow _ B (by omega)
      simpa only [Nat.mul_one] using Nat.mul_le_mul h1 h2'
    have hle : lineGraphRatio I (BipCascade m B) ≤
        lineGraphRatio randicIndex (BipCascade m B) :=
      div_le_div_of_nonneg_right (hhi _) (Nat.cast_nonneg _)
    have hge : y ≤ lineGraphRatio I (BipCascade m B) :=
      hy _ ⟨_, inferInstance, BipCascade m B, hconn, hbip, h2, rfl⟩
    linarith
  refine ⟨⟨hlb_bip, fun y hy => hub_bip y hy⟩,
    ⟨hlb_simple, fun y hy => hub_bip y fun r ⟨V, hV, F, hc, _, h2, hr⟩ =>
      hy ⟨V, hV, F, hc, h2, hr⟩⟩,
    ⟨hlb_krausz, fun y hy => hub_bip y fun r ⟨V, hV, F, hc, _, h2, hr⟩ => by
      have hmem : ∀ {U : Type} [Fintype U] (H : SimpleGraph U),
          H.Connected → 2 ≤ H.edgeFinset.card →
          y ≤ lineGraphRatio I H := fun H hc' h2' =>
        hy ⟨H.edgeSet, inferInstance, H.lineGraph, lineGraph_connected hc' (by omega),
          lineGraph_isKrauszCover H, by rw [lineGraph_card]; exact h2',
          by rw [lineGraphRatio, lineGraph_card]⟩
      exact hr ▸ @hmem V hV F hc h2⟩⟩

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
        r = modifiedRandicIndex G / (Fintype.card W : ℝ)} (2 / 9)) :=
  ⟨isGLB_two_ninths_of_sandwich randicIndex
      (fun G => (index_chain G).1.trans (index_chain G).2.1) (fun _ => le_rfl),
   isGLB_two_ninths_of_sandwich harmonicIndex
      (fun G => (index_chain G).1) (fun G => (index_chain G).2.1),
   isGLB_two_ninths_of_sandwich modifiedRandicIndex
      (fun _ => le_rfl) (fun G => (index_chain G).1.trans (index_chain G).2.1)⟩

open Classical in
/-- Strict improvement of the upper bound in the first question of Ilic's Problem 3.6: over all
finite connected claw-free simple graphs `G` of order at least `2`,
`inf R(G) / |V(G)| ≤ 2 / 9 < √3 - 3 / 2`. -/
theorem clawFree_randicRatio_sInf_le_two_ninths :
    sInf {r : ℝ | ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      G.Connected ∧ IsClawFree G ∧ 2 ≤ Fintype.card W ∧
      r = randicIndex G / (Fintype.card W : ℝ)} ≤ 2 / 9 ∧
    (2 / 9 : ℝ) < Real.sqrt 3 - 3 / 2 := by
  let S : Set ℝ := {r : ℝ | ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
    G.Connected ∧ IsClawFree G ∧ 2 ≤ Fintype.card W ∧
    r = randicIndex G / (Fintype.card W : ℝ)}
  have hnn : ∀ {W : Type} [Fintype W] (G : SimpleGraph W),
      0 ≤ randicIndex G / (Fintype.card W : ℝ) := fun G =>
    div_nonneg (sum_nonneg fun _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)
  have hbdd : BddBelow S := ⟨0, fun _ ⟨W, hW, G, _, _, _, hr⟩ => hr ▸ @hnn W hW G⟩
  have hle : sInf S ≤ 2 / 9 := by
    by_contra hlt; push Not at hlt
    obtain ⟨m, B, hm1, hB2, hrat⟩ := exists_bipCascade_lt_two_ninths_add (sub_pos.mpr hlt)
    obtain ⟨hconn, _, hE, _⟩ := @bipCascade_properties m B hm1 hB2
    have h2 : 2 ≤ (BipCascade m B).edgeFinset.card := by
      rw [hE]
      have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      have hBp : 1 ≤ B ^ (2 * m + 1) := Nat.one_le_pow _ B (by omega)
      have h3 : 2 ≤ 3 * 2 ^ m - 1 := by omega
      exact le_trans (by omega : 2 ≤ 2 * 1) (Nat.mul_le_mul h3 hBp)
    have hmem : lineGraphRatio randicIndex (BipCascade m B) ∈ S :=
      ⟨_, inferInstance, (BipCascade m B).lineGraph, lineGraph_connected hconn (by omega),
        lineGraph_isClawFree _, by rw [lineGraph_card]; exact h2,
        by rw [lineGraphRatio, lineGraph_card]⟩
    linarith [csInf_le hbdd hmem]
  have hlt3 : (2 / 9 : ℝ) < Real.sqrt 3 - 3 / 2 :=
    lt_trans (by norm_num : (2 / 9 : ℝ) < 23 / 100) bipCascade_beats_two_level.2.2.2.2
  exact ⟨hle, hlt3⟩

end Cascades

/-! ### Section 5. Sharp `1 / 4` minimum-degree and cyclomatic dichotomies -/

section Dichotomies

open Classical in
/-- Strict star-discharging inequality for minimum degree at least `2`: with incidence charge
`φ₂(a, b) = (3 a - b) / (8 (a + b))` (summing to `1 / 4`), every star of degree `u + 1 ≥ 2` with
`1 ≤ a_0 ≤ ⋯ ≤ a_u` has strictly positive surplus. -/
private lemma star_surplus_quarter_pos {u : ℕ} (hu : 1 ≤ u) (a : Fin (u + 1) → ℕ)
    (ha : ∀ j, 1 ≤ a j) :
    0 < ∑ j : Fin (u + 1),
      ((j.1 : ℝ) / ((u + a j : ℕ) : ℝ) -
        (3 * (u : ℝ) - (a j : ℝ)) / (8 * ((u : ℝ) + (a j : ℝ)))) := by
  let m : ℕ := (u + 1) / 2
  have hmu : m ≤ u := by omega
  have hur : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have hterm : ∀ j : Fin (u + 1),
      (if j.1 < m then (2 * (j.1 : ℝ) - (u : ℝ)) / (2 * ((u : ℝ) + 1)) else 0) + 1 / 8 ≤
      (j.1 : ℝ) / ((u + a j : ℕ) : ℝ) -
        (3 * (u : ℝ) - (a j : ℝ)) / (8 * ((u : ℝ) + (a j : ℝ))) := by
    intro j
    have haj : (1 : ℝ) ≤ a j := by exact_mod_cast ha j
    have hid : (j.1 : ℝ) / ((u + a j : ℕ) : ℝ) -
        (3 * (u : ℝ) - (a j : ℝ)) / (8 * ((u : ℝ) + (a j : ℝ))) =
        (2 * (j.1 : ℝ) - (u : ℝ)) / (2 * ((u : ℝ) + (a j : ℝ))) + 1 / 8 := by
      rw [Nat.cast_add]; field_simp; ring
    rw [hid]
    by_cases hlt : j.1 < m
    · rw [if_pos hlt]
      have hneg : 2 * (j.1 : ℝ) - (u : ℝ) ≤ 0 := by
        have : 2 * j.1 ≤ u := by omega
        have : 2 * (j.1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast this
        linarith
      have hle : (2 * (j.1 : ℝ) - (u : ℝ)) / (2 * ((u : ℝ) + 1)) ≤
          (2 * (j.1 : ℝ) - (u : ℝ)) / (2 * ((u : ℝ) + (a j : ℝ))) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      linarith
    · rw [if_neg hlt]
      have hnn : 0 ≤ 2 * (j.1 : ℝ) - (u : ℝ) := by
        have : u ≤ 2 * j.1 := by omega
        have : (u : ℝ) ≤ 2 * (j.1 : ℝ) := by exact_mod_cast this
        linarith
      linarith [div_nonneg hnn (by linarith : (0 : ℝ) ≤ 2 * ((u : ℝ) + (a j : ℝ)))]
  -- Strict inequality at the last index `j = Fin.last u` (`2 u - u = u > 0`).
  have hstrict : (if (Fin.last u).1 < m then
        (2 * ((Fin.last u).1 : ℝ) - (u : ℝ)) / (2 * ((u : ℝ) + 1)) else 0) + 1 / 8 <
      ((Fin.last u).1 : ℝ) / ((u + a (Fin.last u) : ℕ) : ℝ) -
        (3 * (u : ℝ) - (a (Fin.last u) : ℝ)) / (8 * ((u : ℝ) + (a (Fin.last u) : ℝ))) := by
    have haj : (1 : ℝ) ≤ a (Fin.last u) := by exact_mod_cast ha (Fin.last u)
    simp only [Fin.val_last, show ¬ u < m by omega, ↓reduceIte, zero_add, Nat.cast_add]
    have hid : (u : ℝ) / ((u : ℝ) + (a (Fin.last u) : ℝ)) -
        (3 * (u : ℝ) - (a (Fin.last u) : ℝ)) / (8 * ((u : ℝ) + (a (Fin.last u) : ℝ))) =
        (u : ℝ) / (2 * ((u : ℝ) + (a (Fin.last u) : ℝ))) + 1 / 8 := by field_simp; ring
    rw [hid]; linarith [div_pos hur (by linarith : (0 : ℝ) < 2 * ((u : ℝ) + (a (Fin.last u) : ℝ)))]
  have hsum_nn : 0 ≤ ∑ j : Fin (u + 1),
      ((if j.1 < m then (2 * (j.1 : ℝ) - (u : ℝ)) / (2 * ((u : ℝ) + 1)) else 0) + 1 / 8) := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hrange : (∑ j : Fin (u + 1),
        if j.1 < m then (2 * (j.1 : ℝ) - (u : ℝ)) / (2 * ((u : ℝ) + 1)) else 0) =
        ∑ k ∈ range m, (2 * (k : ℝ) - (u : ℝ)) / (2 * ((u : ℝ) + 1)) := by
      rw [← sum_filter]
      refine sum_bij (fun j _ => j.1)
        (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, by have := mem_range.mp hk; omega⟩,
          mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩)
        (fun _ _ => rfl)
    have harith : (∑ k ∈ range m, (2 * (k : ℝ) - (u : ℝ))) =
        (m : ℝ) * ((m : ℝ) - 1) - (m : ℝ) * (u : ℝ) := by
      induction m with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
    have heq : (∑ k ∈ range m, (2 * (k : ℝ) - (u : ℝ)) / (2 * ((u : ℝ) + 1))) +
        ((u + 1 : ℕ) : ℝ) * (1 / 8) =
        (2 * (m : ℝ) - ((u : ℝ) + 1)) ^ 2 / (8 * ((u : ℝ) + 1)) := by
      rw [← Finset.sum_div, harith, Nat.cast_add, Nat.cast_one]; field_simp; ring
    rw [hrange, heq]
    exact div_nonneg (sq_nonneg _) (by linarith)
  exact lt_of_le_of_lt hsum_nn
    (sum_lt_sum (fun j _ => hterm j) ⟨Fin.last u, mem_univ _, hstrict⟩)

open Classical in
/-- Positive half of the sharp minimum-degree dichotomy: for every finite simple graph `F` with at
least one edge and minimum degree at least `2` (no connectedness required),
`|E(F)| / 4 < R'(L(F)) ≤ H(L(F)) ≤ R(L(F))`. -/
theorem minDeg_two_lineGraph_modifiedRandic_gt_quarter {V : Type*} [Fintype V]
    (F : SimpleGraph V) (he : 1 ≤ F.edgeFinset.card) (hdeg : ∀ v : V, 2 ≤ F.degree v) :
    (F.edgeFinset.card : ℝ) / 4 < modifiedRandicIndex F.lineGraph := by
  let uFn : V → ℕ := fun v => F.degree v - 1
  have hu1 : ∀ v : V, 1 ≤ uFn v := fun v => by have := hdeg v; dsimp [uFn]; omega
  let phi4 : ℕ → ℕ → ℝ := fun a b => (3 * (a : ℝ) - (b : ℝ)) / (8 * ((a : ℝ) + (b : ℝ)))
  have hphi_sum : (∑ x : V, ∑ y ∈ F.neighborFinset x, phi4 (uFn x) (uFn y)) =
      (F.edgeFinset.card : ℝ) / 4 := by
    have hadd : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → phi4 a b + phi4 b a = 1 / 4 := by
      intro a b ha hb
      have : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by
        exact_mod_cast (show 0 < a + b by omega)
      dsimp only [phi4]; field_simp; ring
    have hord := ordered_edge_sum F (fun da db => phi4 (da - 1) (db - 1) + phi4 (db - 1) (da - 1))
      (fun _ _ => add_comm _ _)
    have hsym : (∑ x : V, ∑ y ∈ F.neighborFinset x, phi4 (uFn y) (uFn x)) =
        ∑ x : V, ∑ y ∈ F.neighborFinset x, phi4 (uFn x) (uFn y) := by
      have hf : ∀ x : V, (∑ y ∈ F.neighborFinset x, phi4 (uFn y) (uFn x)) =
          ∑ y : V, if F.Adj x y then phi4 (uFn y) (uFn x) else 0 := fun x => by
        rw [← sum_filter]; exact sum_congr (by ext y; simp) fun _ _ => rfl
      have hg : ∀ y : V, (∑ x : V, if F.Adj x y then phi4 (uFn y) (uFn x) else 0) =
          ∑ x ∈ F.neighborFinset y, phi4 (uFn y) (uFn x) := fun y => by
        rw [← sum_filter]; exact sum_congr (by ext x; simp [F.adj_comm]) fun _ _ => rfl
      simp_rw [hf]; rw [sum_comm]; simp_rw [hg]
    have hlhs : (∑ e ∈ F.edgeFinset, Sym2.lift
        ⟨fun x y => phi4 (F.degree x - 1) (F.degree y - 1) +
          phi4 (F.degree y - 1) (F.degree x - 1), fun _ _ => add_comm _ _⟩ e) =
        (F.edgeFinset.card : ℝ) / 4 := by
      calc _ = ∑ _e ∈ F.edgeFinset, (1 / 4 : ℝ) := by
            refine sum_congr rfl fun e _ => ?_
            rcases e with ⟨x, y⟩
            exact hadd _ _ (hu1 x) (hu1 y)
        _ = (F.edgeFinset.card : ℝ) / 4 := by rw [sum_const, nsmul_eq_mul]; ring
    rw [hlhs] at hord
    simp_rw [sum_add_distrib] at hord
    change _ = (1 / 2 : ℝ) * ((∑ x : V, ∑ y ∈ F.neighborFinset x, phi4 (uFn x) (uFn y)) +
      (∑ x : V, ∑ y ∈ F.neighborFinset x, phi4 (uFn y) (uFn x))) at hord
    rw [hsym] at hord; linarith
  have hstar_pos : ∀ x : V, 0 < (1 / 2 : ℝ) * (∑ y ∈ F.neighborFinset x,
      ∑ z ∈ (F.neighborFinset x).erase y,
        (1 : ℝ) / ((max (F.degree x + F.degree y - 2) (F.degree x + F.degree z - 2) : ℕ) : ℝ)) -
      ∑ y ∈ F.neighborFinset x, phi4 (uFn x) (uFn y) := by
    intro x
    let u := uFn x
    let a : F.neighborFinset x → ℕ := fun y => uFn y.1
    have hcf : Fintype.card (F.neighborFinset x) = u + 1 := by
      rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree]
      have := hdeg x; dsimp [u, uFn]; omega
    obtain ⟨f, _, hsort⟩ := sorted_clique_modifiedRandic u a
      (fun y => by have := hu1 y.1; dsimp [a]; omega)
    let f' : Fin (u + 1) ≃ F.neighborFinset x := (finCongr hcf.symm).trans f
    have hdeg_add : ∀ y : F.neighborFinset x, F.degree x + F.degree y.1 - 2 = u + a y := by
      intro y; have := hdeg x; have := hdeg y.1; dsimp [u, a, uFn]; omega
    have h1 : (∑ y ∈ F.neighborFinset x, ∑ z ∈ (F.neighborFinset x).erase y,
        (1 : ℝ) / ((max (F.degree x + F.degree y - 2) (F.degree x + F.degree z - 2) : ℕ) : ℝ)) =
        ∑ y : F.neighborFinset x, ∑ z ∈ univ.erase y,
          (1 : ℝ) / ((max (u + a y) (u + a z) : ℕ) : ℝ) := by
      rw [← sum_attach (F.neighborFinset x)]
      refine sum_congr rfl fun y _ => ?_
      rw [hdeg_add y]
      refine sum_bij (fun z hz => ⟨z, mem_of_mem_erase hz⟩)
        (fun z hz => mem_erase.mpr ⟨fun h => (mem_erase.mp hz).1 (congrArg Subtype.val h),
          mem_univ _⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun z hz => ⟨z.1, mem_erase.mpr ⟨fun h => (mem_erase.mp hz).1 (Subtype.ext h),
          z.2⟩, rfl⟩)
        (fun z hz => by rw [hdeg_add ⟨z, mem_of_mem_erase hz⟩])
    have h2 : (∑ y ∈ F.neighborFinset x, phi4 (uFn x) (uFn y)) =
        ∑ j : Fin (u + 1), phi4 u (a (f' j)) := by
      rw [← sum_attach (F.neighborFinset x)]
      exact (Fintype.sum_equiv f' _ _ fun _ => rfl).symm
    have h3 : (∑ q : Fin (Fintype.card (F.neighborFinset x)),
        (q.1 : ℝ) / ((u + a (f q) : ℕ) : ℝ)) =
        ∑ j : Fin (u + 1), (j.1 : ℝ) / ((u + a (f' j) : ℕ) : ℝ) :=
      Fintype.sum_equiv (finCongr hcf) _ _ fun _ => rfl
    have h1' : (1 / 2 : ℝ) * (∑ y ∈ F.neighborFinset x, ∑ z ∈ (F.neighborFinset x).erase y,
            (1 : ℝ) / ((max (F.degree x + F.degree y - 2)
              (F.degree x + F.degree z - 2) : ℕ) : ℝ)) =
            ∑ q : Fin (Fintype.card (F.neighborFinset x)), (q.1 : ℝ) / ((u + a (f q) : ℕ) : ℝ) :=
      (congrArg ((1 / 2 : ℝ) * ·) h1).trans hsort
    rw [h1', h3, h2, ← sum_sub_distrib]
    exact star_surplus_quarter_pos (hu1 x) (a ∘ f') (fun j => hu1 (f' j).1)
  obtain ⟨e₀, he₀⟩ := card_pos.mp (by omega : 0 < F.edgeFinset.card)
  rcases e₀ with ⟨x₀, _⟩
  have hRp : modifiedRandicIndex F.lineGraph =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ F.neighborFinset x, ∑ z ∈ (F.neighborFinset x).erase y,
        (1 : ℝ) / ((max (F.degree x + F.degree y - 2) (F.degree x + F.degree z - 2) : ℕ) : ℝ) :=
    (modifiedRandicIndex_eq_lift F.lineGraph).trans
        (lineGraph_star_sum F (fun a b => 1 / ((max a b : ℕ) : ℝ))
          (fun a b => by rw [Nat.max_comm]))
  have hdiff : modifiedRandicIndex F.lineGraph - (F.edgeFinset.card : ℝ) / 4 =
      ∑ x : V, ((1 / 2 : ℝ) * (∑ y ∈ F.neighborFinset x, ∑ z ∈ (F.neighborFinset x).erase y,
        (1 : ℝ) / ((max (F.degree x + F.degree y - 2) (F.degree x + F.degree z - 2) : ℕ) : ℝ)) -
        ∑ y ∈ F.neighborFinset x, phi4 (uFn x) (uFn y)) := by
    rw [sum_sub_distrib, ← mul_sum, ← hRp, hphi_sum]
  have hpos : 0 < modifiedRandicIndex F.lineGraph - (F.edgeFinset.card : ℝ) / 4 := by
    rw [hdiff]
    exact sum_pos' (fun x _ => (hstar_pos x).le) ⟨x₀, mem_univ x₀, hstar_pos x₀⟩
  linarith

open Classical in
private lemma minDegCascade_properties {k m B : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hB : 2 ≤ B) :
    (MinDegCascade k m B).Connected ∧
    (MinDegCascade k m B).IsBipartite ∧
    (∀ v, k ≤ (MinDegCascade k m B).degree v) ∧
    2 ≤ (MinDegCascade k m B).edgeFinset.card ∧
    lineGraphRatio randicIndex (MinDegCascade k m B) <
      1 / 4 + 1 / (4 * ((m : ℝ) + 1)) + 2 / Real.sqrt B := by
  obtain ⟨hconn, hbip, hE⟩ := layered_basic (c := 1) (leaf := false) (k := k) (m := m) (B := B)
    le_rfl (by omega) (by omega)
  obtain ⟨hdT, hdM, hdL⟩ := layered_degrees (c := 1) (leaf := false) (k := k) (m := m) (B := B)
    le_rfl (by omega) (by omega)
  have hdeg : ∀ v, k ≤ (MinDegCascade k m B).degree v := by
    rintro (a | (⟨j, x⟩ | z))
    · dsimp only [MinDegCascade]; rw [hdT]
      exact Nat.le_mul_of_pos_right k (Nat.pow_pos (by omega))
    · dsimp only [MinDegCascade]; rw [hdM]; split_ifs with hj
      · have hBp : 1 ≤ B ^ (m - j.1) := Nat.one_le_pow _ B (by omega)
        have hkB : k ≤ k * B ^ (m - j.1) := Nat.le_mul_of_pos_right k (by omega)
        omega
      · exact Nat.le_succ k
      · exact Nat.le_refl k
    · exact Fin.elim0 z
  have hE' : (MinDegCascade k m B).edgeFinset.card = (m + 1) * (k ^ 2 * B ^ (2 * m + 1)) := by
    simpa using hE
  have hE2 : 2 ≤ (MinDegCascade k m B).edgeFinset.card := by
    rw [hE']
    have : 1 ≤ k ^ 2 * B ^ (2 * m + 1) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    nlinarith
  have hub := layered_randic_upper (c := 1) (leaf := false) (k := k) (m := m) (B := B)
    le_rfl (by omega) hm hB (Or.inl rfl) (by simp; omega)
  have hE_pos : (0 : ℝ) < ((MinDegCascade k m B).edgeFinset.card : ℝ) := by
    exact_mod_cast (show 0 < (MinDegCascade k m B).edgeFinset.card by omega)
  have hrat : lineGraphRatio randicIndex (MinDegCascade k m B) <
      1 / 4 + 1 / (4 * ((m : ℝ) + 1)) + 2 / Real.sqrt B := by
    dsimp only [lineGraphRatio]
    rw [div_lt_iff₀ hE_pos]
    have heq : (1 / 4 + 1 / (4 * ((m : ℝ) + 1)) + 2 / Real.sqrt B) *
        ((MinDegCascade k m B).edgeFinset.card : ℝ) =
        (1 / 2 + (1 : ℝ) / (2 * (1 + 1)) * (∑ j ∈ range m, (1 : ℝ) ^ (j + 1))) *
          ((k ^ 2 * B ^ (2 * m + 1) : ℕ) : ℝ) +
        (2 / Real.sqrt B) * ((MinDegCascade k m B).edgeFinset.card : ℝ) := by
      rw [add_mul]; congr 1
      rw [hE', Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc]
      congr 1; simp; field_simp; ring
    rw [heq]; simpa only [MinDegCascade, Nat.cast_one] using hub
  exact ⟨hconn, hbip, hdeg, hE2, hrat⟩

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
  have hgen : ∀ (I : ∀ {W : Type} [Fintype W], SimpleGraph W → ℝ),
      (∀ {W : Type} [Fintype W] (G : SimpleGraph W), modifiedRandicIndex G ≤ I G) →
      (∀ {W : Type} [Fintype W] (G : SimpleGraph W), I G ≤ randicIndex G) →
      IsGLB {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
        F.Connected ∧ F.IsBipartite ∧ (∀ v, k ≤ F.degree v) ∧ 2 ≤ F.edgeFinset.card ∧
        r = lineGraphRatio I F} (1 / 4) := by
    intro I hlo hhi
    refine ⟨?_, ?_⟩
    · have haux : ∀ {V : Type} [Fintype V] (F : SimpleGraph V),
          (∀ v, k ≤ F.degree v) → 2 ≤ F.edgeFinset.card → 1 / 4 ≤ lineGraphRatio I F := by
        intro V _ F hdeg hE
        have hgt := (minDeg_two_lineGraph_modifiedRandic_gt_quarter F (by omega)
          fun v => hk.trans (hdeg v)).trans_le (hlo F.lineGraph)
        have hpos : (0 : ℝ) < F.edgeFinset.card := by
          exact_mod_cast (show 0 < F.edgeFinset.card by omega)
        dsimp only [lineGraphRatio]; rw [le_div_iff₀ hpos]; linarith
      rintro _ ⟨V, hV, F, _, _, hdeg, hE, rfl⟩
      exact @haux V hV F hdeg hE
    · intro y hy
      by_contra hlt; push Not at hlt
      set ε := y - 1 / 4
      have hε : 0 < ε := sub_pos.mpr hlt
      obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / (2 * ε))
      let m := max m₀ 1
      have hm1 : 1 ≤ m := le_max_right _ _
      have hmr : 1 / (2 * ε) < (m : ℝ) + 1 := by
        have : (m₀ : ℝ) ≤ m := Nat.cast_le.mpr (le_max_left _ _)
        linarith
      have ht1 : 1 / (4 * ((m : ℝ) + 1)) < ε / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        have := (div_lt_iff₀ (by positivity : 0 < 2 * ε)).mp hmr
        linarith
      obtain ⟨B₀, hB₀⟩ := exists_nat_gt (16 / ε ^ 2)
      let B := max B₀ 2
      have hB2 : 2 ≤ B := le_max_right _ _
      have hBr : 16 / ε ^ 2 < (B : ℝ) := hB₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
      have ht2 : 2 / Real.sqrt B < ε / 2 := by
        have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < B by omega))
        rw [div_lt_div_iff₀ hsB (by norm_num : (0 : ℝ) < 2)]
        have : (4 : ℝ) ^ 2 < (ε * Real.sqrt B) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg B)]
          have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hBr
          linarith
        nlinarith [mul_pos hε hsB]
      obtain ⟨hc, hb, hd, hE2, hrat⟩ := minDegCascade_properties hk hm1 hB2
      have hge := hy ⟨_, inferInstance, MinDegCascade k m B, hc, hb, hd, hE2, rfl⟩
      have hle : lineGraphRatio I (MinDegCascade k m B) ≤
          lineGraphRatio randicIndex (MinDegCascade k m B) :=
        div_le_div_of_nonneg_right (hhi _) (Nat.cast_nonneg _)
      dsimp only [ε] at ht1 ht2; linarith
  exact ⟨hgen randicIndex (fun G => (index_chain G).1.trans (index_chain G).2.1) (fun _ => le_rfl),
    hgen harmonicIndex (fun G => (index_chain G).1) (fun G => (index_chain G).2.1),
    hgen modifiedRandicIndex (fun _ => le_rfl)
      (fun G => (index_chain G).1.trans (index_chain G).2.1)⟩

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
private lemma pathFour_neighbors :
    PathFour.neighborFinset 0 = {1} ∧
    PathFour.neighborFinset 1 = {0, 2} ∧
    PathFour.neighborFinset 2 = {1, 3} ∧
    PathFour.neighborFinset 3 = {2} := by
  have hadj : ∀ i j : Fin 4, PathFour.Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
    intro i j
    simp only [PathFour, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    ext j
    simp only [SimpleGraph.mem_neighborFinset, hadj, mem_insert, mem_singleton, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
    omega)

open Classical in
private noncomputable def tau4 (a b : ℕ) : ℝ :=
  if a = 0 then -(1 / 4)
  else if b = 0 then 1 / 4
  else ((a : ℝ) - (b : ℝ)) / (2 * ((a : ℝ) + (b : ℝ)))

open Classical in
private lemma tau4_antisymm {a b : ℕ} (h : a ≠ 0 ∨ b ≠ 0) : tau4 a b + tau4 b a = 0 := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := h.resolve_left (not_not.mpr ha)
    simp [tau4, ha, hb]
  · by_cases hb : b = 0
    · simp [tau4, ha, hb]
    · simp only [tau4, ha, hb, ↓reduceIte]
      have : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by positivity
      field_simp; ring

open Classical in
private lemma star_surplus_vertex_quarter {u : ℕ} (hu : 1 ≤ u) (a : Fin (u + 1) → ℕ)
    (hmono : Monotone a) :
    let S := (∑ j : Fin (u + 1), ((j.1 : ℝ) / ((u + a j : ℕ) : ℝ) - tau4 u (a j))) - 1 / 4
    0 ≤ S ∧ (S = 0 → u = 1 ∧ a 0 = 0 ∧ 1 ≤ a 1) := by
  have hu0 : u ≠ 0 := by omega
  have hur : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have hge1 : ∀ b : Fin (u + 1) → ℕ, (∀ j, 1 ≤ b j) →
      0 < (∑ j : Fin (u + 1), ((j.1 : ℝ) / ((u + b j : ℕ) : ℝ) - tau4 u (b j))) - 1 / 4 := by
    intro b hb
    have hterm : ∀ j : Fin (u + 1),
        1 / 2 - ((u : ℝ) - (j.1 : ℝ)) / ((u : ℝ) + 1) ≤
        (j.1 : ℝ) / ((u + b j : ℕ) : ℝ) - tau4 u (b j) := by
      intro j
      have hbj0 : b j ≠ 0 := by have := hb j; omega
      have hbj1 : (1 : ℝ) ≤ b j := by exact_mod_cast hb j
      have hju : (j.1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show j.1 ≤ u by omega)
      have hid : (j.1 : ℝ) / ((u + b j : ℕ) : ℝ) - tau4 u (b j) =
          1 / 2 - ((u : ℝ) - (j.1 : ℝ)) / ((u : ℝ) + (b j : ℝ)) := by
        simp only [tau4, hu0, hbj0, ↓reduceIte, Nat.cast_add]; field_simp; ring
      rw [hid]
      have hle : ((u : ℝ) - (j.1 : ℝ)) / ((u : ℝ) + (b j : ℝ)) ≤
          ((u : ℝ) - (j.1 : ℝ)) / ((u : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      linarith
    have hsum : (∑ j : Fin (u + 1), (1 / 2 - ((u : ℝ) - (j.1 : ℝ)) / ((u : ℝ) + 1))) - 1 / 4 =
        1 / 4 := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div,
        Fin.sum_univ_eq_sum_range (fun k => (u : ℝ) - (k : ℝ))]
      have har : ∀ n : ℕ, (∑ k ∈ range n, ((u : ℝ) - (k : ℝ))) =
          (n : ℝ) * (u : ℝ) - (n : ℝ) * ((n : ℝ) - 1) / 2 := fun n => by
        induction n with
        | zero => simp
        | succ t ih => rw [sum_range_succ, ih]; push_cast; ring
      rw [har (u + 1)]; push_cast; field_simp; ring
    have hle := sub_le_sub_right
      (sum_le_sum (s := (univ : Finset (Fin (u + 1)))) fun j _ => hterm j) (1 / 4 : ℝ)
    linarith
  have hstep0 : ∀ j : Fin (u + 1), (3 ≤ u ∨ 1 ≤ j.1) →
      (j.1 : ℝ) / ((u + 1 : ℕ) : ℝ) - tau4 u 1 ≤ (j.1 : ℝ) / ((u + 0 : ℕ) : ℝ) - tau4 u 0 := by
    intro j hj
    simp only [tau4, hu0, one_ne_zero, ↓reduceIte, add_zero, Nat.cast_add, Nat.cast_one]
    have hdiff : ((j.1 : ℝ) / (u : ℝ) - 1 / 4) -
        ((j.1 : ℝ) / ((u : ℝ) + 1) - ((u : ℝ) - 1) / (2 * ((u : ℝ) + 1))) =
        (4 * (j.1 : ℝ) + (u : ℝ) * ((u : ℝ) - 3)) / (4 * (u : ℝ) * ((u : ℝ) + 1)) := by
      field_simp; ring
    have hnum : 0 ≤ 4 * (j.1 : ℝ) + (u : ℝ) * ((u : ℝ) - 3) := by
      rcases hj with h3 | hj1
      · have : (3 : ℝ) ≤ u := by exact_mod_cast h3
        nlinarith [Nat.cast_nonneg (α := ℝ) j.1]
      · have : (1 : ℝ) ≤ j.1 := by exact_mod_cast hj1
        nlinarith [sq_nonneg ((u : ℝ) - 3 / 2)]
    linarith [div_nonneg hnum (by positivity : (0 : ℝ) ≤ 4 * (u : ℝ) * ((u : ℝ) + 1))]
  dsimp only
  by_cases hu1 : u = 1
  · subst hu1
    by_cases h0 : a 0 = 0
    · by_cases h1 : a 1 = 0
      · have hpos : 0 < (∑ j : Fin 2, ((j.1 : ℝ) / ((1 + a j : ℕ) : ℝ) - tau4 1 (a j))) -
            1 / 4 := by
          rw [Fin.sum_univ_two]; simp [tau4, h0, h1]; norm_num
        exact ⟨hpos.le, fun he => (hpos.ne' he).elim⟩
      · have heq : (∑ j : Fin 2, ((j.1 : ℝ) / ((1 + a j : ℕ) : ℝ) - tau4 1 (a j))) - 1 / 4 = 0 := by
          have : (0 : ℝ) < a 1 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h1)
          rw [Fin.sum_univ_two]
          simp only [tau4, one_ne_zero, h0, h1, ↓reduceIte, Fin.val_zero, Fin.val_one,
            Nat.cast_zero, zero_div, zero_sub, Nat.cast_add, Nat.cast_one]
          field_simp; ring
        exact ⟨heq.ge, fun _ => ⟨rfl, h0, Nat.pos_of_ne_zero h1⟩⟩
    · have hpos := hge1 a fun j => (Nat.pos_of_ne_zero h0).trans_le (hmono (Fin.zero_le j))
      exact ⟨hpos.le, fun he => (hpos.ne' he).elim⟩
  · by_cases hu2 : u = 2
    · subst hu2
      have hpos : 0 < (∑ j : Fin 3, ((j.1 : ℝ) / ((2 + a j : ℕ) : ℝ) - tau4 2 (a j))) - 1 / 4 := by
        by_cases h0 : a 0 = 0
        · rw [Fin.sum_univ_three]
          have ht : ∀ (j : Fin 3), 1 ≤ j.1 →
              1 / 2 - (2 - (j.1 : ℝ)) / 3 ≤
              (j.1 : ℝ) / ((2 + a j : ℕ) : ℝ) - tau4 2 (a j) := by
            intro j hj
            by_cases haz : a j = 0
            · have hs := hstep0 j (Or.inr hj)
              rw [haz]; refine le_trans ?_ hs
              simp only [tau4, (by norm_num : (2 : ℕ) ≠ 0), one_ne_zero, ↓reduceIte]
              push_cast; linarith
            · have ha1 : (1 : ℝ) ≤ a j := by exact_mod_cast Nat.pos_of_ne_zero haz
              have hju : (j.1 : ℝ) ≤ 2 := by exact_mod_cast (show j.1 ≤ 2 by omega)
              have hid : (j.1 : ℝ) / ((2 + a j : ℕ) : ℝ) - tau4 2 (a j) =
                  1 / 2 - (2 - (j.1 : ℝ)) / (2 + (a j : ℝ)) := by
                simp only [tau4, (by norm_num : (2 : ℕ) ≠ 0), haz, ↓reduceIte, Nat.cast_add,
                  Nat.cast_ofNat]
                field_simp; ring
              rw [hid]
              have hle : (2 - (j.1 : ℝ)) / (2 + (a j : ℝ)) ≤ (2 - (j.1 : ℝ)) / 3 :=
                div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
              linarith
          have h1 := ht 1 (by norm_num)
          have h2 := ht 2 (by norm_num)
          have h0v : ((0 : ℝ) / ((2 + a 0 : ℕ) : ℝ) - tau4 2 (a 0)) = -(1 / 4) := by
            simp [tau4, h0]
          simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one, Fin.val_two,
            Nat.cast_ofNat] at h0v h1 h2 ⊢
          linarith
        · exact hge1 a fun j => (Nat.pos_of_ne_zero h0).trans_le (hmono (Fin.zero_le j))
      exact ⟨hpos.le, fun he => (hpos.ne' he).elim⟩
    · have hu3 : 3 ≤ u := by omega
      let b : Fin (u + 1) → ℕ := fun j => max (a j) 1
      have hle : (∑ j : Fin (u + 1), ((j.1 : ℝ) / ((u + b j : ℕ) : ℝ) - tau4 u (b j))) ≤
          ∑ j : Fin (u + 1), ((j.1 : ℝ) / ((u + a j : ℕ) : ℝ) - tau4 u (a j)) := by
        refine sum_le_sum fun j _ => ?_
        by_cases hj : a j = 0
        · simp only [b, hj, zero_le, max_eq_right]; exact hstep0 j (Or.inl hu3)
        · simp only [b, max_eq_left (Nat.one_le_iff_ne_zero.mpr hj), le_rfl]
      have hpos : 0 < (∑ j : Fin (u + 1), ((j.1 : ℝ) / ((u + a j : ℕ) : ℝ) - tau4 u (a j))) -
          1 / 4 := lt_of_lt_of_le (hge1 b fun j => le_max_right _ _) (sub_le_sub_right hle _)
      exact ⟨hpos.le, fun he => (hpos.ne' he).elim⟩

open Classical in
/-- Sharp vertex-order lower bound (Zou–Zhong; strengthening Zhang–Wu and Wang–Wu–Wang): for every
finite connected simple graph `F` with at least two edges, `|V(F)| / 4 ≤ R'(L(F))`, with equality
if and only if `F` is isomorphic to `P_4`. -/
theorem lineGraph_modifiedRandic_ge_vertex_quarter {V : Type*} [Fintype V] (F : SimpleGraph V)
    (hconn : F.Connected) (he : 2 ≤ F.edgeFinset.card) :
    (Fintype.card V : ℝ) / 4 ≤ modifiedRandicIndex F.lineGraph ∧
    (modifiedRandicIndex F.lineGraph = (Fintype.card V : ℝ) / 4 ↔ Nonempty (F ≃g PathFour)) := by
  have hcard3 : 3 ≤ Fintype.card V := by
    by_contra hlt
    have hle : F.edgeFinset.card ≤ (Fintype.card V).choose 2 := by
      calc F.edgeFinset.card ≤ (⊤ : SimpleGraph V).edgeFinset.card :=
            card_le_card (SimpleGraph.edgeFinset_mono le_top)
        _ = (Fintype.card V).choose 2 := SimpleGraph.card_edgeFinset_top_eq_card_choose_two
    have hcases : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2 := by omega
    rcases hcases with h | h | h
    · rw [h] at hle; change F.edgeFinset.card ≤ 0 at hle; omega
    · rw [h] at hle; change F.edgeFinset.card ≤ 0 at hle; omega
    · rw [h] at hle; change F.edgeFinset.card ≤ 1 at hle; omega
  have hdeg1 : ∀ v : V, 1 ≤ F.degree v := fun v => by
    have : Nonempty V := hconn.nonempty
    obtain ⟨w, hvw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact (hvw.symm rfl).elim
    | @cons _ u _ hadj _ => exact card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
  let uFn : V → ℕ := fun v => F.degree v - 1
  have hedge_nz : ∀ ⦃x y : V⦄, F.Adj x y → uFn x ≠ 0 ∨ uFn y ≠ 0 := by
    intro x y hxy
    by_contra h; push Not at h
    have hdx : F.degree x = 1 := by have := hdeg1 x; dsimp [uFn] at h; omega
    have hdy : F.degree y = 1 := by have := hdeg1 y; dsimp [uFn] at h; omega
    have hNx : F.neighborFinset x = {y} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr
        ((SimpleGraph.mem_neighborFinset _ _ _).mpr hxy))
        (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdx, card_singleton])).symm
    have hNy : F.neighborFinset y = {x} :=
      (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr hxy.symm))
        (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdy, card_singleton])).symm
    have hsub : (univ : Finset V) ⊆ {x, y} := by
      intro z _
      obtain ⟨p⟩ := hconn x z
      have hwalk : ∀ {a b : V}, F.Walk a b → a ∈ ({x, y} : Finset V) →
          b ∈ ({x, y} : Finset V) := by
        intro a b q; induction q with
        | nil => exact id
        | @cons a c b hac _ ih =>
          intro ha; apply ih
          simp only [mem_insert, mem_singleton] at ha ⊢
          rcases ha with rfl | rfl
          · exact Or.inr (mem_singleton.mp (hNx ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hac))
          · exact Or.inl (mem_singleton.mp (hNy ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hac))
      exact hwalk p (by simp)
    have := (card_le_card hsub).trans (card_insert_le x {y})
    simp only [card_univ, card_singleton] at this; omega
  have htau_zero : (∑ x : V, ∑ y ∈ F.neighborFinset x, tau4 (uFn x) (uFn y)) = 0 := by
    have hsym : (∑ x : V, ∑ y ∈ F.neighborFinset x, tau4 (uFn y) (uFn x)) =
        ∑ x : V, ∑ y ∈ F.neighborFinset x, tau4 (uFn x) (uFn y) := by
      have hf : ∀ x : V, (∑ y ∈ F.neighborFinset x, tau4 (uFn y) (uFn x)) =
          ∑ y : V, if F.Adj x y then tau4 (uFn y) (uFn x) else 0 := fun x => by
        rw [← sum_filter]; exact sum_congr (by ext y; simp) fun _ _ => rfl
      have hg : ∀ y : V, (∑ x : V, if F.Adj x y then tau4 (uFn y) (uFn x) else 0) =
          ∑ x ∈ F.neighborFinset y, tau4 (uFn y) (uFn x) := fun y => by
        rw [← sum_filter]; exact sum_congr (by ext x; simp [F.adj_comm]) fun _ _ => rfl
      simp_rw [hf]; rw [sum_comm]; simp_rw [hg]
    have hsum2 : (∑ x : V, ∑ y ∈ F.neighborFinset x,
        (tau4 (uFn x) (uFn y) + tau4 (uFn y) (uFn x))) = 0 :=
      sum_eq_zero fun x _ => sum_eq_zero fun y hy =>
        tau4_antisymm (hedge_nz ((SimpleGraph.mem_neighborFinset _ _ _).mp hy))
    simp_rw [sum_add_distrib] at hsum2
    linarith
  let vSurp : V → ℝ := fun x =>
    (1 / 2 : ℝ) * (∑ y ∈ F.neighborFinset x, ∑ z ∈ (F.neighborFinset x).erase y,
      (1 : ℝ) / ((max (F.degree x + F.degree y - 2) (F.degree x + F.degree z - 2) : ℕ) : ℝ)) -
    (∑ y ∈ F.neighborFinset x, tau4 (uFn x) (uFn y)) - 1 / 4
  have hdecomp : modifiedRandicIndex F.lineGraph - (Fintype.card V : ℝ) / 4 = ∑ x : V, vSurp x := by
    have hRp : modifiedRandicIndex F.lineGraph =
        (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ F.neighborFinset x, ∑ z ∈ (F.neighborFinset x).erase y,
          (1 : ℝ) / ((max (F.degree x + F.degree y - 2) (F.degree x + F.degree z - 2) : ℕ) : ℝ) :=
      (modifiedRandicIndex_eq_lift F.lineGraph).trans
        (lineGraph_star_sum F (fun a b => 1 / ((max a b : ℕ) : ℝ))
          (fun a b => by rw [Nat.max_comm]))
    simp only [vSurp, sum_sub_distrib, ← mul_sum, ← hRp, htau_zero, sub_zero, sum_const,
      card_univ, nsmul_eq_mul]
    ring
  have hvSurp : ∀ x : V, 0 ≤ vSurp x ∧
      (vSurp x = 0 → F.degree x = 1 ∨
        (F.degree x = 2 ∧ ∃ y z, F.Adj x y ∧ F.Adj x z ∧ y ≠ z ∧
          F.degree y = 1 ∧ 2 ≤ F.degree z)) := by
    intro x
    by_cases hu0 : uFn x = 0
    · have hdx : F.degree x = 1 := by have := hdeg1 x; dsimp [uFn] at hu0; omega
      have hpos_x : 0 < (F.neighborFinset x).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdx]; omega
      obtain ⟨y₀, hy₀⟩ := card_pos.mp hpos_x
      have hNx : F.neighborFinset x = {y₀} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr hy₀)
          (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdx, card_singleton])).symm
      have h0 : vSurp x = 0 := by simp [vSurp, hNx, tau4, hu0, hdx]
      exact ⟨h0.ge, fun _ => Or.inl hdx⟩
    · let u := uFn x
      have hu1 : 1 ≤ u := Nat.pos_of_ne_zero hu0
      let a : F.neighborFinset x → ℕ := fun y => uFn y.1
      have hcf : Fintype.card (F.neighborFinset x) = u + 1 := by
        rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree]
        have := hdeg1 x; dsimp [u, uFn]; omega
      obtain ⟨f, hmono, hsort⟩ := sorted_clique_modifiedRandic u a (fun _ => by omega)
      let f' : Fin (u + 1) ≃ F.neighborFinset x := (finCongr hcf.symm).trans f
      have hmono' : Monotone (a ∘ f') := fun i j hij => hmono hij
      have hdeg_add : ∀ y : F.neighborFinset x, F.degree x + F.degree y.1 - 2 = u + a y := by
        intro y; have := hdeg1 x; have := hdeg1 y.1; dsimp [u, a, uFn]; omega
      have heq : vSurp x =
          (∑ j : Fin (u + 1), ((j.1 : ℝ) / ((u + a (f' j) : ℕ) : ℝ) - tau4 u (a (f' j)))) -
            1 / 4 := by
        dsimp only [vSurp]
        have h1 : (∑ y ∈ F.neighborFinset x, ∑ z ∈ (F.neighborFinset x).erase y,
            (1 : ℝ) / ((max (F.degree x + F.degree y - 2)
              (F.degree x + F.degree z - 2) : ℕ) : ℝ)) =
            ∑ y : F.neighborFinset x, ∑ z ∈ univ.erase y,
              (1 : ℝ) / ((max (u + a y) (u + a z) : ℕ) : ℝ) := by
          rw [← sum_attach (F.neighborFinset x)]
          refine sum_congr rfl fun y _ => ?_
          rw [hdeg_add y]
          refine sum_bij (fun z hz => ⟨z, mem_of_mem_erase hz⟩)
            (fun z hz => mem_erase.mpr ⟨fun h => (mem_erase.mp hz).1 (congrArg Subtype.val h),
              mem_univ _⟩)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun z hz => ⟨z.1, mem_erase.mpr ⟨fun h => (mem_erase.mp hz).1 (Subtype.ext h),
              z.2⟩, rfl⟩)
            (fun z hz => by rw [hdeg_add ⟨z, mem_of_mem_erase hz⟩])
        have h2 : (∑ y ∈ F.neighborFinset x, tau4 (uFn x) (uFn y)) =
            ∑ j : Fin (u + 1), tau4 u (a (f' j)) := by
          rw [← sum_attach (F.neighborFinset x)]
          exact (Fintype.sum_equiv f' _ _ fun _ => rfl).symm
        have h3 : (∑ q : Fin (Fintype.card (F.neighborFinset x)),
            (q.1 : ℝ) / ((u + a (f q) : ℕ) : ℝ)) =
            ∑ j : Fin (u + 1), (j.1 : ℝ) / ((u + a (f' j) : ℕ) : ℝ) :=
          Fintype.sum_equiv (finCongr hcf) _ _ fun _ => rfl
        have h1' : (1 / 2 : ℝ) * (∑ y ∈ F.neighborFinset x, ∑ z ∈ (F.neighborFinset x).erase y,
            (1 : ℝ) / ((max (F.degree x + F.degree y - 2)
              (F.degree x + F.degree z - 2) : ℕ) : ℝ)) =
            ∑ q : Fin (Fintype.card (F.neighborFinset x)), (q.1 : ℝ) / ((u + a (f q) : ℕ) : ℝ) :=
          (congrArg ((1 / 2 : ℝ) * ·) h1).trans hsort
        rw [h1', h3, h2, ← sum_sub_distrib]
      obtain ⟨hnn, heq0⟩ := star_surplus_vertex_quarter hu1 (a ∘ f') hmono'
      refine ⟨heq ▸ hnn, fun hz => Or.inr ?_⟩
      obtain ⟨hu_eq, ha0, ha1⟩ := heq0 (heq ▸ hz)
      have hdx : F.degree x = 2 := by have := hdeg1 x; dsimp [u, uFn] at hu_eq; omega
      let y0 := f' ⟨0, by omega⟩
      let y1 := f' ⟨1, by omega⟩
      have hne : y0.1 ≠ y1.1 := fun h => by
        have := f'.injective (Subtype.ext h)
        exact absurd (congrArg Fin.val this) (by norm_num)
      have hdy0 : F.degree y0.1 = 1 := by
        have h0' : uFn y0.1 = 0 := by
          simpa only [y0, a, Function.comp_apply, Fin.zero_eta] using ha0
        have := hdeg1 y0.1; dsimp only [uFn] at h0'; omega
      have hdy1 : 2 ≤ F.degree y1.1 := by
        have h1' : 1 ≤ uFn y1.1 := by
          have heq1 : (a ∘ f') (⟨1, by omega⟩ : Fin (u + 1)) = uFn y1.1 := rfl
          have hfin : (⟨1, by omega⟩ : Fin (u + 1)) = 1 :=
            Fin.ext (show 1 = 1 % (u + 1) from (Nat.mod_eq_of_lt (by omega)).symm)
          rwa [← heq1, hfin]
        dsimp only [uFn] at h1'; omega
      exact ⟨hdx, y0.1, y1.1, (SimpleGraph.mem_neighborFinset _ _ _).mp y0.2,
        (SimpleGraph.mem_neighborFinset _ _ _).mp y1.2, hne, hdy0, hdy1⟩
  have hge : (Fintype.card V : ℝ) / 4 ≤ modifiedRandicIndex F.lineGraph := by
    have : 0 ≤ ∑ x : V, vSurp x := sum_nonneg fun x _ => (hvSurp x).1
    linarith
  refine ⟨hge, ⟨fun heq => ?_, fun ⟨iso⟩ => ?_⟩⟩
  · have hzero : ∀ x : V, vSurp x = 0 := fun x =>
      (sum_eq_zero_iff_of_nonneg (fun y _ => (hvSurp y).1)).mp (by linarith) x (mem_univ x)
    have hdle2 : ∀ x : V, F.degree x = 1 ∨
        (F.degree x = 2 ∧ ∃ y z, F.Adj x y ∧ F.Adj x z ∧ y ≠ z ∧
          F.degree y = 1 ∧ 2 ≤ F.degree z) := fun x => (hvSurp x).2 (hzero x)
    obtain ⟨e₀, he₀⟩ := card_pos.mp (by omega : 0 < F.edgeFinset.card)
    rcases e₀ with ⟨a, b⟩
    have hab : F.Adj a b := SimpleGraph.mem_edgeFinset.mp he₀
    obtain ⟨v₁, hv₁⟩ : ∃ v : V, F.degree v = 2 := by
      rcases hedge_nz hab with ha | hb
      · exact ⟨a, (hdle2 a).resolve_left (by dsimp [uFn] at ha; omega) |>.1⟩
      · exact ⟨b, (hdle2 b).resolve_left (by dsimp [uFn] at hb; omega) |>.1⟩
    obtain ⟨_, v₀, v₂, h10, h12, h02, hd0, hd2_ge⟩ :=
      (hdle2 v₁).resolve_left (by omega)
    obtain ⟨hd2, v₃, w, h23, h2w, h3w, hd3, hdw⟩ :=
      (hdle2 v₂).resolve_left (by omega)
    have hN1 : F.neighborFinset v₁ = {v₀, v₂} :=
      (eq_of_subset_of_card_le (s := ({v₀, v₂} : Finset V)) (by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (by
          assumption))
        (by rw [SimpleGraph.card_neighborFinset_eq_degree, hv₁, card_pair h02])).symm
    have hN2 : F.neighborFinset v₂ = {v₃, w} :=
      (eq_of_subset_of_card_le (s := ({v₃, w} : Finset V)) (by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (by
          assumption))
        (by rw [SimpleGraph.card_neighborFinset_eq_degree, hd2, card_pair h3w])).symm
    have hw1 : v₁ = w := by
      have hm : v₁ ∈ ({v₃, w} : Finset V) :=
        hN2 ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr h12.symm
      simp only [mem_insert, mem_singleton] at hm
      exact hm.resolve_left (fun h => by rw [h] at hv₁; omega)
    subst hw1
    have hN0 : F.neighborFinset v₀ = {v₁} :=
      (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr h10.symm))
        (by rw [SimpleGraph.card_neighborFinset_eq_degree, hd0, card_singleton])).symm
    have hN3 : F.neighborFinset v₃ = {v₂} :=
      (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr h23.symm))
        (by rw [SimpleGraph.card_neighborFinset_eq_degree, hd3, card_singleton])).symm
    have h03 : v₀ ≠ v₃ := fun h => by
      subst h
      have hv21 : v₂ = v₁ :=
        mem_singleton.mp (hN0 ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr h23.symm)
      rw [hv21] at h12; exact F.loopless.irrefl v₁ h12
    let g : Fin 4 → V := ![v₀, v₁, v₂, v₃]
    have hinj : Function.Injective g := by
      intro i j hij
      have h01 : v₀ ≠ v₁ := (F.ne_of_adj h10).symm
      have h12' : v₁ ≠ v₂ := F.ne_of_adj h12
      have h23' : v₂ ≠ v₃ := F.ne_of_adj h23
      have h13 : v₁ ≠ v₃ := h3w.symm
      have h4' : ∀ k : Fin 4,
          (k = 0 ∧ g k = v₀) ∨ (k = 1 ∧ g k = v₁) ∨
          (k = 2 ∧ g k = v₂) ∨ (k = 3 ∧ g k = v₃) := fun k => by
        rcases k with ⟨_ | _ | _ | _ | _, hk⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · omega
      rcases h4' i with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ <;>
        rcases h4' j with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;>
        (replace hij := hi.symm.trans (hij.trans hj))
      · rfl
      · exact (h01 hij).elim
      · exact (h02 hij).elim
      · exact (h03 hij).elim
      · exact (h01 hij.symm).elim
      · rfl
      · exact (h12' hij).elim
      · exact (h13 hij).elim
      · exact (h02 hij.symm).elim
      · exact (h12' hij.symm).elim
      · rfl
      · exact (h23' hij).elim
      · exact (h03 hij.symm).elim
      · exact (h13 hij.symm).elim
      · exact (h23' hij.symm).elim
      · rfl
    have hsurj : Function.Surjective g := by
      intro z
      have hcl : ∀ {x y : V}, F.Walk x y → x ∈ ({v₀, v₁, v₂, v₃} : Finset V) →
          y ∈ ({v₀, v₁, v₂, v₃} : Finset V) := by
        intro x y p; induction p with
        | nil => exact id
        | @cons x c y hxc _ ih =>
          intro hx; apply ih
          have hcm := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxc
          simp only [mem_insert, mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl
          · rw [hN0, mem_singleton] at hcm; simp [hcm]
          · rw [hN1, mem_insert, mem_singleton] at hcm; rcases hcm with rfl | rfl <;> simp
          · rw [hN2, mem_insert, mem_singleton] at hcm; rcases hcm with rfl | rfl <;> simp
          · rw [hN3, mem_singleton] at hcm; simp [hcm]
      have hz := hcl (hconn v₀ z).some (by simp)
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    refine ⟨({ toEquiv := Equiv.ofBijective g ⟨hinj, hsurj⟩, map_rel_iff' := ?_ } :
      PathFour ≃g F).symm⟩
    intro i j
    have hmem : ∀ x y, F.Adj x y ↔ y ∈ F.neighborFinset x :=
      fun x y => (SimpleGraph.mem_neighborFinset F x y).symm
    have h01 : v₀ ≠ v₁ := (F.ne_of_adj h10).symm
    have h12' : v₁ ≠ v₂ := F.ne_of_adj h12
    have h23' : v₂ ≠ v₃ := F.ne_of_adj h23
    have h13 : v₁ ≠ v₃ := h3w.symm
    change F.Adj (g i) (g j) ↔ PathFour.Adj i j
    obtain ⟨hP0, hP1, hP2, hP3⟩ := pathFour_neighbors
    rw [hmem, ← SimpleGraph.mem_neighborFinset]
    have hg0 : g 0 = v₀ := rfl
    have hg1 : g 1 = v₁ := rfl
    have hg2 : g 2 = v₂ := rfl
    have hg3 : g 3 = v₃ := rfl
    have hp_ne : ∀ a b : Fin 4, a.1 ≠ b.1 → a ≠ b := fun _ _ h e => h (congrArg Fin.val e)
    have h4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := fun k => by
      rcases k with ⟨_ | _ | _ | _ | n, hk⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · omega
    have hfalse : ∀ {P Q : Prop}, ¬ P → ¬ Q → (P ↔ Q) :=
      fun hP hQ => ⟨fun p => (hP p).elim, fun q => (hQ q).elim⟩
    have htrue : ∀ {P Q : Prop}, P → Q → (P ↔ Q) := fun p q => ⟨fun _ => q, fun _ => p⟩
    have hN2' : F.neighborFinset v₂ = {v₁, v₃} := by rw [hN2, pair_comm]
    rcases h4 i with rfl | rfl | rfl | rfl
    · rw [hg0, hN0, hP0]
      rcases h4 j with rfl | rfl | rfl | rfl
      · rw [hg0]; simp only [mem_singleton]; exact hfalse h01 (hp_ne 0 1 (by norm_num))
      · rw [hg1]; exact htrue (mem_singleton_self _) (mem_singleton_self _)
      · rw [hg2]; simp only [mem_singleton]; exact hfalse h12'.symm (hp_ne 2 1 (by norm_num))
      · rw [hg3]; simp only [mem_singleton]; exact hfalse h13.symm (hp_ne 3 1 (by norm_num))
    · rw [hg1, hN1, hP1]
      rcases h4 j with rfl | rfl | rfl | rfl
      · rw [hg0]; exact htrue (mem_insert_self _ _) (mem_insert_self _ _)
      · rw [hg1]; simp only [mem_insert, mem_singleton]
        exact hfalse (fun h => h.elim h01.symm h12')
          (fun h => h.elim (hp_ne 1 0 (by norm_num)) (hp_ne 1 2 (by norm_num)))
      · rw [hg2]; exact htrue (mem_insert_of_mem (mem_singleton_self _))
          (mem_insert_of_mem (mem_singleton_self _))
      · rw [hg3]; simp only [mem_insert, mem_singleton]
        exact hfalse (fun h => h.elim h03.symm h23'.symm)
          (fun h => h.elim (hp_ne 3 0 (by norm_num)) (hp_ne 3 2 (by norm_num)))
    · rw [hg2, hN2', hP2]
      rcases h4 j with rfl | rfl | rfl | rfl
      · rw [hg0]; simp only [mem_insert, mem_singleton]
        exact hfalse (fun h => h.elim h01 h03)
          (fun h => h.elim (hp_ne 0 1 (by norm_num)) (hp_ne 0 3 (by norm_num)))
      · rw [hg1]; exact htrue (mem_insert_self _ _) (mem_insert_self _ _)
      · rw [hg2]; simp only [mem_insert, mem_singleton]
        exact hfalse (fun h => h.elim h12'.symm h23')
          (fun h => h.elim (hp_ne 2 1 (by norm_num)) (hp_ne 2 3 (by norm_num)))
      · rw [hg3]; exact htrue (mem_insert_of_mem (mem_singleton_self _))
          (mem_insert_of_mem (mem_singleton_self _))
    · rw [hg3, hN3, hP3]
      rcases h4 j with rfl | rfl | rfl | rfl
      · rw [hg0]; simp only [mem_singleton]; exact hfalse h02 (hp_ne 0 2 (by norm_num))
      · rw [hg1]; simp only [mem_singleton]; exact hfalse h12' (hp_ne 1 2 (by norm_num))
      · rw [hg2]; exact htrue (mem_singleton_self _) (mem_singleton_self _)
      · rw [hg3]; simp only [mem_singleton]; exact hfalse h23'.symm (hp_ne 3 2 (by norm_num))
  · have hiso : modifiedRandicIndex F.lineGraph = modifiedRandicIndex PathFour.lineGraph := by
      let G₁ := F.lineGraph; let G₂ := PathFour.lineGraph; let φ := iso.lineGraph
      rw [modifiedRandicIndex_eq_lift, modifiedRandicIndex_eq_lift,
        ordered_edge_sum G₁ (fun a b => 1 / ((max a b : ℕ) : ℝ))
          (fun a b => by rw [Nat.max_comm]),
        ordered_edge_sum G₂ (fun a b => 1 / ((max a b : ℕ) : ℝ))
          (fun a b => by rw [Nat.max_comm])]
      congr 1
      refine Fintype.sum_equiv φ.toEquiv _ _ fun u => ?_
      have hdu : ∀ x, G₁.degree x = G₂.degree (φ x) := fun x => (φ.degree_eq x).symm
      refine sum_bij (fun v _ => φ v)
        (fun v hv => (SimpleGraph.mem_neighborFinset _ _ _).mpr
          (φ.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)))
        (fun _ _ _ _ h => φ.injective h)
        (fun w hw => ⟨φ.symm w, (SimpleGraph.mem_neighborFinset _ _ _).mpr
          (φ.map_rel_iff.mp (by simpa using (SimpleGraph.mem_neighborFinset _ _ _).mp hw)),
          φ.apply_symm_apply w⟩)
        (fun v _ => by simp only [hdu]; rfl)
    rw [hiso, Fintype.card_congr iso.toEquiv, Fintype.card_fin]
    obtain ⟨hN0, hN1, hN2, hN3⟩ := pathFour_neighbors
    have hd0 : PathFour.degree 0 = 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hN0, card_singleton]
    have hne02 : (0 : Fin 4) ≠ 2 := Fin.ne_of_val_ne (by norm_num)
    have hne13 : (1 : Fin 4) ≠ 3 := Fin.ne_of_val_ne (by norm_num)
    have hd1 : PathFour.degree 1 = 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hN1, card_pair hne02]
    have hd2 : PathFour.degree 2 = 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hN2, card_pair hne13]
    have hd3 : PathFour.degree 3 = 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hN3, card_singleton]
    have hRp : modifiedRandicIndex PathFour.lineGraph =
        (1 / 2 : ℝ) * ∑ x : Fin 4, ∑ y ∈ PathFour.neighborFinset x,
          ∑ z ∈ (PathFour.neighborFinset x).erase y,
            (1 : ℝ) / ((max (PathFour.degree x + PathFour.degree y - 2)
              (PathFour.degree x + PathFour.degree z - 2) : ℕ) : ℝ) := by
      rw [modifiedRandicIndex_eq_lift]
      exact lineGraph_star_sum PathFour (fun a b => 1 / ((max a b : ℕ) : ℝ))
        (fun a b => by rw [Nat.max_comm])
    have hs1 : (∑ y ∈ ({0, 2} : Finset (Fin 4)), ∑ z ∈ ({0, 2} : Finset (Fin 4)).erase y,
        (1 : ℝ) / ((max (PathFour.degree 1 + PathFour.degree y - 2)
          (PathFour.degree 1 + PathFour.degree z - 2) : ℕ) : ℝ)) = 1 := by
      rw [sum_pair hne02, erase_insert (notMem_singleton.mpr hne02), sum_singleton,
        show ({0, 2} : Finset (Fin 4)).erase 2 = {0} by
          rw [pair_comm]; exact erase_insert (notMem_singleton.mpr hne02.symm),
        sum_singleton, hd0, hd1, hd2]
      norm_num
    have hs2 : (∑ y ∈ ({1, 3} : Finset (Fin 4)), ∑ z ∈ ({1, 3} : Finset (Fin 4)).erase y,
        (1 : ℝ) / ((max (PathFour.degree 2 + PathFour.degree y - 2)
          (PathFour.degree 2 + PathFour.degree z - 2) : ℕ) : ℝ)) = 1 := by
      rw [sum_pair hne13, erase_insert (notMem_singleton.mpr hne13), sum_singleton,
        show ({1, 3} : Finset (Fin 4)).erase 3 = {1} by
          rw [pair_comm]; exact erase_insert (notMem_singleton.mpr hne13.symm),
        sum_singleton, hd1, hd2, hd3]
      norm_num
    rw [hRp, Fin.sum_univ_four, hN0, hN1, hN2, hN3, hs1, hs2]
    simp only [sum_singleton, erase_singleton, sum_empty]
    norm_num

open Classical in
/-- Positive half of the sharp cyclomatic dichotomy: every finite tree `F` with at least two edges
and every finite connected unicyclic simple graph `F` (i.e., `F.Connected` and `|E(F)| = |V(F)|`)
satisfies the strict inequality `|E(F)| / 4 < R'(L(F)) ≤ H(L(F)) ≤ R(L(F))`. -/
theorem tree_and_unicyclic_lineGraph_gt_quarter {V : Type*} [Fintype V] (F : SimpleGraph V) :
    (F.IsTree → 2 ≤ F.edgeFinset.card →
      (F.edgeFinset.card : ℝ) / 4 < modifiedRandicIndex F.lineGraph) ∧
    (F.Connected → F.edgeFinset.card = Fintype.card V → 1 ≤ F.edgeFinset.card →
      (F.edgeFinset.card : ℝ) / 4 < modifiedRandicIndex F.lineGraph) := by
  refine ⟨fun htr he => ?_, fun hconn hunic he1 => ?_⟩
  · have hge := (lineGraph_modifiedRandic_ge_vertex_quarter F htr.connected he).1
    have hcard : F.edgeFinset.card + 1 = Fintype.card V := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using htr.card_edgeFinset
    have hlt : (F.edgeFinset.card : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega)
    linarith
  · have he2 : 2 ≤ F.edgeFinset.card := by
      by_contra hlt
      have h1 : F.edgeFinset.card = 1 := by omega
      have hv1 : Fintype.card V = 1 := by omega
      have hle : F.edgeFinset.card ≤ (Fintype.card V).choose 2 :=
        (card_le_card (SimpleGraph.edgeFinset_mono le_top)).trans
          (le_of_eq SimpleGraph.card_edgeFinset_top_eq_card_choose_two)
      rw [hv1] at hle; change F.edgeFinset.card ≤ 0 at hle; omega
    obtain ⟨hge, heq_iff⟩ := lineGraph_modifiedRandic_ge_vertex_quarter F hconn he2
    rw [hunic]
    refine lt_of_le_of_ne hge fun heq => ?_
    obtain ⟨iso⟩ := heq_iff.mp heq.symm
    have hvc : Fintype.card V = 4 := by rw [Fintype.card_congr iso.toEquiv, Fintype.card_fin]
    have hec : F.edgeFinset.card = PathFour.edgeFinset.card := by
      rw [← lineGraph_card, ← lineGraph_card]
      exact Fintype.card_congr iso.lineGraph.toEquiv
    have hp4 : 2 * PathFour.edgeFinset.card = 6 := by
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, Fin.sum_univ_four]
      obtain ⟨h0, h1, h2, h3⟩ := pathFour_neighbors
      rw [← SimpleGraph.card_neighborFinset_eq_degree, h0,
        ← SimpleGraph.card_neighborFinset_eq_degree, h1,
        ← SimpleGraph.card_neighborFinset_eq_degree, h2,
        ← SimpleGraph.card_neighborFinset_eq_degree, h3,
        card_singleton, card_pair (Fin.ne_of_val_ne (by norm_num)),
        card_pair (Fin.ne_of_val_ne (by norm_num)), card_singleton]
    omega

open Classical in
private lemma subdividedStar_nbhd (k : ℕ) :
    (SubdividedStar k).neighborFinset (.inl ()) =
      univ.image (fun i : Fin k => Sum.inr (Sum.inl i)) ∧
    (∀ i : Fin k, (SubdividedStar k).neighborFinset (.inr (.inl i)) =
      {.inl (), .inr (.inr i)}) ∧
    (∀ j : Fin k, (SubdividedStar k).neighborFinset (.inr (.inr j)) =
      {.inr (.inl j)}) := by
  refine ⟨?_, fun i => ?_, fun j => ?_⟩
  · ext v; rw [SimpleGraph.mem_neighborFinset]
    rcases v with ⟨⟩ | (i' | j') <;> simp [SubdividedStar, SimpleGraph.fromRel_adj]
  · ext v; rw [SimpleGraph.mem_neighborFinset]
    rcases v with ⟨⟩ | (i' | j') <;> simp [SubdividedStar, SimpleGraph.fromRel_adj, eq_comm]
  · ext v; rw [SimpleGraph.mem_neighborFinset]
    rcases v with ⟨⟩ | (i' | j') <;> simp [SubdividedStar, SimpleGraph.fromRel_adj, eq_comm]

open Classical in
private lemma unicyclicSubdividedStar_nbhd {k : ℕ} (hk : 3 ≤ k) :
    let i0 : Fin k := ⟨0, by omega⟩
    let i1 : Fin k := ⟨1, by omega⟩
    (UnicyclicSubdividedStar k).neighborFinset (.inl ()) =
      univ.image (fun i : Fin k => Sum.inr (Sum.inl i)) ∧
    (∀ i : Fin k, i.1 < 2 →
      (UnicyclicSubdividedStar k).neighborFinset (.inr (.inl i)) =
        {.inl (), .inr (.inr i), .inr (.inl (if i.1 = 0 then i1 else i0))}) ∧
    (∀ i : Fin k, ¬ i.1 < 2 →
      (UnicyclicSubdividedStar k).neighborFinset (.inr (.inl i)) =
        {.inl (), .inr (.inr i)}) ∧
    (∀ j : Fin k, (UnicyclicSubdividedStar k).neighborFinset (.inr (.inr j)) =
      {.inr (.inl j)}) := by
  intro i0 i1
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_, fun j => ?_⟩
  · ext v; rw [SimpleGraph.mem_neighborFinset]
    rcases v with ⟨⟩ | (i' | j') <;> simp [UnicyclicSubdividedStar, SimpleGraph.fromRel_adj]
  · ext v; rw [SimpleGraph.mem_neighborFinset]
    rcases v with ⟨⟩ | (i' | j')
    · simp [UnicyclicSubdividedStar, SimpleGraph.fromRel_adj]
    · simp only [UnicyclicSubdividedStar, SimpleGraph.fromRel_adj, ne_eq, mem_insert,
        mem_singleton, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff, false_or, i0, i1]
      split_ifs <;> dsimp only <;> omega
    · simp [UnicyclicSubdividedStar, SimpleGraph.fromRel_adj, eq_comm]
  · ext v; rw [SimpleGraph.mem_neighborFinset]
    rcases v with ⟨⟩ | (i' | j')
    · simp [UnicyclicSubdividedStar, SimpleGraph.fromRel_adj]
    · simp only [UnicyclicSubdividedStar, SimpleGraph.fromRel_adj, mem_insert, mem_singleton,
        Sum.inr.injEq, reduceCtorEq, false_or]
      exact ⟨fun ⟨_, h⟩ => h.elim (fun _ => by omega) (fun _ => by omega), False.elim⟩
    · simp [UnicyclicSubdividedStar, SimpleGraph.fromRel_adj, eq_comm]
  · ext v; rw [SimpleGraph.mem_neighborFinset]
    rcases v with ⟨⟩ | (i' | j') <;>
      simp [UnicyclicSubdividedStar, SimpleGraph.fromRel_adj, eq_comm]

open Classical in
private lemma subdividedStar_properties {k : ℕ} (hk : 2 ≤ k) :
    (SubdividedStar k).IsTree ∧
    (SubdividedStar k).edgeFinset.card = 2 * k ∧
    lineGraphRatio randicIndex (SubdividedStar k) =
      (k - 1 : ℝ) / (4 * k) + 1 / (2 * Real.sqrt k) := by
  let T := SubdividedStar k
  have hd0 : T.degree (.inl ()) = k := by
    have h := (subdividedStar_nbhd k).1
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h,
      card_image_of_injective _ (fun _ _ e => Sum.inl.inj (Sum.inr.inj e)), card_fin]
  have hd1 : ∀ i : Fin k, T.degree (.inr (.inl i)) = 2 := fun i => by
    have h := (subdividedStar_nbhd k).2.1 i
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h, card_pair (by simp)]
  have hd2 : ∀ j : Fin k, T.degree (.inr (.inr j)) = 1 := fun j => by
    have h := (subdividedStar_nbhd k).2.2 j
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h, card_singleton]
  have hr : ∀ v, T.Reachable (.inl ()) v := by
    rintro (_ | (i | j))
    · exact .refl _
    · exact SimpleGraph.Adj.reachable ⟨by simp, Or.inl trivial⟩
    · have h1 : T.Adj (.inl ()) (.inr (.inl j)) := ⟨by simp, Or.inl trivial⟩
      have h2 : T.Adj (.inr (.inl j)) (.inr (.inr j)) := ⟨by simp, Or.inl rfl⟩
      exact h1.reachable.trans h2.reachable
  have : Nonempty (Unit ⊕ Fin k ⊕ Fin k) := ⟨.inl ()⟩
  have hconn : T.Connected := ⟨fun u v => (hr u).symm.trans (hr v)⟩
  have hE : T.edgeFinset.card = 2 * k := by
    have h2 : 2 * T.edgeFinset.card = 2 * (2 * k) := by
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit]
      simp only [hd0, hd1, hd2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    omega
  have hcard : Fintype.card (Unit ⊕ Fin k ⊕ Fin k) = 2 * k + 1 := by simp; ring
  have htr : T.IsTree :=
    SimpleGraph.isTree_iff_connected_and_card.mpr
      ⟨hconn, by rw [Nat.card_eq_fintype_card, lineGraph_card, hE,
        Nat.card_eq_fintype_card, hcard]⟩
  have hR : randicIndex T.lineGraph =
      (k : ℝ) * ((k : ℝ) - 1) / (2 * k) + (k : ℝ) / Real.sqrt k := by
    let w : ℕ → ℕ → ℝ := fun a b => 1 / Real.sqrt ((a * b : ℕ) : ℝ)
    have h := (randicIndex_eq_lift T.lineGraph).trans
      (lineGraph_star_sum T w (fun a b => by dsimp [w]; rw [Nat.mul_comm]))
    rw [h, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
    have hN0 := (subdividedStar_nbhd k).1
    have hs0 : (∑ y ∈ T.neighborFinset (.inl ()), ∑ z ∈ (T.neighborFinset (.inl ())).erase y,
        w (T.degree (.inl ()) + T.degree y - 2) (T.degree (.inl ()) + T.degree z - 2)) =
        (k : ℝ) * ((k : ℝ) - 1) / (k : ℝ) := by
      have hd : ∀ y ∈ T.neighborFinset (.inl ()), T.degree (.inl ()) + T.degree y - 2 = k := by
        intro y hy; rw [hN0] at hy; simp only [mem_image, mem_univ, true_and] at hy
        rcases hy with ⟨i, rfl⟩; rw [hd0, hd1]; omega
      calc _ = ∑ y ∈ T.neighborFinset (.inl ()), ∑ _z ∈ (T.neighborFinset (.inl ())).erase y,
              w k k := sum_congr rfl fun y hy => sum_congr rfl fun z hz => by
              rw [hd y hy, hd z (mem_of_mem_erase hz)]
        _ = (k : ℝ) * ((k : ℝ) - 1) / (k : ℝ) := by
            rw [sum_congr rfl fun y hy => by
                rw [sum_const, card_erase_of_mem hy, SimpleGraph.card_neighborFinset_eq_degree,
                  hd0, nsmul_eq_mul],
              sum_const, SimpleGraph.card_neighborFinset_eq_degree, hd0, nsmul_eq_mul,
              Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
            simp only [w, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg k)]; ring
    have hs1 : ∀ i : Fin k, (∑ y ∈ T.neighborFinset (.inr (.inl i)),
        ∑ z ∈ (T.neighborFinset (.inr (.inl i))).erase y,
          w (T.degree (.inr (.inl i)) + T.degree y - 2)
            (T.degree (.inr (.inl i)) + T.degree z - 2)) = 2 / Real.sqrt k := fun i => by
      let u₁ : Unit ⊕ Fin k ⊕ Fin k := .inl ()
      let u₂ : Unit ⊕ Fin k ⊕ Fin k := .inr (.inr i)
      have hne : u₁ ≠ u₂ := by simp [u₁, u₂]
      have hNi : T.neighborFinset (.inr (.inl i)) = {u₁, u₂} := (subdividedStar_nbhd k).2.1 i
      rw [hNi, sum_pair hne, show ({u₁, u₂} : Finset _).erase u₁ = {u₂} by simp [hne],
        show ({u₁, u₂} : Finset _).erase u₂ = {u₁} by rw [pair_comm]; simp [hne.symm],
        sum_singleton, sum_singleton, hd1, hd0, hd2, show 2 + k - 2 = k by omega,
        show 2 + 1 - 2 = 1 from rfl]
      simp only [w, mul_one, one_mul]; ring
    have hs2 : ∀ j : Fin k, (∑ y ∈ T.neighborFinset (.inr (.inr j)),
        ∑ z ∈ (T.neighborFinset (.inr (.inr j))).erase y,
          w (T.degree (.inr (.inr j)) + T.degree y - 2)
            (T.degree (.inr (.inr j)) + T.degree z - 2)) = 0 := fun j => by
      have hNj : T.neighborFinset (.inr (.inr j)) = {.inr (.inl j)} :=
        (subdividedStar_nbhd k).2.2 j
      rw [hNj, sum_singleton, erase_singleton, sum_empty]
    rw [PUnit.default_eq_unit, hs0, sum_congr rfl fun i _ => hs1 i,
      sum_congr rfl fun j _ => hs2 j]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, add_zero]; ring
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  refine ⟨htr, hE, ?_⟩
  dsimp only [lineGraphRatio]
  rw [hR, hE]; push_cast; field_simp; ring

open Classical in
private lemma unicyclicSubdividedStar_properties {k : ℕ} (hk : 3 ≤ k) :
    (UnicyclicSubdividedStar k).Connected ∧
    (UnicyclicSubdividedStar k).edgeFinset.card =
      Fintype.card (Unit ⊕ Fin k ⊕ Fin k) ∧
    2 ≤ (UnicyclicSubdividedStar k).edgeFinset.card ∧
    lineGraphRatio randicIndex (UnicyclicSubdividedStar k) <
      1 / 4 + 3 / Real.sqrt k := by
  let U := UnicyclicSubdividedStar k
  have hle : SubdividedStar k ≤ U := fun u v h => by
    rcases u with _ | (i | j) <;> rcases v with _ | (i' | j') <;>
      simp only [SubdividedStar, U, UnicyclicSubdividedStar, SimpleGraph.fromRel_adj] at h ⊢ <;>
      tauto
  obtain ⟨htr, _, _⟩ := subdividedStar_properties (show 2 ≤ k by omega)
  have hconn : U.Connected := htr.connected.mono hle
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hd0 : U.degree (.inl ()) = k := by
    have h := (unicyclicSubdividedStar_nbhd hk).1
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h,
      card_image_of_injective _ (fun _ _ e => Sum.inl.inj (Sum.inr.inj e)), card_fin]
  have hd1 : ∀ i : Fin k, U.degree (.inr (.inl i)) = if i.1 < 2 then 3 else 2 := fun i => by
    by_cases hi : i.1 < 2
    · rw [if_pos hi]
      have h := (unicyclicSubdividedStar_nbhd hk).2.1 i hi
      rw [← SimpleGraph.card_neighborFinset_eq_degree, h,
        card_insert_of_notMem (by simp), card_pair (by simp)]
    · rw [if_neg hi]
      have h := (unicyclicSubdividedStar_nbhd hk).2.2.1 i hi
      rw [← SimpleGraph.card_neighborFinset_eq_degree, h, card_pair (by simp)]
  have hd2 : ∀ j : Fin k, U.degree (.inr (.inr j)) = 1 := fun j => by
    have h := (unicyclicSubdividedStar_nbhd hk).2.2.2 j
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h, card_singleton]
  have hE : U.edgeFinset.card = 2 * k + 1 := by
    have h2 : 2 * U.edgeFinset.card = 2 * (2 * k + 1) := by
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit]
      simp only [hd0, hd1, hd2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have hs : (∑ i : Fin k, if i.1 < 2 then (3 : ℕ) else 2) = 2 * k + 2 := by
        have hsp : ∀ i : Fin k, (if i.1 < 2 then (3 : ℕ) else 2) =
            2 + (if i = i0 ∨ i = i1 then 1 else 0) := fun i => by
          simp only [Fin.ext_iff, i0, i1]; split_ifs <;> omega
        simp_rw [hsp]
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← sum_filter]
        have hf : (univ.filter fun i : Fin k => i = i0 ∨ i = i1) = {i0, i1} := by
          ext i; simp
        rw [hf, sum_const, card_pair (by simp [i0, i1, Fin.ext_iff]), smul_eq_mul]; omega
      rw [hs]; omega
    omega
  have hcard : Fintype.card (Unit ⊕ Fin k ⊕ Fin k) = 2 * k + 1 := by simp; ring
  -- Bound `randicIndex U.lineGraph < k / 2 + k / √k + 6`.
  let w : ℕ → ℕ → ℝ := fun a b => 1 / Real.sqrt ((a * b : ℕ) : ℝ)
  have hR := (randicIndex_eq_lift U.lineGraph).trans
    (lineGraph_star_sum U w (fun a b => by dsimp [w]; rw [Nat.mul_comm]))
  have hw_le1 : ∀ a b : ℕ, w a b ≤ 1 := fun a b => by
    dsimp only [w]
    by_cases h0 : a * b = 0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ Real.sqrt ((a * b : ℕ) : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.pos_of_ne_zero h0)
      exact div_le_one_of_le₀ h1 (Real.sqrt_nonneg _)
  have hs0 : (1 / 2 : ℝ) * (∑ y ∈ U.neighborFinset (.inl ()),
      ∑ z ∈ (U.neighborFinset (.inl ())).erase y,
        w (U.degree (.inl ()) + U.degree y - 2) (U.degree (.inl ()) + U.degree z - 2)) <
      (k : ℝ) / 2 := by
    have hge : ∀ y ∈ U.neighborFinset (.inl ()), k ≤ U.degree (.inl ()) + U.degree y - 2 := by
      intro y hy
      rw [(unicyclicSubdividedStar_nbhd hk).1] at hy
      rcases mem_image.mp hy with ⟨i, _, rfl⟩
      rw [hd0, hd1]; split_ifs <;> omega
    have hw_k : ∀ y ∈ U.neighborFinset (.inl ()), ∀ z ∈ (U.neighborFinset (.inl ())).erase y,
        w (U.degree (.inl ()) + U.degree y - 2) (U.degree (.inl ()) + U.degree z - 2) ≤
          1 / (k : ℝ) := by
      intro y hy z hz
      dsimp only [w]
      have hsq : (k : ℝ) ≤ Real.sqrt (((U.degree (.inl ()) + U.degree y - 2) *
          (U.degree (.inl ()) + U.degree z - 2) : ℕ) : ℝ) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg k)]
        exact Real.sqrt_le_sqrt (by
          rw [sq]; exact_mod_cast Nat.mul_le_mul (hge y hy) (hge z (mem_of_mem_erase hz)))
      exact div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast (show 0 < k by omega)) hsq
    calc _ ≤ (1 / 2 : ℝ) * ∑ y ∈ U.neighborFinset (.inl ()),
            ∑ _z ∈ (U.neighborFinset (.inl ())).erase y, (1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum fun y hy => sum_le_sum fun z hz => hw_k y hy z hz) (by norm_num)
      _ = ((k : ℝ) - 1) / 2 := by
          rw [sum_congr rfl fun y hy => by
              rw [sum_const, card_erase_of_mem hy, SimpleGraph.card_neighborFinset_eq_degree, hd0,
                nsmul_eq_mul],
            sum_const, SimpleGraph.card_neighborFinset_eq_degree, hd0, nsmul_eq_mul,
            Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
          have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
          field_simp
      _ < (k : ℝ) / 2 := by linarith
  have hs1 : (1 / 2 : ℝ) * (∑ i : Fin k, ∑ y ∈ U.neighborFinset (.inr (.inl i)),
      ∑ z ∈ (U.neighborFinset (.inr (.inl i))).erase y,
        w (U.degree (.inr (.inl i)) + U.degree y - 2)
          (U.degree (.inr (.inl i)) + U.degree z - 2)) ≤ (k : ℝ) / Real.sqrt k + 6 := by
    have hi_bd : ∀ i : Fin k, (1 / 2 : ℝ) * (∑ y ∈ U.neighborFinset (.inr (.inl i)),
        ∑ z ∈ (U.neighborFinset (.inr (.inl i))).erase y,
          w (U.degree (.inr (.inl i)) + U.degree y - 2)
            (U.degree (.inr (.inl i)) + U.degree z - 2)) ≤
        1 / Real.sqrt k + (if i = i0 ∨ i = i1 then (3 : ℝ) else 0) := by
      intro i
      by_cases hi : i.1 < 2
      · have hor : i = i0 ∨ i = i1 := by simp only [Fin.ext_iff, i0, i1]; omega
        rw [if_pos hor]
        have hle3 : (1 / 2 : ℝ) * (∑ y ∈ U.neighborFinset (.inr (.inl i)),
            ∑ z ∈ (U.neighborFinset (.inr (.inl i))).erase y,
              w (U.degree (.inr (.inl i)) + U.degree y - 2)
                (U.degree (.inr (.inl i)) + U.degree z - 2)) ≤ 3 := by
          calc _ ≤ (1 / 2 : ℝ) * ∑ y ∈ U.neighborFinset (.inr (.inl i)),
                  ∑ _z ∈ (U.neighborFinset (.inr (.inl i))).erase y, (1 : ℝ) :=
                mul_le_mul_of_nonneg_left
                  (sum_le_sum fun y _ => sum_le_sum fun z _ => hw_le1 _ _) (by norm_num)
            _ = 3 := by
                rw [sum_congr rfl fun y hy => by
                    rw [sum_const, card_erase_of_mem hy, SimpleGraph.card_neighborFinset_eq_degree,
                      hd1 i, if_pos hi],
                  sum_const, SimpleGraph.card_neighborFinset_eq_degree, hd1 i, if_pos hi]
                norm_num
        have : (0 : ℝ) ≤ 1 / Real.sqrt k := by positivity
        linarith
      · have hor : ¬ (i = i0 ∨ i = i1) := by simp only [Fin.ext_iff, i0, i1]; omega
        rw [if_neg hor, add_zero]
        let u₁ : Unit ⊕ Fin k ⊕ Fin k := .inl ()
        let u₂ : Unit ⊕ Fin k ⊕ Fin k := .inr (.inr i)
        have hne : u₁ ≠ u₂ := by simp [u₁, u₂]
        have hNi : U.neighborFinset (.inr (.inl i)) = {u₁, u₂} :=
          (unicyclicSubdividedStar_nbhd hk).2.2.1 i hi
        rw [hNi, sum_pair hne, show ({u₁, u₂} : Finset _).erase u₁ = {u₂} by simp [hne],
          show ({u₁, u₂} : Finset _).erase u₂ = {u₁} by rw [pair_comm]; simp [hne.symm],
          sum_singleton, sum_singleton, hd1, if_neg hi, hd0, hd2, show 2 + k - 2 = k by omega,
          show 2 + 1 - 2 = 1 from rfl]
        simp only [w, mul_one, one_mul]; linarith
    rw [mul_sum]
    calc _ ≤ ∑ i : Fin k, (1 / Real.sqrt k + (if i = i0 ∨ i = i1 then (3 : ℝ) else 0)) :=
          sum_le_sum fun i _ => hi_bd i
      _ = (k : ℝ) / Real.sqrt k + 6 := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_filter]
          have hf : (univ.filter fun i : Fin k => i = i0 ∨ i = i1) = {i0, i1} := by ext i; simp
          rw [hf, sum_pair (by simp [i0, i1, Fin.ext_iff])]; ring
  have hs2 : (1 / 2 : ℝ) * (∑ j : Fin k, ∑ y ∈ U.neighborFinset (.inr (.inr j)),
      ∑ z ∈ (U.neighborFinset (.inr (.inr j))).erase y,
        w (U.degree (.inr (.inr j)) + U.degree y - 2)
          (U.degree (.inr (.inr j)) + U.degree z - 2)) = 0 := by
    suffices ∀ j : Fin k, (∑ y ∈ U.neighborFinset (.inr (.inr j)),
        ∑ z ∈ (U.neighborFinset (.inr (.inr j))).erase y,
          w (U.degree (.inr (.inr j)) + U.degree y - 2)
            (U.degree (.inr (.inr j)) + U.degree z - 2)) = 0 by simp [this]
    intro j
    have hNj : U.neighborFinset (.inr (.inr j)) = {.inr (.inl j)} :=
      (unicyclicSubdividedStar_nbhd hk).2.2.2 j
    rw [hNj, sum_singleton, erase_singleton, sum_empty]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit,
    mul_add, mul_add] at hR
  have hRub : randicIndex U.lineGraph < (k : ℝ) / 2 + (k : ℝ) / Real.sqrt k + 6 := by linarith
  have hkr : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by linarith)
  have h6 : (6 : ℝ) ≤ 4 * ((k : ℝ) / Real.sqrt k) := by
    rw [mul_div_assoc', le_div_iff₀ hsk]
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 6 * Real.sqrt k),
      ← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 4 * (k : ℝ))]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
  have hrat : lineGraphRatio randicIndex U < 1 / 4 + 3 / Real.sqrt k := by
    dsimp only [lineGraphRatio]
    rw [hE]; push_cast
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (k : ℝ) + 1)]
    have h1 : (k : ℝ) / Real.sqrt k * Real.sqrt k = k := div_mul_cancel₀ _ hsk.ne'
    have h2 : (3 / Real.sqrt k) * (2 * (k : ℝ) + 1) =
        6 * ((k : ℝ) / Real.sqrt k) + 3 / Real.sqrt k := by field_simp; ring
    have : (0 : ℝ) < 3 / Real.sqrt k := by positivity
    linarith
  exact ⟨hconn, hE.trans hcard.symm, by dsimp only [U] at hE; omega, hrat⟩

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
  have htr_glb : ∀ (I : ∀ {W : Type} [Fintype W], SimpleGraph W → ℝ),
      (∀ {W : Type} [Fintype W] (G : SimpleGraph W), modifiedRandicIndex G ≤ I G) →
      (∀ {W : Type} [Fintype W] (G : SimpleGraph W), I G ≤ randicIndex G) →
      IsGLB {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
        F.IsTree ∧ 2 ≤ F.edgeFinset.card ∧ r = lineGraphRatio I F} (1 / 4) := by
    intro I hlo hhi
    have haux : ∀ {V : Type} [Fintype V] (F : SimpleGraph V),
        F.IsTree → 2 ≤ F.edgeFinset.card → 1 / 4 ≤ lineGraphRatio I F := by
      intro V _ F htr hE; dsimp only [lineGraphRatio]
      have hgt := ((tree_and_unicyclic_lineGraph_gt_quarter F).1 htr hE).trans_le (hlo F.lineGraph)
      have hpos : (0 : ℝ) < F.edgeFinset.card := by
        exact_mod_cast (show 0 < F.edgeFinset.card by omega)
      rw [le_div_iff₀ hpos]; linarith
    refine ⟨fun _ ⟨V, hV, F, htr, hE, hr⟩ => hr ▸ @haux V hV F htr hE, fun y hy => ?_⟩
    · by_contra hlt; push Not at hlt
      set ε := y - 1 / 4
      have hε : 0 < ε := sub_pos.mpr hlt
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / ε ^ 2)
      let k := max k₀ 2
      have hk2 : 2 ≤ k := le_max_right _ _
      have hkr : 1 / ε ^ 2 < (k : ℝ) := hk₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
      have hinv : 1 / (2 * Real.sqrt k) < ε := by
        have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < k by omega))
        rw [div_lt_iff₀ (by positivity)]
        have : (1 : ℝ) ^ 2 < (ε * Real.sqrt k) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
          have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hkr; linarith
        nlinarith [mul_pos hε hsk]
      obtain ⟨htr, hE, hrat⟩ := subdividedStar_properties hk2
      have h14 : ((k : ℝ) - 1) / (4 * (k : ℝ)) < 1 / 4 := by
        have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; linarith
      have hge : y ≤ lineGraphRatio I (SubdividedStar k) :=
        hy ⟨_, inferInstance, SubdividedStar k, htr, by omega, rfl⟩
      have hle : lineGraphRatio I (SubdividedStar k) ≤
          lineGraphRatio randicIndex (SubdividedStar k) :=
        div_le_div_of_nonneg_right (hhi _) (Nat.cast_nonneg _)
      have hε_eq : ε = y - 1 / 4 := rfl
      linarith [hge, hle, hrat, h14, hinv, hε_eq]
  have huni_glb : ∀ (I : ∀ {W : Type} [Fintype W], SimpleGraph W → ℝ),
      (∀ {W : Type} [Fintype W] (G : SimpleGraph W), modifiedRandicIndex G ≤ I G) →
      (∀ {W : Type} [Fintype W] (G : SimpleGraph W), I G ≤ randicIndex G) →
      IsGLB {r : ℝ | ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
        F.Connected ∧ F.edgeFinset.card = Fintype.card V ∧ 1 ≤ F.edgeFinset.card ∧
        r = lineGraphRatio I F} (1 / 4) := by
    intro I hlo hhi
    have haux : ∀ {V : Type} [Fintype V] (F : SimpleGraph V),
        F.Connected → F.edgeFinset.card = Fintype.card V → 1 ≤ F.edgeFinset.card →
        1 / 4 ≤ lineGraphRatio I F := by
      intro V _ F hc hu hE; dsimp only [lineGraphRatio]
      have hgt := ((tree_and_unicyclic_lineGraph_gt_quarter F).2 hc hu hE).trans_le
        (hlo F.lineGraph)
      have hpos : (0 : ℝ) < F.edgeFinset.card := by
        exact_mod_cast (show 0 < F.edgeFinset.card by omega)
      rw [le_div_iff₀ hpos]; linarith
    refine ⟨fun _ ⟨V, hV, F, hc, hu, hE, hr⟩ => hr ▸ @haux V hV F hc hu hE, fun y hy => ?_⟩
    · by_contra hlt; push Not at hlt
      set ε := y - 1 / 4
      have hε : 0 < ε := sub_pos.mpr hlt
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt (9 / ε ^ 2)
      let k := max k₀ 3
      have hk3 : 3 ≤ k := le_max_right _ _
      have hkr : 9 / ε ^ 2 < (k : ℝ) := hk₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
      have hinv : 3 / Real.sqrt k < ε := by
        have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < k by omega))
        rw [div_lt_iff₀ hsk]
        have : (3 : ℝ) ^ 2 < (ε * Real.sqrt k) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
          have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hkr; linarith
        nlinarith [mul_pos hε hsk]
      obtain ⟨hc, hu, hE2, hrat⟩ := unicyclicSubdividedStar_properties hk3
      have hge : y ≤ lineGraphRatio I (UnicyclicSubdividedStar k) :=
        hy ⟨_, inferInstance, UnicyclicSubdividedStar k, hc, hu, by omega, rfl⟩
      have hle : lineGraphRatio I (UnicyclicSubdividedStar k) ≤
          lineGraphRatio randicIndex (UnicyclicSubdividedStar k) :=
        div_le_div_of_nonneg_right (hhi _) (Nat.cast_nonneg _)
      have hε_eq : ε = y - 1 / 4 := rfl
      linarith [hge, hle, hrat, hinv, hε_eq]
  exact ⟨⟨htr_glb randicIndex (fun G => (index_chain G).1.trans (index_chain G).2.1)
      (fun _ => le_rfl),
    htr_glb harmonicIndex (fun G => (index_chain G).1) (fun G => (index_chain G).2.1),
    htr_glb modifiedRandicIndex (fun _ => le_rfl)
      (fun G => (index_chain G).1.trans (index_chain G).2.1)⟩,
   ⟨huni_glb randicIndex (fun G => (index_chain G).1.trans (index_chain G).2.1)
      (fun _ => le_rfl),
    huni_glb harmonicIndex (fun G => (index_chain G).1) (fun G => (index_chain G).2.1),
    huni_glb modifiedRandicIndex (fun _ => le_rfl)
      (fun G => (index_chain G).1.trans (index_chain G).2.1)⟩⟩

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
  obtain ⟨hch1, hch2, _⟩ := index_chain F.lineGraph
  have hRp_le : modifiedRandicIndex F.lineGraph ≤ (F.edgeFinset.card : ℝ) / 4 :=
    (hch1.trans hch2).trans hle
  -- 1. `∃ v, F.degree v = 1`.
  have hleaf : ∃ v : V, F.degree v = 1 := by
    by_contra hno
    have hdeg2 : ∀ v : V, 2 ≤ F.degree v := fun v => by
      have : Nonempty V := hconn.nonempty
      have hcard2 : 2 ≤ Fintype.card V := by
        obtain ⟨e₀, he₀⟩ := card_pos.mp (by omega : 0 < F.edgeFinset.card)
        rcases e₀ with ⟨a, b⟩
        have hne : a ≠ b := F.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he₀)
        exact card_pair hne ▸ card_le_card (subset_univ _)
      obtain ⟨w, hvw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
      obtain ⟨p⟩ := hconn v w
      have h1 : 1 ≤ F.degree v := by
        cases p with
        | nil => exact (hvw.symm rfl).elim
        | @cons _ u _ hadj _ => exact card_pos.mpr ⟨u,
          (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
      have hne1 : F.degree v ≠ 1 := fun h => hno ⟨v, h⟩
      omega
    linarith [minDeg_two_lineGraph_modifiedRandic_gt_quarter F (by omega) hdeg2]
  -- 2. `|V(F)| + 1 ≤ |E(F)|`.
  have hcyc : Fintype.card V + 1 ≤ F.edgeFinset.card := by
    have hv := (lineGraph_modifiedRandic_ge_vertex_quarter F hconn he).1
    have hve : Fintype.card V ≤ F.edgeFinset.card := by
      have : (Fintype.card V : ℝ) ≤ (F.edgeFinset.card : ℝ) := by linarith
      exact_mod_cast this
    by_contra hlt
    have heq : F.edgeFinset.card = Fintype.card V := by omega
    linarith [(tree_and_unicyclic_lineGraph_gt_quarter F).2 hconn heq (by omega)]
  -- 3. `∃ e : F.edgeSet, 5 ≤ F.lineGraph.degree e` (if all `d(e) ≤ 4`, `R(L(F)) > |E(F)| / 4`).
  have hmax5 : ∃ e : F.edgeSet, 5 ≤ F.lineGraph.degree e := by
    by_contra hno; push Not at hno
    let G := F.lineGraph
    have hGc : G.Connected := lineGraph_connected hconn (by omega)
    have : Nonempty F.edgeSet := hGc.nonempty
    have hdegG : ∀ e : F.edgeSet, 1 ≤ G.degree e ∧ G.degree e ≤ 4 := fun e => by
      refine ⟨?_, by have := hno e; dsimp only [G]; omega⟩
      obtain ⟨e', he'⟩ := Fintype.exists_ne_of_one_lt_card (by rw [lineGraph_card]; omega) e
      obtain ⟨p⟩ := hGc e e'
      cases p with
      | nil => exact (he'.symm rfl).elim
      | @cons _ u _ hadj _ => exact card_pos.mpr ⟨u,
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
    have hRord : randicIndex G = (1 / 2 : ℝ) * ∑ e₁ : F.edgeSet, ∑ e₂ ∈ G.neighborFinset e₁,
        1 / Real.sqrt ((G.degree e₁ * G.degree e₂ : ℕ) : ℝ) :=
      (randicIndex_eq_lift G).trans
        (ordered_edge_sum G (fun a b => 1 / Real.sqrt ((a * b : ℕ) : ℝ))
          (fun a b => by rw [Nat.mul_comm]))
    have hv_ge : ∀ e₁ : F.edgeSet,
        (1 / 2 : ℝ) ≤ ∑ e₂ ∈ G.neighborFinset e₁,
          1 / Real.sqrt ((G.degree e₁ * G.degree e₂ : ℕ) : ℝ) := fun e₁ => by
      have hd1 := (hdegG e₁).1
      calc (1 / 2 : ℝ) ≤ Real.sqrt (G.degree e₁ : ℝ) / 2 := by
            have : (1 : ℝ) ≤ Real.sqrt (G.degree e₁ : ℝ) := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd1)
            linarith
        _ = (G.degree e₁ : ℝ) * (1 / (2 * Real.sqrt (G.degree e₁ : ℝ))) := by
            have hs : 0 < Real.sqrt (G.degree e₁ : ℝ) :=
              Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < G.degree e₁ by omega))
            field_simp; rw [Real.sq_sqrt (Nat.cast_nonneg _)]
        _ = ∑ _e₂ ∈ G.neighborFinset e₁, 1 / (2 * Real.sqrt (G.degree e₁ : ℝ)) := by
            rw [sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun e₂ _ => by
            have hle4 : Real.sqrt ((G.degree e₁ * G.degree e₂ : ℕ) : ℝ) ≤
                2 * Real.sqrt (G.degree e₁ : ℝ) := by
              rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (G.degree e₁ : ℝ))]
              refine Real.sqrt_le_sqrt ?_
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul]
              have : (G.degree e₂ : ℝ) ≤ 4 := by exact_mod_cast (hdegG e₂).2
              nlinarith [Nat.cast_nonneg (α := ℝ) (G.degree e₁)]
            exact div_le_div_of_nonneg_left zero_le_one
              (Real.sqrt_pos.mpr (by
                exact_mod_cast Nat.mul_pos hd1 (hdegG e₂).1)) hle4
    -- Pick a leaf `v₀` of `F` and its unique incident edge `e₀`: either `G.degree e₀ ≥ 2`
    -- (strict `√d > 1`), or `G.degree e₀ = 1` so its unique neighbor has `G.degree ≤ 4` and strict
    -- at `e₀`'s neighbor (or `|E(F)| = 2`, giving `G.degree = 1 < 4` strict!).
    have hex_strict : ∃ e₁ : F.edgeSet,
        (1 / 2 : ℝ) < ∑ e₂ ∈ G.neighborFinset e₁,
          1 / Real.sqrt ((G.degree e₁ * G.degree e₂ : ℕ) : ℝ) := by
      by_cases hex2 : ∃ e₁ : F.edgeSet, 2 ≤ G.degree e₁
      · rcases hex2 with ⟨e₁, he₁⟩
        refine ⟨e₁, ?_⟩
        have hgt1 : (1 : ℝ) < Real.sqrt (G.degree e₁ : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast he₁)
        calc (1 / 2 : ℝ) < Real.sqrt (G.degree e₁ : ℝ) / 2 := by linarith
          _ = ∑ _e₂ ∈ G.neighborFinset e₁, 1 / (2 * Real.sqrt (G.degree e₁ : ℝ)) := by
              rw [sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
              have hs : 0 < Real.sqrt (G.degree e₁ : ℝ) := by linarith
              field_simp; rw [Real.sq_sqrt (Nat.cast_nonneg _)]
          _ ≤ _ := sum_le_sum fun e₂ _ => by
              have hle4 : Real.sqrt ((G.degree e₁ * G.degree e₂ : ℕ) : ℝ) ≤
                  2 * Real.sqrt (G.degree e₁ : ℝ) := by
                rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (G.degree e₁ : ℝ))]
                refine Real.sqrt_le_sqrt ?_
                rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul]
                have : (G.degree e₂ : ℝ) ≤ 4 := by exact_mod_cast (hdegG e₂).2
                nlinarith [Nat.cast_nonneg (α := ℝ) (G.degree e₁)]
              exact div_le_div_of_nonneg_left zero_le_one
                (Real.sqrt_pos.mpr (by
                  exact_mod_cast Nat.mul_pos (hdegG e₁).1 (hdegG e₂).1)) hle4
      · push Not at hex2
        have hd1_all : ∀ e : F.edgeSet, G.degree e = 1 := fun e => by
          have := (hdegG e).1; have := hex2 e; omega
        let e₁ : F.edgeSet := Classical.arbitrary F.edgeSet
        have hpe1 : 0 < (G.neighborFinset e₁).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hd1_all e₁]; omega
        obtain ⟨e₂, he₂⟩ := card_pos.mp hpe1
        refine ⟨e₁, ?_⟩
        have hN : G.neighborFinset e₁ = {e₂} := (eq_of_subset_of_card_le
          (singleton_subset_iff.mpr he₂)
          (by rw [SimpleGraph.card_neighborFinset_eq_degree, hd1_all e₁, card_singleton])).symm
        rw [hN, sum_singleton, hd1_all e₁, hd1_all e₂]; norm_num
    rcases hex_strict with ⟨e₁, he₁⟩
    have hsum_gt : (F.edgeFinset.card : ℝ) / 2 < ∑ e : F.edgeSet, ∑ e' ∈ G.neighborFinset e,
        1 / Real.sqrt ((G.degree e * G.degree e' : ℕ) : ℝ) := by
      have hconst : (∑ _e : F.edgeSet, (1 / 2 : ℝ)) = (F.edgeFinset.card : ℝ) / 2 := by
        rw [sum_const, card_univ, lineGraph_card, nsmul_eq_mul]; ring
      rw [← hconst]
      exact sum_lt_sum (fun e _ => hv_ge e) ⟨e₁, mem_univ e₁, he₁⟩
    linarith
  exact ⟨hleaf, hcyc, hmax5⟩

end Dichotomies

end Arxiv261204870

end
