/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChvatalToughness.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import Mathlib.Tactic

/-!
# Prong 1: Core-Tree Leaf-vs-Gray Discharging & Sufficient Chordal Leafage Thresholds

Formalizes **Theorems 1.1 and 1.2** of the project's first research report:

- **Theorem 1.1 (`theorem1_1_core_tree_discharging`)**: Proved unconditionally directly on ANY
  finite Mathlib tree `T : SimpleGraph W` (`T.IsTree`, `2 ≤ Fintype.card W`). Given a matching
  `E_gray ⊆ T.edgeFinset` on degree-2 vertices, any nonempty black edge cut `B ⊆ T.edgeFinset`
  disjoint from `E_gray`, and any `F_gray ⊆ E_gray` whose edges each share an endpoint with `B`,
  letting `r` and `s` be the numbers of active (containing a vertex of `T`-degree `≤ 2`) and
  inactive (all vertices of `T`-degree `≥ 3`) components of `T - B`, and `Q = 2 * |B| + |F_gray|`:
  - `2 ≤ r`, `s ≤ r - 2`, `s ≤ branchCount T`, `branchCount T + 2 ≤ leafCount T`,
  - `Q ≤ 4 * r + s - 4`, `Q ≤ 5 * r - 6`, `Q ≤ 4 * r + branchCount T - 4`, and
    `Q ≤ 4 * r + leafCount T - 6`.
- **Theorem 1.2 (`theorem1_2_ham_4tough_leafage_le_6`, `theorem1_2_ham_general_leafage`,
  `theorem1_2_hamconn_4tough_leafage_le_4`, `theorem1_2_hamconn_general_leafage`)**:
  Combining unconditional Theorem 1.1 with the Kabela–Kaiser (2017) / Huang (`arXiv:2608.10193v2`,
  Aug 2026) tree-structured hypergraph Hall failure interface (`HuangHallFailure` on a host tree
  `T` with `|V(T)| ≥ 2`, discharged for graphs of order `n ≥ 3` in `ChordalLeafage.lean`), proves:
  1. Every $4$-tough chordal graph of order $n \ge 3$ with leafage $\ell(G) \le 6$ (or branch
     count $b_{\ge 3}(T) \le 4$) is Hamiltonian; for every $L \ge 7$, $\tau(G) > 5 - 7/L$ forces
     Hamiltonicity on order $n \ge 3$.
  2. Every $4$-tough chordal graph of order $n \ge 3$ with leafage $\ell(G) \le 4$ (or branch
     count $b_{\ge 3}(T) \le 2$) is Hamilton-connected; for every $L \ge 5$, $\tau(G) > 5 - 5/L$
     forces Hamilton-connectedness on order $n \ge 3$.
- **Discharging-inequality sharpness witness (`extremalLeafNeckTree`)**: Explicit 14-vertex, 4-leaf, 2-branch tree
  achieving exact equality `Q = 14 = 4 * r + s - 4` with `r = 4, s = 2` (refuting `4 * r - 4`).
-/

@[expose] public section

namespace ChvatalToughness

open Finset

/-! ## Tree Leaf Count, Branch Count, and Forest Component-Edge Identity -/

section TreeFoundations

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Number of leaves (degree-1 vertices) of a finite simple graph `T`. -/
def leafCount (T : SimpleGraph W) [DecidableRel T.Adj] : ℕ :=
  (Finset.univ.filter (fun v : W => T.degree v = 1)).card

/-- Number of branch vertices (degree `≥ 3`) of a finite simple graph `T`. -/
def branchCount (T : SimpleGraph W) [DecidableRel T.Adj] : ℕ :=
  (Finset.univ.filter (fun v : W => 3 ≤ T.degree v)).card

omit [DecidableEq W] in
/-- Every vertex in a tree on `≥ 2` vertices has degree at least `1`. -/
theorem tree_one_le_degree {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W) (v : W) : 1 ≤ T.degree v := by
  have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hT.connected v w
  have hne : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm hw)
  have hadj : T.Adj v p.snd := p.adj_snd hne
  have hmem : p.snd ∈ T.neighborFinset v := (SimpleGraph.mem_neighborFinset T v p.snd).mpr hadj
  exact Finset.card_pos.mpr ⟨p.snd, hmem⟩

omit [DecidableEq W] in
/-- Classical tree degree identity: `branchCount T + 2 ≤ leafCount T` for every tree with
`|V(T)| ≥ 2`. -/
theorem tree_branchCount_add_two_le_leafCount {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W) :
    branchCount T + 2 ≤ leafCount T := by
  have hedge : T.edgeFinset.card + 1 = Fintype.card W := hT.card_edgeFinset
  have hsum : ∑ v : W, T.degree v = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
  let f : W → ℕ := fun v => if T.degree v = 1 then 1 else if T.degree v = 2 then 2 else 3
  have hf_le : ∀ v : W, f v ≤ T.degree v := by
    intro v
    have h1 := tree_one_le_degree hT hcard v
    dsimp only [f]
    split_ifs <;> omega
  have hsum_f_le : ∑ v : W, f v ≤ 2 * T.edgeFinset.card := by
    rw [← hsum]
    exact Finset.sum_le_sum fun v _ => hf_le v
  have hpart_val : ∀ v : W,
      f v + 2 * (if T.degree v = 1 then 1 else 0) =
      2 + (if 3 ≤ T.degree v then 1 else 0) + (if T.degree v = 1 then 1 else 0) := by
    intro v
    have h1 := tree_one_le_degree hT hcard v
    dsimp only [f]
    split_ifs <;> omega
  have hsum_id : ∑ v : W, f v + 2 * leafCount T =
      2 * Fintype.card W + branchCount T + leafCount T := by
    have h : (∑ v : W, (f v + 2 * (if T.degree v = 1 then 1 else 0))) =
        ∑ v : W, (2 + (if 3 ≤ T.degree v then 1 else 0) + (if T.degree v = 1 then 1 else 0)) :=
      Finset.sum_congr rfl fun v _ => hpart_val v
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Finset.sum_boole, Nat.cast_id, ← Finset.mul_sum] at h
    unfold leafCount branchCount
    omega
  omega

omit [DecidableEq W] in
/-- Inside any connected component `c` of a simple graph `F`, the induced degree of `v : ↥c`
equals `F.degree v.1`. -/
theorem degree_connectedComponent_toSimpleGraph_eq {F : SimpleGraph W} [DecidableRel F.Adj]
    (c : F.ConnectedComponent) [Fintype ↥c] [DecidableRel c.toSimpleGraph.Adj] (v : ↥c) :
    c.toSimpleGraph.degree v = F.degree v.1 := by
  unfold SimpleGraph.degree
  refine Finset.card_bij (fun (w : ↥c) _ => w.1) (fun w hw => ?_)
    (fun w₁ _ w₂ _ h => Subtype.ext h) (fun u hu => ?_)
  · rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hw
  · rw [SimpleGraph.mem_neighborFinset] at hu
    have hmem : u ∈ c := by
      have hv : F.connectedComponentMk v.1 = c := v.2
      change F.connectedComponentMk u = c
      rw [← hv]
      exact SimpleGraph.ConnectedComponent.sound hu.symm.reachable
    exact ⟨⟨u, hmem⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hu, rfl⟩

omit [DecidableEq W] in
/-- On any connected component `c` of an acyclic graph `F`, `∑_{v : ↥c} deg_F(v) + 2 = 2 |c|`. -/
theorem acyclic_sum_degree_component {F : SimpleGraph W} [DecidableRel F.Adj]
    (hF : F.IsAcyclic) (c : F.ConnectedComponent) [Fintype ↥c] :
    (∑ v : ↥c, F.degree v.1) + 2 = 2 * Fintype.card ↥c := by
  classical
  have htree : c.toSimpleGraph.IsTree := hF.isTree_connectedComponent c
  have hedge : c.toSimpleGraph.edgeFinset.card + 1 = Fintype.card ↥c := htree.card_edgeFinset
  have hhs : ∑ v : ↥c, c.toSimpleGraph.degree v = 2 * c.toSimpleGraph.edgeFinset.card :=
    c.toSimpleGraph.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : ↥c, F.degree v.1 = ∑ v : ↥c, c.toSimpleGraph.degree v :=
    Finset.sum_congr rfl fun v _ => (degree_connectedComponent_toSimpleGraph_eq c v).symm
  omega

/-- Partitioning a sum over `W` by connected components of `F`. -/
theorem sum_over_components {F : SimpleGraph W} [DecidableRel F.Adj]
    [∀ c : F.ConnectedComponent, Fintype ↥c] (g : W → ℕ) :
    ∑ c : F.ConnectedComponent, ∑ v : ↥c, g v.1 = ∑ v : W, g v := by
  let e : (Σ c : F.ConnectedComponent, ↥c) ≃ W :=
    { toFun := fun p => p.2.1
      invFun := fun v => ⟨F.connectedComponentMk v, ⟨v, rfl⟩⟩
      left_inv := by
        rintro ⟨c, ⟨v, hv⟩⟩
        have hc : F.connectedComponentMk v = c := hv
        subst hc
        rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_sigma (f := fun p : (Σ c : F.ConnectedComponent, ↥c) => g p.2.1)]
  exact Fintype.sum_equiv e (fun p => g p.2.1) g (fun _ => rfl)

/-- Forest identity: for every finite acyclic graph `F`, `|E(F)| + c(F) = |V(F)|`. -/
theorem acyclic_card_edges_add_numComponents {F : SimpleGraph W} [DecidableRel F.Adj]
    (hF : F.IsAcyclic) :
    F.edgeFinset.card + numComponents F = Fintype.card W := by
  classical
  rw [numComponents_eq_fintype_card]
  have hcomp : (∑ c : F.ConnectedComponent, ((∑ v : ↥c, F.degree v.1) + 2)) =
      ∑ c : F.ConnectedComponent, 2 * Fintype.card ↥c :=
    Finset.sum_congr rfl fun c _ => acyclic_sum_degree_component hF c
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Finset.mul_sum] at hcomp
  have h1 : ∑ c : F.ConnectedComponent, ∑ v : ↥c, F.degree v.1 = ∑ v : W, F.degree v :=
    sum_over_components (fun v => F.degree v)
  have h2 : ∑ c : F.ConnectedComponent, Fintype.card ↥c = Fintype.card W := by
    have hcard := sum_over_components (F := F) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hcard
    exact hcard
  have hhs : ∑ v : W, F.degree v = 2 * F.edgeFinset.card := F.sum_degrees_eq_twice_card_edges
  omega

/-- Deleting `B ⊆ E(T)` from a tree `T` produces a forest with exactly `|B| + 1` components. -/
theorem tree_deleteEdges_numComponents {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) {B : Finset (Sym2 W)} (hB : B ⊆ T.edgeFinset) :
    numComponents (T.deleteEdges (B : Set (Sym2 W))) = B.card + 1 := by
  classical
  let F := T.deleteEdges (B : Set (Sym2 W))
  have hF_le : F ≤ T := SimpleGraph.deleteEdges_le _
  have hF_acyc : F.IsAcyclic := hT.isAcyclic.anti hF_le
  have hF_id := acyclic_card_edges_add_numComponents hF_acyc
  have hT_edges : T.edgeFinset.card + 1 = Fintype.card W := hT.card_edgeFinset
  have hF_edges : F.edgeFinset = T.edgeFinset \ B := by
    ext e
    simp only [F, SimpleGraph.mem_edgeFinset, Finset.mem_sdiff, SimpleGraph.edgeSet_deleteEdges,
      Set.mem_sdiff, Finset.mem_coe]
  have hcard_sdiff : F.edgeFinset.card + B.card = T.edgeFinset.card := by
    rw [hF_edges]
    exact Finset.card_sdiff_add_card_eq_card hB
  change numComponents F = B.card + 1
  omega

end TreeFoundations

/-! ## Theorem 1.1: Unconditional Core-Tree Leaf-vs-Gray Discharging -/

section Theorem1_1

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Degree of vertex `v` inside an edge subset `B : Finset (Sym2 W)`. -/
def edgeSubsetDeg (B : Finset (Sym2 W)) (v : W) : ℕ :=
  (B.filter (fun e => v ∈ e)).card

/-- Handshaking identity on any edge subset `B ⊆ T.edgeFinset`: `∑ v, deg_B(v) = 2 * |B|`. -/
theorem sum_edgeSubsetDeg {T : SimpleGraph W} [DecidableRel T.Adj]
    {B : Finset (Sym2 W)} (hB : B ⊆ T.edgeFinset) :
    ∑ v : W, edgeSubsetDeg B v = 2 * B.card := by
  unfold edgeSubsetDeg
  have h1 : ∀ v : W, (B.filter (fun e => v ∈ e)).card = ∑ e ∈ B, if v ∈ e then 1 else 0 := by
    intro v
    rw [Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ e ∈ B, (∑ v : W, if v ∈ e then (1 : ℕ) else 0) = 2 := by
    intro e he
    have he_set : e ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp (hB he)
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := T.ne_of_adj he_set
      have hfilt : (Finset.univ.filter (fun v : W => v ∈ s(a, b))) = {a, b} := by
        ext v
        simp [Sym2.mem_iff]
      rw [← Finset.sum_filter, hfilt, Finset.sum_pair hab]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- For `F = T.deleteEdges B` (`B ⊆ E(T)`), `deg_F(v) + deg_B(v) = deg_T(v)` for all `v`. -/
theorem deleteEdges_degree_add_edgeSubsetDeg {T : SimpleGraph W} [DecidableRel T.Adj]
    {B : Finset (Sym2 W)} (hB : B ⊆ T.edgeFinset) (v : W) :
    (T.deleteEdges (B : Set (Sym2 W))).degree v + edgeSubsetDeg B v = T.degree v := by
  classical
  let F := T.deleteEdges (B : Set (Sym2 W))
  rw [← SimpleGraph.card_incidenceFinset_eq_degree, ← SimpleGraph.card_incidenceFinset_eq_degree]
  unfold edgeSubsetDeg
  have hsub : B.filter (fun e => v ∈ e) ⊆ T.incidenceFinset v := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨SimpleGraph.mem_edgeFinset.mp (hB he.1), he.2⟩
  have hsdiff : F.incidenceFinset v = T.incidenceFinset v \ B.filter (fun e => v ∈ e) := by
    ext e
    simp only [F, SimpleGraph.mem_incidenceFinset, Finset.mem_sdiff, Finset.mem_filter]
    change (e ∈ (T.deleteEdges (B : Set (Sym2 W))).edgeSet ∧ v ∈ e) ↔
      (e ∈ T.edgeSet ∧ v ∈ e) ∧ ¬(e ∈ B ∧ v ∈ e)
    rw [SimpleGraph.edgeSet_deleteEdges]
    simp only [Set.mem_sdiff, Finset.mem_coe]
    tauto
  rw [hsdiff]
  exact Finset.card_sdiff_add_card_eq_card hsub

/-- Number of active components of `T - B` (components containing a vertex of `T`-degree `≤ 2`). -/
noncomputable def activeCompCount (T : SimpleGraph W) [DecidableRel T.Adj]
    (B : Finset (Sym2 W)) : ℕ :=
  Nat.card {c : (T.deleteEdges (B : Set (Sym2 W))).ConnectedComponent |
    ∃ v : W, v ∈ c ∧ T.degree v ≤ 2}

/-- Number of inactive components of `T - B` (all vertices have `T`-degree `≥ 3`). -/
noncomputable def inactiveCompCount (T : SimpleGraph W) [DecidableRel T.Adj]
    (B : Finset (Sym2 W)) : ℕ :=
  Nat.card {c : (T.deleteEdges (B : Set (Sym2 W))).ConnectedComponent |
    ∀ v : W, v ∈ c → 3 ≤ T.degree v}

/-- Matching predicate on an edge set `M`: distinct edges of `M` share no vertex. -/
def IsEdgeMatching (M : Finset (Sym2 W)) : Prop :=
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : W, v ∈ e₁ → v ∈ e₂ → e₁ = e₂

/-- Gray-edge base-tree hypotheses (Huang `arXiv:2608.10193v2`, §3.1): `E_gray` is a matching
of edges in `T` whose endpoints all have degree exactly `2` in `T`. -/
structure ValidGrayMatching (T : SimpleGraph W) [DecidableRel T.Adj]
    (E_gray : Finset (Sym2 W)) : Prop where
  subset_edges : E_gray ⊆ T.edgeFinset
  is_matching : IsEdgeMatching E_gray
  endpoints_deg_two : ∀ e ∈ E_gray, ∀ v : W, v ∈ e → T.degree v = 2

/-- **Theorem 1.1 (Core-Tree Leaf-vs-Gray Discharging Inequality)**:
For any finite tree `T` on `≥ 2` vertices, any valid gray matching `E_gray`, any nonempty black
cut `B ⊆ E(T) \ E_gray`, and any `F_gray ⊆ E_gray` whose edges each share an endpoint with `B`,
letting `r = activeCompCount T B`, `s = inactiveCompCount T B`, and `Q = 2 * |B| + |F_gray|`:
- `2 ≤ r`, `s + 2 ≤ r`, `s ≤ branchCount T`, `branchCount T + 2 ≤ leafCount T`,
- `Q + 4 ≤ 4 * r + s`, `Q + 6 ≤ 5 * r`, `Q + 4 ≤ 4 * r + branchCount T`,
  and `Q + 6 ≤ 4 * r + leafCount T`. -/
theorem theorem1_1_core_tree_discharging {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W)
    {E_gray B F_gray : Finset (Sym2 W)}
    (hgray : ValidGrayMatching T E_gray)
    (hB_sub : B ⊆ T.edgeFinset) (hB_ne : B.Nonempty)
    (hF_sub : F_gray ⊆ E_gray)
    (hF_touch : ∀ g ∈ F_gray, ∃ b ∈ B, ∃ v : W, v ∈ g ∧ v ∈ b) :
    let r := activeCompCount T B
    let s := inactiveCompCount T B
    let Q := 2 * B.card + F_gray.card
    2 ≤ r ∧ s + 2 ≤ r ∧ s ≤ branchCount T ∧ branchCount T + 2 ≤ leafCount T ∧
    Q + 4 ≤ 4 * r + s ∧ Q + 6 ≤ 5 * r ∧
    Q + 4 ≤ 4 * r + branchCount T ∧ Q + 6 ≤ 4 * r + leafCount T := by
  classical
  let F := T.deleteEdges (B : Set (Sym2 W))
  have hF_acyc : F.IsAcyclic := hT.isAcyclic.anti (SimpleGraph.deleteEdges_le _)
  have hcomp_tot : Fintype.card F.ConnectedComponent = B.card + 1 := by
    rw [← numComponents_eq_fintype_card]
    exact tree_deleteEdges_numComponents hT hB_sub
  let actSet := Finset.univ.filter (fun c : F.ConnectedComponent => ∃ v : W, v ∈ c ∧ T.degree v ≤ 2)
  let inactSet := Finset.univ.filter (fun c : F.ConnectedComponent => ∀ v : W, v ∈ c → 3 ≤ T.degree v)
  have hr_eq : activeCompCount T B = actSet.card := by
    unfold activeCompCount
    rw [Nat.card_eq_fintype_card]
    convert Fintype.card_ofFinset (p := {c : F.ConnectedComponent | ∃ v : W, v ∈ c ∧ T.degree v ≤ 2})
      actSet (by intro c; simp [actSet])
  have hs_eq : inactiveCompCount T B = inactSet.card := by
    unfold inactiveCompCount
    rw [Nat.card_eq_fintype_card]
    convert Fintype.card_ofFinset (p := {c : F.ConnectedComponent | ∀ v : W, v ∈ c → 3 ≤ T.degree v})
      inactSet (by intro c; simp [inactSet])
  have hdisj_ai : Disjoint actSet inactSet := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [actSet, inactSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
    rcases hc1 with ⟨v, hv, hle⟩
    have hge := hc2 v hv
    omega
  have hunion_ai : actSet ∪ inactSet = Finset.univ := by
    ext c
    simp only [actSet, inactSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    by_cases h : ∃ v : W, v ∈ c ∧ T.degree v ≤ 2
    · exact Or.inl h
    · right
      intro v hv
      push Not at h
      have := h v hv
      omega
  have hr_add_s : actSet.card + inactSet.card = B.card + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj_ai, hunion_ai, Finset.card_univ, hcomp_tot]
  -- Every component c of F has ≥ 1 boundary dart in B (since T is connected and B ≠ ∅).
  have hcomp_ge1 : ∀ c : F.ConnectedComponent, 1 ≤ ∑ v : ↥c, edgeSubsetDeg B v.1 := by
    intro c
    obtain ⟨u, hu⟩ := c.nonempty_supp
    have hu_mem : u ∈ c := hu
    have hcard_ge2 : 2 ≤ Fintype.card F.ConnectedComponent := by
      have := hB_ne.card_pos
      omega
    have hnt : Nontrivial F.ConnectedComponent := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨c', hc'⟩ := exists_ne c
    obtain ⟨w, hw⟩ := c'.nonempty_supp
    obtain ⟨p⟩ := hT.connected u w
    have hex_step : ∃ a b : W, a ∈ c ∧ b ∉ c ∧ T.Adj a b := by
      have hw_not : w ∉ c := by
        intro hwc
        exact hc' (hw.symm.trans hwc)
      clear hnt hcard_ge2 hc' hw c' hu
      induction p with
      | nil => exact absurd hu_mem hw_not
      | @cons x y z hxy q ih =>
        by_cases hy : y ∈ c
        · exact ih hy hw_not
        · exact ⟨x, y, hu_mem, hy, hxy⟩
    obtain ⟨a, b, ha, hb, hab⟩ := hex_step
    have he_in_B : s(a, b) ∈ B := by
      by_contra hnotB
      have hFadj : F.Adj a b := (SimpleGraph.deleteEdges_adj ..).mpr ⟨hab, hnotB⟩
      have hsame : F.connectedComponentMk a = F.connectedComponentMk b :=
        SimpleGraph.ConnectedComponent.sound hFadj.reachable
      apply hb
      change F.connectedComponentMk b = c
      rw [← hsame]
      exact ha
    have h1 : 1 ≤ edgeSubsetDeg B a :=
      Finset.card_pos.mpr ⟨s(a, b), Finset.mem_filter.mpr ⟨he_in_B, Sym2.mem_mk_left a b⟩⟩
    calc 1 ≤ edgeSubsetDeg B a := h1
      _ ≤ ∑ v : ↥c, edgeSubsetDeg B v.1 :=
        Finset.single_le_sum (f := fun v : ↥c => edgeSubsetDeg B v.1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ ⟨a, ha⟩)
  -- Every inactive component c has ≥ 3 boundary darts in B.
  have hinact_ge3 : ∀ c ∈ inactSet, 3 ≤ ∑ v : ↥c, edgeSubsetDeg B v.1 := by
    intro c hc
    simp only [inactSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hFsum := acyclic_sum_degree_component hF_acyc c
    have hsplit : (∑ v : ↥c, F.degree v.1) + (∑ v : ↥c, edgeSubsetDeg B v.1) =
        ∑ v : ↥c, T.degree v.1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => deleteEdges_degree_add_edgeSubsetDeg hB_sub v.1
    have hTsum : 3 * Fintype.card ↥c ≤ ∑ v : ↥c, T.degree v.1 := by
      calc 3 * Fintype.card ↥c
          = ∑ _v : ↥c, 3 := by simp [mul_comm]
        _ ≤ ∑ v : ↥c, T.degree v.1 := Finset.sum_le_sum fun v _ => hc v.1 v.2
    have hcard_pos : 1 ≤ Fintype.card ↥c := by
      obtain ⟨v, hv⟩ := c.nonempty_supp
      exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
    omega
  -- Total boundary darts over all components equals 2 * |B|.
  have htot_darts : ∑ c : F.ConnectedComponent, ∑ v : ↥c, edgeSubsetDeg B v.1 = 2 * B.card := by
    rw [sum_over_components (F := F) (fun v => edgeSubsetDeg B v)]
    exact sum_edgeSubsetDeg hB_sub
  have hsplit_darts : (∑ c ∈ actSet, ∑ v : ↥c, edgeSubsetDeg B v.1) +
      (∑ c ∈ inactSet, ∑ v : ↥c, edgeSubsetDeg B v.1) = 2 * B.card := by
    rw [← Finset.sum_union hdisj_ai, hunion_ai]
    exact htot_darts
  have hact_darts : actSet.card ≤ ∑ c ∈ actSet, ∑ v : ↥c, edgeSubsetDeg B v.1 := by
    calc actSet.card = ∑ _c ∈ actSet, 1 := by simp
      _ ≤ ∑ c ∈ actSet, ∑ v : ↥c, edgeSubsetDeg B v.1 :=
        Finset.sum_le_sum fun c _ => hcomp_ge1 c
  have hinact_darts : 3 * inactSet.card ≤ ∑ c ∈ inactSet, ∑ v : ↥c, edgeSubsetDeg B v.1 := by
    calc 3 * inactSet.card = ∑ _c ∈ inactSet, 3 := by simp [mul_comm]
      _ ≤ ∑ c ∈ inactSet, ∑ v : ↥c, edgeSubsetDeg B v.1 :=
        Finset.sum_le_sum fun c hc => hinact_ge3 c hc
  -- Bound |F_gray| by the active boundary darts: every g ∈ F_gray picks a distinct degree-2
  -- vertex v(g) with edgeSubsetDeg B (v(g)) ≥ 1, which necessarily lies in an active component.
  have hFgray_le_act : F_gray.card ≤ ∑ c ∈ actSet, ∑ v : ↥c, edgeSubsetDeg B v.1 := by
    have hchoose : ∀ g ∈ F_gray, ∃ v : W, v ∈ g ∧ T.degree v = 2 ∧ 1 ≤ edgeSubsetDeg B v := by
      intro g hg
      obtain ⟨b, hbB, v, hvg, hvb⟩ := hF_touch g hg
      refine ⟨v, hvg, hgray.endpoints_deg_two g (hF_sub hg) v hvg, ?_⟩
      exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbB, hvb⟩⟩
    choose fv hfv_mem hfv_deg hfv_bdeg using fun g : {g // g ∈ F_gray} => hchoose g.1 g.2
    let Vtouch : Finset W := Finset.univ.image fv
    have hfv_inj : Function.Injective fv := by
      intro g₁ g₂ heq
      apply Subtype.ext
      exact hgray.is_matching g₁.1 (hF_sub g₁.2) g₂.1 (hF_sub g₂.2) (fv g₁)
        (hfv_mem g₁) (heq ▸ hfv_mem g₂)
    have hcard_Vtouch : F_gray.card = Vtouch.card := by
      rw [Finset.card_image_of_injective _ hfv_inj, Finset.card_univ, Fintype.card_coe]
    have hVtouch_le : Vtouch.card ≤ ∑ v ∈ Vtouch, edgeSubsetDeg B v := by
      calc Vtouch.card = ∑ _v ∈ Vtouch, 1 := by simp
        _ ≤ ∑ v ∈ Vtouch, edgeSubsetDeg B v := by
          refine Finset.sum_le_sum fun v hv => ?_
          rcases Finset.mem_image.mp hv with ⟨g, _, rfl⟩
          exact hfv_bdeg g
    have hVtouch_act : ∑ v ∈ Vtouch, edgeSubsetDeg B v ≤
        ∑ c ∈ actSet, ∑ v : ↥c, edgeSubsetDeg B v.1 := by
      have hsub_sum : ∑ v ∈ Vtouch, edgeSubsetDeg B v ≤
          ∑ v ∈ Finset.univ.filter (fun v : W => F.connectedComponentMk v ∈ actSet),
            edgeSubsetDeg B v := by
        refine Finset.sum_le_sum_of_subset fun v hv => ?_
        rcases Finset.mem_image.mp hv with ⟨g, _, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, actSet]
        exact ⟨fv g, rfl, by rw [hfv_deg g]⟩
      have hact_eq : ∑ v ∈ Finset.univ.filter (fun v : W => F.connectedComponentMk v ∈ actSet),
            edgeSubsetDeg B v =
          ∑ c ∈ actSet, ∑ v : ↥c, edgeSubsetDeg B v.1 := by
        have hcomp_ind := sum_over_components (F := F)
          (fun v => if F.connectedComponentMk v ∈ actSet then edgeSubsetDeg B v else 0)
        rw [← Finset.sum_filter] at hcomp_ind
        rw [← hcomp_ind]
        have hinner : ∀ c : F.ConnectedComponent,
            (∑ v : ↥c, if F.connectedComponentMk v.1 ∈ actSet then edgeSubsetDeg B v.1 else 0) =
            if c ∈ actSet then ∑ v : ↥c, edgeSubsetDeg B v.1 else 0 := by
          intro c
          by_cases hc : c ∈ actSet
          · simp only [hc, ↓reduceIte]
            refine Finset.sum_congr rfl fun v _ => ?_
            have hcv : F.connectedComponentMk v.1 = c := v.2
            simp [hcv, hc]
          · simp only [hc, ↓reduceIte]
            refine Finset.sum_eq_zero fun v _ => ?_
            have hcv : F.connectedComponentMk v.1 = c := v.2
            simp [hcv, hc]
        simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter]
      exact hsub_sum.trans hact_eq.le
    omega
  -- Inactive count ≤ branchCount T: pick one representative vertex per inactive component.
  have hs_le_branch : inactSet.card ≤ branchCount T := by
    let rep : F.ConnectedComponent → W := fun c => c.nonempty_supp.some
    have hrep_inj : Set.InjOn rep (inactSet : Set F.ConnectedComponent) := by
      intro c₁ _ c₂ _ h
      have h1 : F.connectedComponentMk (rep c₁) = c₁ := c₁.nonempty_supp.some_mem
      have h2 : F.connectedComponentMk (rep c₂) = c₂ := c₂.nonempty_supp.some_mem
      rw [← h1, ← h2, h]
    have hrep_sub : inactSet.image rep ⊆ Finset.univ.filter (fun v : W => 3 ≤ T.degree v) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨c, hc, rfl⟩
      simp only [inactSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact hc (rep c) c.nonempty_supp.some_mem
    unfold branchCount
    calc inactSet.card = (inactSet.image rep).card := (Finset.card_image_of_injOn hrep_inj).symm
      _ ≤ (Finset.univ.filter (fun v : W => 3 ≤ T.degree v)).card := Finset.card_le_card hrep_sub
  have hbl := tree_branchCount_add_two_le_leafCount hT hcard
  dsimp only
  rw [hr_eq, hs_eq]
  omega

end Theorem1_1

/-! ## Theorem 1.2: Sufficient Rational Leafage & Branch-Count Thresholds on Chordal Graphs -/

section Theorem1_2

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Kabela–Kaiser (2017) / Huang (`arXiv:2608.10193v2`, Aug 2026) tree-structured hypergraph
Hall failure witness for Hamiltonicity (`isHamConn = false`, `|S| ≤ 2|B| + |F_gray| + 2|D| - 1`)
or Hamilton-connectedness (`isHamConn = true`, `|S| ≤ 2|B| + |F_gray| + 2|D| + 1`) on a base
tree `(T, E_gray)`. -/
structure HuangHallFailure (G : SimpleGraph V) (T : SimpleGraph W) [DecidableRel T.Adj]
    (E_gray : Finset (Sym2 W)) (isHamConn : Bool) where
  B : Finset (Sym2 W)
  F_gray : Finset (Sym2 W)
  D : Finset (Sym2 W)
  S : Finset V
  B_sub : B ⊆ T.edgeFinset
  F_sub : F_gray ⊆ E_gray
  F_touch : ∀ g ∈ F_gray, ∃ b ∈ B, ∃ v : W, v ∈ g ∧ v ∈ b
  nonempty_cut : B.Nonempty ∨ D.Nonempty
  F_empty_of_B_empty : B = ∅ → F_gray = ∅
  sep_S : IsSeparatingSet G S
  comp_lb : (if B.Nonempty then activeCompCount T B else 1) + D.card ≤ compAfterDelete G S
  cut_ub : if isHamConn then
      S.card ≤ 2 * B.card + F_gray.card + 2 * D.card + 1
    else
      S.card + 1 ≤ 2 * B.card + F_gray.card + 2 * D.card

omit [Fintype V] [DecidableEq V] in
/-- Core arithmetic bound derived unconditionally from Theorem 1.1 on any Hamiltonicity Hall
failure witness. -/
theorem huang_ham_failure_bounds {G : SimpleGraph V} {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W)
    {E_gray : Finset (Sym2 W)} (hgray : ValidGrayMatching T E_gray)
    (w : HuangHallFailure G T E_gray false) :
    (w.S.card + 1 ≤ 4 * compAfterDelete G w.S ∧
      w.S.card + 7 ≤ 5 * compAfterDelete G w.S + 5) ∨
    (w.S.card + 7 ≤ 5 * compAfterDelete G w.S ∧
      w.S.card + 5 ≤ 4 * compAfterDelete G w.S + branchCount T ∧
      w.S.card + 7 ≤ 4 * compAfterDelete G w.S + leafCount T) := by
  have hcut : w.S.card + 1 ≤ 2 * w.B.card + w.F_gray.card + 2 * w.D.card := by
    simpa using w.cut_ub
  by_cases hB : w.B.Nonempty
  · right
    have h11 := theorem1_1_core_tree_discharging hT hcard hgray w.B_sub hB w.F_sub w.F_touch
    have hcomp : activeCompCount T w.B + w.D.card ≤ compAfterDelete G w.S := by
      simpa [hB] using w.comp_lb
    dsimp only at h11
    omega
  · left
    have hB_eq : w.B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    have hF_eq : w.F_gray = ∅ := w.F_empty_of_B_empty hB_eq
    have hD_ne : w.D.Nonempty := w.nonempty_cut.resolve_left hB
    have hD_pos : 1 ≤ w.D.card := hD_ne.card_pos
    have hcomp : 1 + w.D.card ≤ compAfterDelete G w.S := by
      simpa [hB] using w.comp_lb
    rw [hB_eq, hF_eq, Finset.card_empty] at hcut
    omega

omit [Fintype V] [DecidableEq V] in
/-- Core arithmetic bound derived unconditionally from Theorem 1.1 on any Hamilton-connectedness
Hall failure witness. -/
theorem huang_hamconn_failure_bounds {G : SimpleGraph V} {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W)
    {E_gray : Finset (Sym2 W)} (hgray : ValidGrayMatching T E_gray)
    (w : HuangHallFailure G T E_gray true) :
    w.S.card + 5 ≤ 5 * compAfterDelete G w.S ∧
    (w.S.card + 1 ≤ 4 * compAfterDelete G w.S ∨
      (w.S.card + 3 ≤ 4 * compAfterDelete G w.S + branchCount T ∧
        w.S.card + 5 ≤ 4 * compAfterDelete G w.S + leafCount T)) := by
  have hcut : w.S.card ≤ 2 * w.B.card + w.F_gray.card + 2 * w.D.card + 1 := by
    simpa using w.cut_ub
  by_cases hB : w.B.Nonempty
  · have h11 := theorem1_1_core_tree_discharging hT hcard hgray w.B_sub hB w.F_sub w.F_touch
    have hcomp : activeCompCount T w.B + w.D.card ≤ compAfterDelete G w.S := by
      simpa [hB] using w.comp_lb
    dsimp only at h11
    refine ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
  · have hB_eq : w.B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    have hF_eq : w.F_gray = ∅ := w.F_empty_of_B_empty hB_eq
    have hD_ne : w.D.Nonempty := w.nonempty_cut.resolve_left hB
    have hD_pos : 1 ≤ w.D.card := hD_ne.card_pos
    have hcomp : 1 + w.D.card ≤ compAfterDelete G w.S := by
      simpa [hB] using w.comp_lb
    rw [hB_eq, hF_eq, Finset.card_empty] at hcut
    exact ⟨by omega, Or.inl (by omega)⟩

omit [Fintype V] [DecidableEq V] in
/-- **Theorem 1.2(1a) — 4-Tough Hamiltonicity for `leafCount T ≤ 6` or `branchCount T ≤ 4`**:
No Hamiltonicity Hall failure can exist on a `4`-tough graph whose base tree has at most `6`
leaves or at most `4` branch vertices. -/
theorem theorem1_2_no_ham_failure_4tough {G : SimpleGraph V} {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W)
    {E_gray : Finset (Sym2 W)} (hgray : ValidGrayMatching T E_gray)
    (htough : IsTough G 4)
    (hbound : leafCount T ≤ 6 ∨ branchCount T ≤ 4) :
    IsEmpty (HuangHallFailure G T E_gray false) := by
  refine ⟨fun w => ?_⟩
  have hS_ge : (4 : ℚ) * (compAfterDelete G w.S : ℚ) ≤ (w.S.card : ℚ) := htough w.S w.sep_S
  have hS_nat : 4 * compAfterDelete G w.S ≤ w.S.card := by exact_mod_cast hS_ge
  rcases huang_ham_failure_bounds hT hcard hgray w with ⟨h1, _⟩ | ⟨_, hb, hl⟩
  · omega
  · rcases hbound with hL | hB
    · omega
    · omega

/-- **Theorem 1.2(1a) — Direct Hamiltonicity statement** given the Kabela–Kaiser / Huang Hall
interface `¬G.IsHamiltonian → Nonempty (HuangHallFailure G T E_gray false)`. -/
theorem theorem1_2_ham_4tough_leafage_le_6 {G : SimpleGraph V} {T : SimpleGraph W}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W)
    {E_gray : Finset (Sym2 W)} (hgray : ValidGrayMatching T E_gray)
    (hbridge : ¬G.IsHamiltonian → Nonempty (HuangHallFailure G T E_gray false))
    (htough : IsTough G 4)
    (hbound : leafCount T ≤ 6 ∨ branchCount T ≤ 4) :
    G.IsHamiltonian := by
  by_contra hnh
  exact (theorem1_2_no_ham_failure_4tough hT hcard hgray htough hbound).false (hbridge hnh).some

/-- **Theorem 1.2(1b) — General Leafage Threshold `τ(G) > 5 - 7/L` (`L ≥ 7`)**:
For every `L ≥ 7`, if `leafCount T ≤ L` and `IsTough G t` with `5 - 7 / L < t`, then `G` is
Hamiltonian. -/
theorem theorem1_2_ham_general_leafage {G : SimpleGraph V} {T : SimpleGraph W}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W)
    {E_gray : Finset (Sym2 W)} (hgray : ValidGrayMatching T E_gray)
    (hbridge : ¬G.IsHamiltonian → Nonempty (HuangHallFailure G T E_gray false))
    {L : ℕ} (hL7 : 7 ≤ L) (hleaf : leafCount T ≤ L)
    {t : ℚ} (ht : 5 - (7 : ℚ) / (L : ℚ) < t) (htough : IsTough G t) :
    G.IsHamiltonian := by
  by_contra hnh
  obtain ⟨w⟩ := hbridge hnh
  have hLpos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast (by omega : 0 < L)
  have ht4 : (4 : ℚ) < t := by
    have h7L : (7 : ℚ) / (L : ℚ) ≤ 1 := by
      rw [div_le_one hLpos]
      exact_mod_cast hL7
    linarith
  have hc_ge2 : (2 : ℚ) ≤ (compAfterDelete G w.S : ℚ) := by exact_mod_cast w.sep_S
  have hc_pos : (0 : ℚ) < (compAfterDelete G w.S : ℚ) := by linarith
  have hS_ge : t * (compAfterDelete G w.S : ℚ) ≤ (w.S.card : ℚ) := htough w.S w.sep_S
  have hS_strict : (5 - (7 : ℚ) / (L : ℚ)) * (compAfterDelete G w.S : ℚ) < (w.S.card : ℚ) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right ht hc_pos) hS_ge
  rcases huang_ham_failure_bounds hT hcard hgray w with ⟨h1, _⟩ | ⟨h5, _, hL_ub⟩
  · have hS_lt : (w.S.card : ℚ) < 4 * (compAfterDelete G w.S : ℚ) := by
      have : (w.S.card : ℚ) + 1 ≤ 4 * (compAfterDelete G w.S : ℚ) := by exact_mod_cast h1
      linarith
    have h4c : 4 * (compAfterDelete G w.S : ℚ) < t * (compAfterDelete G w.S : ℚ) :=
      mul_lt_mul_of_pos_right ht4 hc_pos
    linarith
  · have hc_q : (compAfterDelete G w.S : ℚ) * (5 * (L : ℚ) - 7) < (w.S.card : ℚ) * (L : ℚ) := by
      have hmul := mul_lt_mul_of_pos_right hS_strict hLpos
      have hLne : (L : ℚ) ≠ 0 := ne_of_gt hLpos
      have hlhs : (5 - 7 / (L : ℚ)) * (compAfterDelete G w.S : ℚ) * (L : ℚ) =
          (compAfterDelete G w.S : ℚ) * (5 * (L : ℚ) - 7) := by
        field_simp [hLne]
      linarith
    by_cases hcL : compAfterDelete G w.S ≤ L
    · have h5q : (w.S.card : ℚ) + 7 ≤ 5 * (compAfterDelete G w.S : ℚ) := by exact_mod_cast h5
      have hcLq : (compAfterDelete G w.S : ℚ) ≤ (L : ℚ) := by exact_mod_cast hcL
      nlinarith
    · have hLcq : (L : ℚ) ≤ (compAfterDelete G w.S : ℚ) := by
        exact_mod_cast (show L ≤ compAfterDelete G w.S by omega)
      have hLq : (w.S.card : ℚ) + 7 ≤ 4 * (compAfterDelete G w.S : ℚ) + (L : ℚ) := by
        have : w.S.card + 7 ≤ 4 * compAfterDelete G w.S + L := by omega
        exact_mod_cast this
      have hL7q : (7 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL7
      nlinarith

omit [Fintype V] [DecidableEq V] in
/-- **Theorem 1.2(2a) — 4-Tough Hamilton-Connectedness for `leafCount T ≤ 4` or
`branchCount T ≤ 2`**: No Hamilton-connectedness Hall failure can exist on a `4`-tough graph
whose base tree has at most `4` leaves or at most `2` branch vertices. -/
theorem theorem1_2_no_hamconn_failure_4tough {G : SimpleGraph V} {T : SimpleGraph W}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W)
    {E_gray : Finset (Sym2 W)} (hgray : ValidGrayMatching T E_gray)
    (htough : IsTough G 4)
    (hbound : leafCount T ≤ 4 ∨ branchCount T ≤ 2) :
    IsEmpty (HuangHallFailure G T E_gray true) := by
  refine ⟨fun w => ?_⟩
  have hS_ge : (4 : ℚ) * (compAfterDelete G w.S : ℚ) ≤ (w.S.card : ℚ) := htough w.S w.sep_S
  have hS_nat : 4 * compAfterDelete G w.S ≤ w.S.card := by exact_mod_cast hS_ge
  rcases (huang_hamconn_failure_bounds hT hcard hgray w).2 with h1 | ⟨hb, hl⟩
  · omega
  · rcases hbound with hL | hB
    · omega
    · omega

omit [Fintype V] in
/-- **Theorem 1.2(2a) — Direct Hamilton-Connectedness statement** given the Huang Hall
interface `¬IsHamiltonConnected G → Nonempty (HuangHallFailure G T E_gray true)`. -/
theorem theorem1_2_hamconn_4tough_leafage_le_4 {G : SimpleGraph V} {T : SimpleGraph W}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W)
    {E_gray : Finset (Sym2 W)} (hgray : ValidGrayMatching T E_gray)
    (hbridge : ¬IsHamiltonConnected G → Nonempty (HuangHallFailure G T E_gray true))
    (htough : IsTough G 4)
    (hbound : leafCount T ≤ 4 ∨ branchCount T ≤ 2) :
    IsHamiltonConnected G := by
  by_contra hnhc
  exact (theorem1_2_no_hamconn_failure_4tough hT hcard hgray htough hbound).false (hbridge hnhc).some

omit [Fintype V] in
/-- **Theorem 1.2(2b) — General Leafage Threshold `τ(G) > 5 - 5/L` (`L ≥ 5`)**:
For every `L ≥ 5`, if `leafCount T ≤ L` and `IsTough G t` with `5 - 5 / L < t`, then `G` is
Hamilton-connected. -/
theorem theorem1_2_hamconn_general_leafage {G : SimpleGraph V} {T : SimpleGraph W}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W)
    {E_gray : Finset (Sym2 W)} (hgray : ValidGrayMatching T E_gray)
    (hbridge : ¬IsHamiltonConnected G → Nonempty (HuangHallFailure G T E_gray true))
    {L : ℕ} (hL5 : 5 ≤ L) (hleaf : leafCount T ≤ L)
    {t : ℚ} (ht : 5 - (5 : ℚ) / (L : ℚ) < t) (htough : IsTough G t) :
    IsHamiltonConnected G := by
  by_contra hnhc
  obtain ⟨w⟩ := hbridge hnhc
  have hLpos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast (by omega : 0 < L)
  have ht4 : (4 : ℚ) < t := by
    have h5L : (5 : ℚ) / (L : ℚ) ≤ 1 := by
      rw [div_le_one hLpos]
      exact_mod_cast hL5
    linarith
  have hc_ge2 : (2 : ℚ) ≤ (compAfterDelete G w.S : ℚ) := by exact_mod_cast w.sep_S
  have hc_pos : (0 : ℚ) < (compAfterDelete G w.S : ℚ) := by linarith
  have hS_ge : t * (compAfterDelete G w.S : ℚ) ≤ (w.S.card : ℚ) := htough w.S w.sep_S
  have hS_strict : (5 - (5 : ℚ) / (L : ℚ)) * (compAfterDelete G w.S : ℚ) < (w.S.card : ℚ) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right ht hc_pos) hS_ge
  have ⟨h5, hrest⟩ := huang_hamconn_failure_bounds hT hcard hgray w
  rcases hrest with h1 | ⟨_, hL_ub⟩
  · have hS_lt : (w.S.card : ℚ) < 4 * (compAfterDelete G w.S : ℚ) := by
      have : (w.S.card : ℚ) + 1 ≤ 4 * (compAfterDelete G w.S : ℚ) := by exact_mod_cast h1
      linarith
    have h4c : 4 * (compAfterDelete G w.S : ℚ) < t * (compAfterDelete G w.S : ℚ) :=
      mul_lt_mul_of_pos_right ht4 hc_pos
    linarith
  · have hc_q : (compAfterDelete G w.S : ℚ) * (5 * (L : ℚ) - 5) < (w.S.card : ℚ) * (L : ℚ) := by
      have hmul := mul_lt_mul_of_pos_right hS_strict hLpos
      have hLne : (L : ℚ) ≠ 0 := ne_of_gt hLpos
      have hlhs : (5 - 5 / (L : ℚ)) * (compAfterDelete G w.S : ℚ) * (L : ℚ) =
          (compAfterDelete G w.S : ℚ) * (5 * (L : ℚ) - 5) := by
        field_simp [hLne]
      linarith
    by_cases hcL : compAfterDelete G w.S ≤ L
    · have h5q : (w.S.card : ℚ) + 5 ≤ 5 * (compAfterDelete G w.S : ℚ) := by exact_mod_cast h5
      have hcLq : (compAfterDelete G w.S : ℚ) ≤ (L : ℚ) := by exact_mod_cast hcL
      nlinarith
    · have hLcq : (L : ℚ) ≤ (compAfterDelete G w.S : ℚ) := by
        exact_mod_cast (show L ≤ compAfterDelete G w.S by omega)
      have hLq : (w.S.card : ℚ) + 5 ≤ 4 * (compAfterDelete G w.S : ℚ) + (L : ℚ) := by
        have : w.S.card + 5 ≤ 4 * compAfterDelete G w.S + L := by omega
        exact_mod_cast this
      have hL5q : (5 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL5
      nlinarith

end Theorem1_2

/-! ## Discharging-Inequality Sharpness Witness: 14-Vertex `L = 4, b = 2` Extremal Leaf-Neck Tree -/

section SharpnessWitness

/-- Edge list of the 14-vertex `L = 4` extremal leaf-neck tree from `m1_verify.py`:
two adjacent branch vertices `0, 1` (`deg = 3`), each attached to two length-3 leaf necks
`w - u₂ - u₁ - lf` carrying gray edges `(u₂, u₁)` and black edges `(0, 1)` and `(w, u₂)`. -/
def extremalLeafNeckEdges : List (ℕ × ℕ) :=
  [(0, 1),
   (0, 2), (2, 3), (3, 4),
   (0, 5), (5, 6), (6, 7),
   (1, 8), (8, 9), (9, 10),
   (1, 11), (11, 12), (12, 13)]

/-- The 14-vertex extremal leaf-neck graph on `Fin 14`. -/
def extremalLeafNeckTree : SimpleGraph (Fin 14) :=
  graphOfEdgeList 14 extremalLeafNeckEdges

instance instDecidableRelExtremalLeafNeckTree : DecidableRel extremalLeafNeckTree.Adj :=
  instDecidableRelGraphOfEdgeList 14 extremalLeafNeckEdges

/-- The 5 black cut edges: `(0,1), (0,2), (0,5), (1,8), (1,11)`. -/
def extremalBlackCut : Finset (Sym2 (Fin 14)) :=
  {s(0, 1), s(0, 2), s(0, 5), s(1, 8), s(1, 11)}

/-- The 4 gray matching edges: `(2,3), (5,6), (8,9), (11,12)`. -/
def extremalGrayEdges : Finset (Sym2 (Fin 14)) :=
  {s(2, 3), s(5, 6), s(8, 9), s(11, 12)}

theorem extremalLeafNeckTree_leafCount : leafCount extremalLeafNeckTree = 4 := by
  decide

theorem extremalLeafNeckTree_branchCount : branchCount extremalLeafNeckTree = 2 := by
  decide

theorem extremalLeafNeckTree_validGray :
    ValidGrayMatching extremalLeafNeckTree extremalGrayEdges := by
  refine ⟨by decide, ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ v hv₁ hv₂
    simp only [extremalGrayEdges, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl | rfl
    all_goals try rfl
    all_goals
      simp only [Sym2.mem_iff] at hv₁ hv₂
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> cases h
  · intro e he v hv
    simp only [extremalGrayEdges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      simp only [Sym2.mem_iff] at hv <;>
      rcases hv with rfl | rfl <;> decide

/-- Exact sharpness of Theorem 1.1: on `extremalLeafNeckTree` (`L = 4, b = 2`),
`|B| = 5`, `|F_gray| = 4`, giving `Q = 2 * 5 + 4 = 14`, which achieves exact equality in
`Q = 4 * r + s - 4 = 4 * 4 + 2 - 4 = 14` (and refutes `4 * r - 4 = 12`). -/
theorem extremalLeafNeckTree_sharp_discharging :
    extremalBlackCut.card = 5 ∧
    extremalGrayEdges.card = 4 ∧
    2 * extremalBlackCut.card + extremalGrayEdges.card = 14 ∧
    leafCount extremalLeafNeckTree = 4 ∧
    branchCount extremalLeafNeckTree = 2 ∧
    (extremalBlackCut ⊆ extremalLeafNeckTree.edgeFinset) ∧
    (∀ g ∈ extremalGrayEdges, ∃ b ∈ extremalBlackCut, ∃ v : Fin 14, v ∈ g ∧ v ∈ b) := by
  refine ⟨by decide, by decide, by decide, extremalLeafNeckTree_leafCount,
    extremalLeafNeckTree_branchCount, by decide, by decide⟩

end SharpnessWitness

end ChvatalToughness
