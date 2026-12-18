/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChvatalToughness
public import ChvatalToughness.PaperBridges
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Sanity tests for `ChvatalToughness`

Affirmative and negative tests for every definition of the Challenge, and a
hypothesis-satisfiability / binder-inhabitation witness (`∃ …, True` with the binders of the
theorem) for every compared theorem that has binders. `paper_leafage` and `paper_trace` are
witnessed in the cited form, without the `HuangTheorem1_1` hypothesis.
-/

@[expose] public section

namespace ChvatalToughness.Sanity
open ChvatalToughness Finset

/-! ## Fixtures -/

/-- The path `0 - 1 - 2 - 3`. -/
abbrev P4 : SimpleGraph (Fin 4) := graphOfEdgeList 4 [(0, 1), (1, 2), (2, 3)]

/-- The empty graph on three vertices. -/
abbrev E3 : SimpleGraph (Fin 3) := graphOfEdgeList 3 []

/-- The diamond-like graph: `K_4` minus the edge `{0, 1}`. -/
abbrev K4m : SimpleGraph (Fin 4) :=
  graphOfEdgeList 4 [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The single edge `0 - 1`. -/
abbrev K2 : SimpleGraph (Fin 2) := graphOfEdgeList 2 [(0, 1)]

theorem graphOfEdgeList_path_eq_pathGraph :
    graphOfEdgeList 4 [(0, 1), (1, 2), (2, 3)] = SimpleGraph.pathGraph 4 := by
  ext a b; rw [SimpleGraph.pathGraph_adj]; revert a b; decide

theorem graphOfEdgeList_edge_eq_pathGraph :
    graphOfEdgeList 2 [(0, 1)] = SimpleGraph.pathGraph 2 := by
  ext a b; rw [SimpleGraph.pathGraph_adj]; revert a b; decide

theorem graphOfEdgeList_path_isTree : (graphOfEdgeList 4 [(0, 1), (1, 2), (2, 3)]).IsTree := by
  rw [graphOfEdgeList_path_eq_pathGraph]; exact SimpleGraph.isTree_pathGraph.mpr (by decide)

theorem graphOfEdgeList_edge_isTree : (graphOfEdgeList 2 [(0, 1)]).IsTree := by
  rw [graphOfEdgeList_edge_eq_pathGraph]; exact SimpleGraph.isTree_pathGraph.mpr (by decide)

/-- Every induced single vertex of an edge-list graph is connected. -/
theorem graphOfEdgeList_induce_singleton_connected (n : ℕ) (edges : List (ℕ × ℕ))
    (w : Fin n) :
    ((graphOfEdgeList n edges).induce (({w} : Finset (Fin n)) : Set (Fin n))).Connected := by
  rw [Finset.coe_singleton, SimpleGraph.induce_singleton_eq_top]
  have : Nonempty ({w} : Set (Fin n)) := ⟨⟨w, Set.mem_singleton w⟩⟩
  exact SimpleGraph.connected_top

/-- An induced edge of an edge-list graph is connected. -/
theorem graphOfEdgeList_induce_pair_connected (n : ℕ) (edges : List (ℕ × ℕ)) {a b : Fin n}
    (h : (graphOfEdgeList n edges).Adj a b) :
    ((graphOfEdgeList n edges).induce (({a, b} : Finset (Fin n)) : Set (Fin n))).Connected := by
  rw [Finset.coe_pair]
  exact SimpleGraph.induce_pair_connected_of_adj h

/-- A base tree of the edgeless graph on three vertices with one gray edge: host path
`0 - 1 - 2 - 3`, `I = V`, `Q = {0}, {1, 2}, {3}`. -/
abbrev grayBT : BaseTree E3 where
  n := 4
  T := P4
  isTree := graphOfEdgeList_path_isTree
  card_ge_two := by decide
  I := {0, 1, 2}
  I_indep := by unfold IsIndepFinset; decide
  Q := fun x => if x = 0 then {0} else if x = 1 then {1, 2} else {3}
  Q_nonempty := by decide
  Q_conn := by
    intro x
    fin_cases x
    · exact graphOfEdgeList_induce_singleton_connected 4 _ 0
    · exact graphOfEdgeList_induce_pair_connected 4 _ (a := 1) (b := 2) (by decide)
    · exact graphOfEdgeList_induce_singleton_connected 4 _ 3
  I_disj := by decide
  I_card_le_two := by decide
  I_card_two_deg := by decide
  deg_le_two_in_I := by decide
  adj_of_inter := by decide
  adj_bridge := by decide

/-- A base tree of `K_4 - {0, 1}`: host edge `0 - 1`, `I = {0, 1}`, `Q 2 = Q 3 = {0, 1}`. -/
abbrev diamondBT : BaseTree K4m where
  n := 2
  T := K2
  isTree := graphOfEdgeList_edge_isTree
  card_ge_two := le_rfl
  I := {0, 1}
  I_indep := by unfold IsIndepFinset; decide
  Q := fun x => if x = 0 then {0} else if x = 1 then {1} else {0, 1}
  Q_nonempty := by decide
  Q_conn := by
    intro x
    fin_cases x
    · exact graphOfEdgeList_induce_singleton_connected 2 _ 0
    · exact graphOfEdgeList_induce_singleton_connected 2 _ 1
    · exact graphOfEdgeList_induce_pair_connected 2 _ (a := 0) (b := 1) (by decide)
    · exact graphOfEdgeList_induce_pair_connected 2 _ (a := 0) (b := 1) (by decide)
  I_disj := by decide
  I_card_le_two := by decide
  I_card_two_deg := by decide
  deg_le_two_in_I := by decide
  adj_of_inter := by decide
  adj_bridge := by decide

/-- The triangle represented on a one-node host tree. -/
def sampleRep : TreeRep (⊤ : SimpleGraph (Fin 3)) (⊥ : SimpleGraph (Fin 1)) where
  isTree := SimpleGraph.IsTree.of_subsingleton
  sub := fun _ => {0}
  sub_nonempty := fun _ => Finset.singleton_nonempty 0
  sub_conn := fun _ => by
    rw [Finset.coe_singleton, SimpleGraph.induce_singleton_eq_top]
    have : Nonempty ({0} : Set (Fin 1)) := ⟨⟨0, Set.mem_singleton 0⟩⟩
    exact SimpleGraph.connected_top
  adj_iff := by decide

/-- No Hamiltonian path joins two distinct vertices of a graph without edges. -/
theorem not_hasHamiltonianPathBetween_of_forall_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hno : ∀ x y, ¬G.Adj x y) {u v : V} (huv : u ≠ v) :
    ¬HasHamiltonianPathBetween G u v := by
  rintro ⟨p, -⟩
  cases p with
  | nil => exact huv rfl
  | cons h _ => exact hno _ _ h

/-- The edgeless generalized BBV graph with `ℓ = 1`, `c = 2`, `m = 3`, one interior vertex per
gadget and ports `0, 1` satisfies every field of `IsGenBBVGraph`. -/
theorem isGenBBVGraph_bot :
    IsGenBBVGraph (⊥ : SimpleGraph (GenBBVVert 1 2 3 fun _ => 1))
      (fun _ => (0 : Fin 2)) (fun _ => 1) where
  ell_pos := le_rfl
  c_ge_two := le_rfl
  m_ge := le_rfl
  w_pos := fun _ => le_rfl
  ports_ne := fun _ => by decide
  no_inter_W := fun _ _ _ _ _ h => h
  only_ports := fun _ _ _ h => h.elim
  no_ham_path := fun i =>
    not_hasHamiltonianPathBetween_of_forall_not_adj _
      (fun x y h => by cases x <;> cases y <;> exact h) (by decide)

/-- The choice of the loops `{2}` and `{3}` on every host edge of `diamondBT`. -/
abbrev diamondM :
    Sym2 (Fin diamondBT.n) → Finset (Finset {x : Fin 4 // x ∈ diamondBT.U \ ∅}) :=
  fun _ => {{⟨2, by decide⟩}, {⟨3, by decide⟩}}

/-- The `2`-SDR of `diamondBT`: the loops `{2}` and `{3}` on the host edge. -/
theorem hasQSDR_diamond :
    HasQSDR (diamondBT.hypergraphSystem ∅)
      (fun e => if e ∈ diamondBT.E_gray then 1 else 2) := by
  refine ⟨diamondM, by decide, ?_, by decide⟩
  intro e _
  rw [Finset.coe_pair]
  refine Set.pairwise_pair.mpr fun _ => ⟨?_, ?_⟩ <;> decide

/-! ## Hypothesis-satisfiability witnesses -/

theorem paper_discharge_nonvacuous :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (T : SimpleGraph W)
      (_ : DecidableRel T.Adj) (_ : T.IsTree) (_ : 2 ≤ Fintype.card W)
      (E_gray B F_gray : Finset (Sym2 W)) (_ : ValidGrayMatching T E_gray)
      (_ : B ⊆ T.edgeFinset) (_ : B.Nonempty) (_ : F_gray ⊆ E_gray)
      (_ : ∀ g ∈ F_gray, ∃ b ∈ B, ∃ v : W, v ∈ g ∧ v ∈ b), True :=
  ⟨Fin 4, inferInstance, inferInstance, P4, inferInstance, graphOfEdgeList_path_isTree,
    by simp, {s(1, 2)}, {s(0, 1)}, {s(1, 2)},
    ⟨by decide, by unfold IsEdgeMatching; decide, by decide⟩,
    by decide, by decide, Finset.Subset.refl _, by decide, trivial⟩

theorem paper_chordal_not_fractional_nonvacuous : ∃ (ε : ℚ) (_ : 0 < ε), True :=
  ⟨1, one_pos, trivial⟩

theorem paper_chordalBBV_nonvacuous : ∃ (ℓ _m : ℕ) (_ : 1 ≤ ℓ), True :=
  ⟨1, 3, le_rfl, trivial⟩

theorem paper_bbvL_sep_nonvacuous :
    ∃ (ℓ m : ℕ) (_ : 1 ≤ ℓ) (_ : 2 * ℓ + 1 ≤ m), True :=
  ⟨1, 3, le_rfl, le_rfl, trivial⟩

/-- `paper_bbv_orders` has no binders of its own; this witnesses the hypothesis
`IsGenBBVGraph G portU portV` of its first conjunct. -/
theorem paper_bbv_orders_nonvacuous :
    ∃ (ℓ c m : ℕ) (wSize : Fin m → ℕ) (G : SimpleGraph (GenBBVVert ℓ c m wSize))
      (portU portV : Fin m → Fin c) (_ : IsGenBBVGraph G portU portV), True :=
  ⟨1, 2, 3, fun _ => 1, ⊥, fun _ => 0, fun _ => 1, isGenBBVGraph_bot, trivial⟩

theorem paper_gadget_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph V) (u v : V)
      (_ : u ≠ v) (_ : 3 ≤ Fintype.card V) (_ : ¬HasHamiltonianPathBetween H u v), True :=
  ⟨Fin 3, inferInstance, inferInstance, ⊥, 0, 1, by decide, by simp,
    not_hasHamiltonianPathBetween_of_forall_not_adj _ (fun _ _ h => h) (by decide), trivial⟩

theorem paper_split_nonvacuous : ∃ (ℓ : ℕ) (_ : 1 ≤ ℓ), True :=
  ⟨1, le_rfl, trivial⟩

theorem exists_reduced_treeRep_nonvacuous :
    ∃ (V : Type) (W : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype W)
      (_ : DecidableEq W) (G : SimpleGraph V) (T : SimpleGraph W) (_ : DecidableRel T.Adj)
      (_ : TreeRep G T), True :=
  ⟨Fin 3, Fin 1, inferInstance, inferInstance, inferInstance, inferInstance, ⊤, ⊥,
    inferInstance, sampleRep, trivial⟩

theorem paper_lem_hall_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (_ : BaseTree G), True :=
  ⟨Fin 3, inferInstance, inferInstance, E3, inferInstance, grayBT, trivial⟩

/-- `grayBT` upgraded to a `ChordalBaseTree` witness on the edgeless 3-vertex graph `E3`. -/
abbrev grayChordalBT : ChordalBaseTree E3 where
  bt := grayBT
  chordal := ⟨fun x => x.val, fun _ _ h => Fin.ext h, by
    intro u v w huv
    exact absurd huv (by revert u v; decide)⟩
  not_complete := ⟨0, 1, by decide, by decide⟩

theorem paper_lem_hall_chordal_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (_ : ChordalBaseTree G), True :=
  ⟨Fin 3, inferInstance, inferInstance, E3, inferInstance, grayChordalBT, trivial⟩

theorem sdr_gives_isHamiltonian_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (bt : BaseTree G) (_ : 3 ≤ Fintype.card V)
      (_ : HasQSDR (bt.hypergraphSystem ∅) fun e => if e ∈ bt.E_gray then 1 else 2), True :=
  ⟨Fin 4, inferInstance, inferInstance, K4m, inferInstance, diamondBT, by simp,
    hasQSDR_diamond, trivial⟩

/-- Cited form: the `HuangTheorem1_1` hypothesis is the cited citation and is dropped. -/
theorem paper_leafage_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (W : Type) (_ : Fintype W)
      (_ : DecidableEq W) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (T₀ : SimpleGraph W)
      (_ : DecidableRel T₀.Adj) (_ : TreeRep G T₀) (_ : 3 ≤ Fintype.card V), True :=
  ⟨Fin 3, inferInstance, inferInstance, Fin 1, inferInstance, inferInstance, ⊤, inferInstance,
    ⊥, inferInstance, sampleRep, by simp, trivial⟩

/-- Cited form: the `HuangTheorem1_1` hypothesis is the cited citation and is dropped. -/
theorem paper_trace_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (W : Type) (_ : Fintype W)
      (_ : DecidableEq W) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (T₀ : SimpleGraph W)
      (_ : DecidableRel T₀.Adj) (_ : TreeRep G T₀) (_ : 1 ≤ Fintype.card V), True :=
  ⟨Fin 3, inferInstance, inferInstance, Fin 1, inferInstance, inferInstance, ⊤, inferInstance,
    ⊥, inferInstance, sampleRep, by simp, trivial⟩

theorem paper_sharp_discharging_nonvacuous : ∃ (L : ℕ) (_ : 3 ≤ L), True :=
  ⟨3, le_rfl, trivial⟩

theorem paper_hybrid_nonvacuous :
    ∃ (ℓ a b : ℕ) (_ : 1 ≤ ℓ) (_ : a + b = 2 * ℓ + 1), True :=
  ⟨1, 3, 0, le_rfl, rfl, trivial⟩


/-! ## Basic definitions -/

theorem edgeListAdjBool_affirm : edgeListAdjBool [(0, 1)] 1 0 = true := by decide

theorem edgeListAdjBool_negate : edgeListAdjBool [(0, 0)] 0 0 ≠ true := by decide

theorem graphOfEdgeList_affirm : (graphOfEdgeList 3 [(0, 1), (1, 2)]).Adj 2 1 := by decide

theorem graphOfEdgeList_negate : ¬(graphOfEdgeList 3 [(0, 1), (1, 2)]).Adj 0 2 := by decide

theorem numComponents_affirm : numComponents (⊤ : SimpleGraph (Fin 3)) = 1 :=
  numComponents_eq_one_of_connected SimpleGraph.connected_top

theorem numComponents_negate : numComponents (⊥ : SimpleGraph (Fin 2)) ≠ 1 := fun h =>
  absurd (SimpleGraph.reachable_bot.mp ((connected_of_numComponents_eq_one h).preconnected 0 1))
    (by decide)

theorem compAfterDelete_affirm : compAfterDelete path3Graph {1} = 2 := by
  have h := compAfterDelete_compl_indep (G := path3Graph) (I := {0, 2})
    (by unfold IsIndepFinset path3Graph; decide)
  have hc : ({0, 2} : Finset (Fin 3))ᶜ = {1} := by decide
  rw [hc] at h; rw [h]; decide

theorem compAfterDelete_negate : compAfterDelete path3Graph {1} ≠ 1 := by
  rw [compAfterDelete_affirm]; decide

theorem isSeparatingSet_affirm : IsSeparatingSet path3Graph {1} := compAfterDelete_affirm.ge

theorem isSeparatingSet_negate : ¬IsSeparatingSet path3Graph {0, 1} := fun h => by
  have hle := compAfterDelete_add_card_le path3Graph {0, 1}
  have hc : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  unfold IsSeparatingSet at h
  rw [hc, Fintype.card_fin] at hle
  omega

theorem isIndepFinset_affirm : IsIndepFinset path3Graph {0, 2} := by
  unfold IsIndepFinset path3Graph; decide

theorem isIndepFinset_negate : ¬IsIndepFinset path3Graph {0, 1} := by
  unfold IsIndepFinset path3Graph; decide

theorem isTough_affirm : IsTough path3Graph (1 / 2) := path3Graph_witness.2.1

theorem isTough_negate : ¬IsTough path3Graph 1 := fun h => by
  have := path3Graph_witness.2.2 1 h
  norm_num at this

/-! ## Hamiltonicity -/

theorem hasHamiltonianPathBetween_affirm :
    HasHamiltonianPathBetween (⊤ : SimpleGraph (Fin 2)) 0 1 :=
  ⟨.cons (by decide) .nil, by unfold SimpleGraph.Walk.IsHamiltonian; decide⟩

theorem hasHamiltonianPathBetween_negate :
    ¬HasHamiltonianPathBetween (⊥ : SimpleGraph (Fin 2)) 0 1 :=
  not_hasHamiltonianPathBetween_of_forall_not_adj _ (fun _ _ h => h) (by decide)

theorem isHamiltonConnected_affirm : IsHamiltonConnected (⊤ : SimpleGraph (Fin 2)) := by
  intro u v huv
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · exact hasHamiltonianPathBetween_affirm
  · exact ⟨.cons (by decide) .nil, by unfold SimpleGraph.Walk.IsHamiltonian; decide⟩
  · exact absurd rfl huv

theorem isHamiltonConnected_negate : ¬IsHamiltonConnected (⊥ : SimpleGraph (Fin 2)) := fun h =>
  hasHamiltonianPathBetween_negate (h 0 1 (by decide))

theorem hasHamiltonianPath_affirm : HasHamiltonianPath (⊤ : SimpleGraph (Fin 2)) :=
  ⟨0, 1, hasHamiltonianPathBetween_affirm⟩

theorem hasHamiltonianPath_negate : ¬HasHamiltonianPath (⊥ : SimpleGraph (Fin 2)) := by
  rintro ⟨u, v, p, hp⟩
  cases p with
  | nil =>
    have h1 := hp (if u = 0 then 1 else 0)
    revert h1; fin_cases u <;> decide
  | cons h _ => exact h

/-! ## Subtour-elimination polytope -/

theorem crosses_affirm : crosses ({0} : Finset (Fin 2)) s(0, 1) = true := by decide

theorem crosses_negate : crosses ({0, 1} : Finset (Fin 2)) s(0, 1) ≠ true := by decide

/-- With unit weights the cut weight is the number of crossing edges. -/
theorem cutWeight_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) :
    cutWeight G (fun _ => 1) U = (G.edgeFinset.filter (fun e => crosses U e = true)).card := by
  unfold cutWeight; rw [sum_const, nsmul_eq_mul, mul_one]

theorem cutWeight_affirm : cutWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => 1) {0} = 1 := by
  rw [cutWeight_one]
  have hc : ((⊤ : SimpleGraph (Fin 2)).edgeFinset.filter
      (fun e => crosses ({0} : Finset (Fin 2)) e = true)).card = 1 := by decide
  rw [hc]; norm_num

theorem cutWeight_negate : cutWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => 1) univ ≠ 1 := by
  rw [cutWeight_one]
  have hc : ((⊤ : SimpleGraph (Fin 2)).edgeFinset.filter
      (fun e => crosses (univ : Finset (Fin 2)) e = true)).card = 0 := by decide
  rw [hc]; norm_num

theorem fracDeg_affirm : fracDeg (⊤ : SimpleGraph (Fin 2)) (fun _ => 3) 0 = 3 := by
  unfold fracDeg
  rw [sum_const, SimpleGraph.card_incidenceFinset_eq_degree]
  have hd : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by decide
  rw [hd, one_smul]

theorem fracDeg_negate : fracDeg (⊥ : SimpleGraph (Fin 2)) (fun _ => 3) 0 ≠ 3 := by
  unfold fracDeg
  rw [sum_const, SimpleGraph.card_incidenceFinset_eq_degree]
  have hd : (⊥ : SimpleGraph (Fin 2)).degree 0 = 0 := by decide
  rw [hd, zero_smul]; norm_num

theorem totalWeight_affirm : totalWeight (⊤ : SimpleGraph (Fin 3)) (fun _ => 1) = 3 := by
  unfold totalWeight
  rw [sum_const, nsmul_eq_mul, mul_one]
  have hc : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  rw [hc]; norm_num

theorem totalWeight_negate : totalWeight (⊤ : SimpleGraph (Fin 3)) (fun _ => 1) ≠ 2 := by
  rw [totalWeight_affirm]; norm_num

/-- Every proper nonempty cut of the triangle is crossed by two edges. -/
theorem triangle_cut_card (U : Finset (Fin 3)) (h1 : U.Nonempty) (h2 : U ≠ univ) :
    2 ≤ ((⊤ : SimpleGraph (Fin 3)).edgeFinset.filter (fun e => crosses U e = true)).card := by
  revert U; decide

theorem isUnboundedSEP_affirm : IsUnboundedSEP (⊤ : SimpleGraph (Fin 3)) (fun _ => 1) :=
  ⟨fun _ _ => zero_le_one, fun U h1 h2 => by
    rw [cutWeight_one]; exact_mod_cast triangle_cut_card U h1 h2⟩

theorem isUnboundedSEP_negate : ¬IsUnboundedSEP (⊤ : SimpleGraph (Fin 2)) (fun _ => 1) :=
  fun h => by
    have h2 := h.2 {0} (by decide) (by decide)
    rw [cutWeight_affirm] at h2
    norm_num at h2

theorem isBoundedSEP_affirm : IsBoundedSEP (⊤ : SimpleGraph (Fin 3)) (fun _ => 1) :=
  ⟨isUnboundedSEP_affirm, fun _ _ => le_rfl⟩

theorem isBoundedSEP_negate : ¬IsBoundedSEP (⊤ : SimpleGraph (Fin 2)) (fun _ => 2) := fun h => by
  have := h.2 s(0, 1) (by decide)
  norm_num at this

theorem isSEPPolytope_affirm : IsSEPPolytope (⊤ : SimpleGraph (Fin 3)) (fun _ => 1) :=
  ⟨isBoundedSEP_affirm, fun v => by
    unfold fracDeg
    rw [sum_const, SimpleGraph.card_incidenceFinset_eq_degree, nsmul_eq_mul, mul_one]
    have hd : (⊤ : SimpleGraph (Fin 3)).degree v = 2 := by revert v; decide
    rw [hd]; norm_num⟩

theorem isSEPPolytope_negate : ¬IsSEPPolytope (⊤ : SimpleGraph (Fin 4)) (fun _ => 1) :=
  fun h => by
    have h0 := h.2 0
    unfold fracDeg at h0
    rw [sum_const, SimpleGraph.card_incidenceFinset_eq_degree, nsmul_eq_mul, mul_one] at h0
    have hd : (⊤ : SimpleGraph (Fin 4)).degree 0 = 3 := by decide
    rw [hd] at h0; norm_num at h0

/-! ## Trees, leaves and gray matchings -/

theorem leafCount_affirm : leafCount P4 = 2 := by decide

theorem leafCount_negate : leafCount P4 ≠ 3 := by decide

theorem branchCount_affirm : branchCount (graphOfEdgeList 4 [(0, 1), (0, 2), (0, 3)]) = 1 := by
  decide

theorem branchCount_negate : branchCount P4 ≠ 1 := by decide

theorem edgeSubsetDeg_affirm :
    edgeSubsetDeg ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 4))) 1 = 2 := by decide

theorem edgeSubsetDeg_negate :
    edgeSubsetDeg ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 4))) 3 ≠ 1 := by decide

theorem leafIncidence_affirm : leafIncidence P4 {s(0, 1)} = 1 := by decide

theorem leafIncidence_negate : leafIncidence P4 {s(1, 2)} ≠ 1 := by decide

theorem activeCompCount_affirm : activeCompCount P4 ∅ = 1 :=
  activeCompCount_empty graphOfEdgeList_path_isTree (by simp)

theorem activeCompCount_negate : activeCompCount P4 ∅ ≠ 2 := by
  rw [activeCompCount_affirm]; decide

theorem inactiveCompCount_affirm : inactiveCompCount P4 ∅ = 0 := by
  have hdeg : ∀ w : Fin 4, P4.degree w ≤ 2 := by decide
  unfold inactiveCompCount
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun ⟨c, hc⟩ => ?_⟩
  revert hc
  refine c.ind fun v hv => ?_
  have h3 := hv v SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  have := hdeg v
  omega

theorem inactiveCompCount_negate : inactiveCompCount P4 ∅ ≠ 1 := by
  rw [inactiveCompCount_affirm]; decide

theorem isEdgeMatching_affirm : IsEdgeMatching ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) := by
  unfold IsEdgeMatching; decide

theorem isEdgeMatching_negate :
    ¬IsEdgeMatching ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 4))) := by
  unfold IsEdgeMatching; decide

theorem validGrayMatching_affirm : ValidGrayMatching P4 {s(1, 2)} :=
  ⟨by decide, by unfold IsEdgeMatching; decide, by decide⟩

theorem validGrayMatching_negate : ¬ValidGrayMatching P4 {s(0, 1)} := fun h =>
  absurd (h.endpoints_deg_two s(0, 1) (by simp) 0 (by simp)) (by decide)

/-! ## Fixed graphs and gadgets -/

theorem petersenEdges_affirm : petersenEdges.length = 15 := by decide

theorem petersenEdges_negate : (0, 2) ∉ petersenEdges := by decide

theorem petersenGraph_affirm : petersenGraph.Adj 0 5 := by decide

theorem petersenGraph_negate : ¬petersenGraph.Adj 0 2 := by decide

theorem bbvGadgetMEdges_affirm : bbvGadgetMEdges.length = 12 := by decide

theorem bbvGadgetMEdges_negate : (0, 3) ∉ bbvGadgetMEdges := by decide

theorem bbvGadgetM_affirm : bbvGadgetM.Adj 0 1 := by decide

theorem bbvGadgetM_negate : ¬bbvGadgetM.Adj 0 3 := by decide

theorem bbvGadgetLEdges_affirm : bbvGadgetLEdges.length = 12 := by decide

theorem bbvGadgetLEdges_negate : (0, 1) ∉ bbvGadgetLEdges := by decide

theorem bbvGadgetL_affirm : bbvGadgetL.Adj 0 3 := by decide

theorem bbvGadgetL_negate : ¬bbvGadgetL.Adj 0 1 := by decide

theorem omegaPrime_affirm : 1 ≤ omegaPrime (⊥ : SimpleGraph (Fin 3)) 0 1 ∅ :=
  card_le_omegaPrime_of_adj_eq (H := ⊥) (u := 0) (v := 1) (S₀ := ∅) (fun x => x.1)
    (fun _ _ h => False.elim h) {2}
    (fun x hx => by rcases hx with h | h <;> simp [h])
    (fun b hb => ⟨⟨2, by simp⟩, (Finset.mem_singleton.mp hb).symm⟩)

theorem omegaPrime_negate : omegaPrime bbvGadgetM 0 1 univ ≠ 1 := by
  have := omegaPrime_add_card_le bbvGadgetM 0 1 univ
  rw [card_univ, Fintype.card_fin] at this
  omega

theorem bbvInteriorCutCond_affirm : BBVInteriorCutCond bbvGadgetL 0 1 :=
  bbvGadgetL_interior_cut_cond

theorem bbvInteriorCutCond_negate : ¬BBVInteriorCutCond bbvGadgetM 0 1 :=
  bbvGadgetM_violates_cut_cond

/-! ## Vertex types -/

theorem genBBVVert_affirm : Fintype.card (GenBBVVert 1 2 3 fun _ => 1) = 6 := by simp

theorem genBBVVert_negate : Fintype.card (GenBBVVert 1 2 3 fun _ => 1) ≠ 7 := by simp

theorem localGadgetVert_affirm : Fintype.card (LocalGadgetVert 3) = 5 := by simp

theorem localGadgetVert_negate : Fintype.card (LocalGadgetVert 3) ≠ 3 := by simp

theorem bbvLVert_affirm : Fintype.card (BBVLVert 1 3) = 25 := by simp

theorem bbvLVert_negate : Fintype.card (BBVLVert 1 3) ≠ 24 := by simp

theorem chordalBBVVert_affirm : Fintype.card (ChordalBBVVert 1 3) = 22 := by simp

theorem chordalBBVVert_negate : Fintype.card (ChordalBBVVert 1 3) ≠ 25 := by simp

theorem chvatalSplitVert_affirm : Fintype.card (ChvatalSplitVert 1) = 7 := by simp

theorem chvatalSplitVert_negate : Fintype.card (ChvatalSplitVert 1) ≠ 6 := by simp

theorem hybridVert_affirm : Fintype.card (HybridVert 1 1 1) = 10 := by simp

theorem hybridVert_negate : Fintype.card (HybridVert 1 1 1) ≠ 9 := by simp

theorem hybridTreeVert_affirm : Fintype.card (HybridTreeVert 1 1) = 6 := by simp

theorem hybridTreeVert_negate : Fintype.card (HybridTreeVert 1 1) ≠ 5 := by simp

theorem sp1Vert_affirm : Fintype.card (Sp1Vert 0) = 7 := by simp

theorem sp1Vert_negate : Fintype.card (Sp1Vert 0) ≠ 4 := by simp

/-! ## Generalized BBV graphs -/

theorem localToGen_affirm :
    localToGen (ℓ := 1) (c := 2) (m := 3) (wSize := fun _ => 1) (fun _ => 0) (fun _ => 1) 0
      (.inl true) = .inr (.inl 1) := rfl

theorem localToGen_negate :
    localToGen (ℓ := 1) (c := 2) (m := 3) (wSize := fun _ => 1) (fun _ => 0) (fun _ => 1) 0
      (.inl true) ≠ .inr (.inl 0) := by decide

theorem localGadgetGraph_affirm :
    (localGadgetGraph (⊤ : SimpleGraph (GenBBVVert 1 2 3 fun _ => 1)) (fun _ => 0)
      (fun _ => 1) 0).Adj (.inl false) (.inr ⟨0, by decide⟩) := by
  show (⊤ : SimpleGraph (GenBBVVert 1 2 3 fun _ => 1)).Adj (.inr (.inl 0))
    (.inr (.inr ⟨0, ⟨0, by decide⟩⟩))
  decide

theorem localGadgetGraph_negate :
    ¬(localGadgetGraph (⊤ : SimpleGraph (GenBBVVert 1 2 3 fun _ => 1)) (fun _ => 0)
      (fun _ => 1) 0).Adj (.inl false) (.inl true) := fun h => h

theorem isGenBBVGraph_affirm :
    IsGenBBVGraph (⊥ : SimpleGraph (GenBBVVert 1 2 3 fun _ => 1))
      (fun _ => (0 : Fin 2)) (fun _ => 1) :=
  isGenBBVGraph_bot

theorem isGenBBVGraph_negate :
    ¬IsGenBBVGraph (⊥ : SimpleGraph (GenBBVVert 1 2 2 fun _ => 1))
      (fun _ => (0 : Fin 2)) (fun _ => 1) := fun h =>
  absurd h.m_ge (by decide)

/-! ## Graph families -/

theorem bbvLAdj_affirm : bbvLAdj 1 3 (.inr (0, 0)) (.inr (1, 1)) :=
  (by decide : (bbvLGraph 1 3).Adj (.inr (0, 0)) (.inr (1, 1)))

theorem bbvLAdj_negate : ¬bbvLAdj 1 3 (.inr (0, 2)) (.inr (1, 1)) :=
  (by decide : ¬(bbvLGraph 1 3).Adj (.inr (0, 2)) (.inr (1, 1)))

theorem bbvLGraph_affirm : (bbvLGraph 1 3).Adj (.inl 0) (.inr (0, 5)) := by decide

theorem bbvLGraph_negate : ¬(bbvLGraph 1 3).Adj (.inr (0, 2)) (.inr (1, 1)) := by decide

theorem chordalBBVAdj_affirm : chordalBBVAdj 1 3 (.inr (0, 0)) (.inr (1, 1)) :=
  (by decide : (ChordalBBV 1 3).Adj (.inr (0, 0)) (.inr (1, 1)))

theorem chordalBBVAdj_negate : ¬chordalBBVAdj 1 3 (.inr (0, 3)) (.inr (0, 5)) :=
  (by decide : ¬(ChordalBBV 1 3).Adj (.inr (0, 3)) (.inr (0, 5)))

theorem chordalBBV_affirm : (ChordalBBV 1 3).Adj (.inl 0) (.inr (2, 6)) := by decide

theorem chordalBBV_negate : ¬(ChordalBBV 1 3).Adj (.inr (0, 3)) (.inr (0, 5)) := by decide

theorem chvatalSplitAdj_affirm : chvatalSplitAdj 1 (.inr (.inl 0)) (.inr (.inr 0)) :=
  (by decide : (ChvatalSplit 1).Adj (.inr (.inl 0)) (.inr (.inr 0)))

theorem chvatalSplitAdj_negate : ¬chvatalSplitAdj 1 (.inr (.inr 0)) (.inr (.inr 1)) :=
  (by decide : ¬(ChvatalSplit 1).Adj (.inr (.inr 0)) (.inr (.inr 1)))

theorem chvatalSplit_affirm : (ChvatalSplit 1).Adj (.inl 0) (.inr (.inr 2)) := by decide

theorem chvatalSplit_negate : ¬(ChvatalSplit 1).Adj (.inr (.inl 0)) (.inr (.inr 1)) := by decide

theorem hybridAdj_affirm :
    @hybridAdj 1 1 1 (.inr (.inl (0, 0))) (.inr (.inr (0, 0))) :=
  (by decide : (HybridGraph 1 1 1).Adj (.inr (.inl (0, 0))) (.inr (.inr (0, 0))))

theorem hybridAdj_negate :
    ¬@hybridAdj 1 1 1 (.inr (.inr (0, 1))) (.inr (.inl (0, 0))) :=
  (by decide : ¬(HybridGraph 1 1 1).Adj (.inr (.inr (0, 1))) (.inr (.inl (0, 0))))

theorem hybridGraph_affirm : (HybridGraph 1 1 1).Adj (.inr (.inr (0, 0))) (.inr (.inr (0, 1))) := by
  decide

theorem hybridGraph_negate :
    ¬(HybridGraph 1 1 1).Adj (.inr (.inl (0, 3))) (.inr (.inl (0, 5))) := by decide

theorem hybridTreeAdj_affirm : @hybridTreeAdj 1 1 (.inl ()) (.inr (.inl (0, 0))) :=
  (by decide : (HybridHostTree 1 1).Adj (.inl ()) (.inr (.inl (0, 0))))

theorem hybridTreeAdj_negate : ¬@hybridTreeAdj 1 1 (.inl ()) (.inr (.inl (0, 1))) :=
  (by decide : ¬(HybridHostTree 1 1).Adj (.inl ()) (.inr (.inl (0, 1))))

theorem hybridHostTree_affirm :
    (HybridHostTree 1 1).Adj (.inr (.inl (0, 2))) (.inr (.inl (0, 3))) := by decide

theorem hybridHostTree_negate : ¬(HybridHostTree 1 1).Adj (.inr (.inr 0)) (.inr (.inr 0)) := by
  decide

theorem sharpBranchOf_affirm : sharpBranchOf 5 (by norm_num) 2 = ⟨1, by decide⟩ := rfl

theorem sharpBranchOf_negate : sharpBranchOf 5 (by norm_num) 2 ≠ ⟨0, by decide⟩ := by decide

theorem sharpTreeAdj_affirm : sharpTreeAdj 3 le_rfl (.inl ⟨0, by decide⟩) (.inr (0, 0)) :=
  (by decide : (sharpTree 3 le_rfl).Adj (.inl ⟨0, by decide⟩) (.inr (0, 0)))

theorem sharpTreeAdj_negate : ¬sharpTreeAdj 3 le_rfl (.inr (0, 0)) (.inr (1, 1)) :=
  (by decide : ¬(sharpTree 3 le_rfl).Adj (.inr (0, 0)) (.inr (1, 1)))

theorem sharpTree_affirm : (sharpTree 3 le_rfl).Adj (.inr (0, 1)) (.inr (0, 2)) := by decide

theorem sharpTree_negate : ¬(sharpTree 3 le_rfl).Adj (.inl ⟨0, by decide⟩) (.inr (0, 1)) := by
  decide

theorem sp1Adj_affirm : sp1Adj 0 (.inl 0) (.inr 1) :=
  (by decide : (sp1Family 0).Adj (.inl 0) (.inr 1))

theorem sp1Adj_negate : ¬sp1Adj 0 (.inl 0) (.inr 2) :=
  (by decide : ¬(sp1Family 0).Adj (.inl 0) (.inr 2))

theorem sp1Family_affirm : (sp1Family 0).Adj (.inr 0) (.inr 3) := by decide

theorem sp1Family_negate : ¬(sp1Family 0).Adj (.inl 0) (.inl 1) := by decide

theorem path3Graph_affirm : path3Graph.Adj 0 1 := by decide

theorem path3Graph_negate : ¬path3Graph.Adj 0 2 := by decide

theorem path4Graph_affirm : path4Graph.Adj 2 3 := by decide

theorem path4Graph_negate : ¬path4Graph.Adj 0 3 := by decide

theorem k23Graph_affirm : k23Graph.Adj 0 4 := by decide

theorem k23Graph_negate : ¬k23Graph.Adj 0 1 := by decide

theorem w6Graph_affirm : w6Graph.Adj 4 5 := by decide

theorem w6Graph_negate : ¬w6Graph.Adj 2 3 := by decide

theorem hybridTableRow_affirm :
    (hybridTableRow 9).1 = (2, 4, 1) ∧ (hybridTableRow 9).2.1 = 32 ∧
      (hybridTableRow 9).2.2 = 3 / 2 :=
  ⟨rfl, rfl, rfl⟩

theorem hybridTableRow_negate : (hybridTableRow 9).2.2 ≠ 1 := by
  rw [show (hybridTableRow 9).2.2 = 3 / 2 from rfl]; norm_num

theorem hasPerfectEliminationOrdering_affirm :
    HasPerfectEliminationOrdering (ChordalBBV 1 3) :=
  chordalBBV_hasPEO 1 3

/-- The 4-cycle has no perfect elimination ordering: its first vertex has two nonadjacent
later neighbors. -/
theorem hasPerfectEliminationOrdering_negate :
    ¬HasPerfectEliminationOrdering (graphOfEdgeList 4 [(0, 1), (1, 2), (2, 3), (3, 0)]) := by
  rintro ⟨rank, hinj, h⟩
  obtain ⟨u, -, hu⟩ := Finset.exists_min_image univ rank univ_nonempty
  have hlt : ∀ x, x ≠ u → rank u < rank x := fun x hx =>
    lt_of_le_of_ne (hu x (mem_univ x)) (fun he => hx (hinj he).symm)
  fin_cases u
  · exact absurd (h _ 1 3 (by decide) (by decide) (by decide) (hlt 1 (by decide))
      (hlt 3 (by decide))) (by decide)
  · exact absurd (h _ 0 2 (by decide) (by decide) (by decide) (hlt 0 (by decide))
      (hlt 2 (by decide))) (by decide)
  · exact absurd (h _ 1 3 (by decide) (by decide) (by decide) (hlt 1 (by decide))
      (hlt 3 (by decide))) (by decide)
  · exact absurd (h _ 0 2 (by decide) (by decide) (by decide) (hlt 0 (by decide))
      (hlt 2 (by decide))) (by decide)

theorem isKConnected_affirm : IsKConnected (⊤ : SimpleGraph (Fin 3)) 1 := by
  refine ⟨by simp, fun S hS => ?_⟩
  obtain rfl : S = ∅ := Finset.card_eq_zero.mp (by omega)
  have : Nonempty ↥((↑(∅ : Finset (Fin 3)) : Set (Fin 3))ᶜ) := ⟨⟨0, by simp⟩⟩
  rw [show (⊤ : SimpleGraph (Fin 3)) = SimpleGraph.completeGraph (Fin 3) from rfl,
    SimpleGraph.induce_top]
  exact SimpleGraph.connected_top

theorem isKConnected_negate : ¬IsKConnected path3Graph 2 := fun h => by
  have h1 : compAfterDelete path3Graph {1} = 1 :=
    numComponents_eq_one_of_connected (h.2 {1} (by decide))
  rw [compAfterDelete_affirm] at h1
  exact absurd h1 (by decide)

/-! ## Tree representations and base trees -/

theorem treeRep_affirm :
    Nonempty (TreeRep (⊤ : SimpleGraph (Fin 3)) (⊥ : SimpleGraph (Fin 1))) :=
  ⟨sampleRep⟩

/-- Two nonadjacent vertices cannot both own subtrees of a one-node host tree. -/
theorem treeRep_negate :
    ¬Nonempty (TreeRep (⊥ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 1))) := by
  rintro ⟨rep⟩
  obtain ⟨a, ha⟩ := rep.sub_nonempty 0
  obtain ⟨b, hb⟩ := rep.sub_nonempty 1
  rw [Subsingleton.elim b a] at hb
  exact (rep.adj_iff 0 1 (by decide)).mpr (Finset.not_disjoint_iff.mpr ⟨a, ha, hb⟩)

theorem treeRep_bag_affirm : TreeRep.bag sampleRep 0 = univ := by decide

theorem treeRep_bag_negate : TreeRep.bag sampleRep 0 ≠ ∅ := by decide

theorem baseTree_affirm : Nonempty (BaseTree E3) := ⟨grayBT⟩

/-- A base tree needs a vertex of `I` at every leaf of its host tree, so the empty graph on no
vertices has none. -/
theorem baseTree_negate : ¬Nonempty (BaseTree (⊥ : SimpleGraph (Fin 0))) := by
  rintro ⟨bt⟩
  have : Nontrivial (Fin bt.n) := Fin.nontrivial_iff_two_le.mpr bt.card_ge_two
  obtain ⟨w, hw⟩ := bt.isTree.exists_vert_degree_one_of_nontrivial
  obtain ⟨i, -, -⟩ := bt.deg_le_two_in_I w ((le_of_eq hw).trans (by norm_num))
  exact i.elim0

theorem chordalBaseTree_affirm : Nonempty (ChordalBaseTree E3) := ⟨grayChordalBT⟩

/-- A complete graph fails the non-completeness field of `ChordalBaseTree`. -/
theorem chordalBaseTree_negate_complete :
    ¬Nonempty (ChordalBaseTree (⊤ : SimpleGraph (Fin 3))) := by
  rintro ⟨cbt⟩
  rcases cbt.not_complete with ⟨x, y, hxy, hna⟩
  exact hna hxy

/-- Six-vertex non-chordal graph (`K_3` on `{0,1,2}`, `K_3` on `{3,4,5}`, cross edges `(1,4)` and
`(2,5)`) inducing the chordless 4-cycle `1 - 2 - 5 - 4 - 1`: admits an abstract `BaseTree` yet
fails `ChordalBaseTree`. -/
abbrev C4Bridge6 : SimpleGraph (Fin 6) :=
  graphOfEdgeList 6 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (1, 4), (2, 5)]

theorem chordalBaseTree_negate_nonchordal : ¬Nonempty (ChordalBaseTree C4Bridge6) := by
  rintro ⟨cbt⟩
  rcases cbt.chordal with ⟨rank, hinj, h⟩
  let S : Finset (Fin 6) := {1, 2, 4, 5}
  have hSne : S.Nonempty := ⟨1, by decide⟩
  obtain ⟨u, huS, hu⟩ := Finset.exists_min_image S rank hSne
  have hlt : ∀ x ∈ S, x ≠ u → rank u < rank x := fun x hx hxu =>
    lt_of_le_of_ne (hu x hx) (fun he => hxu (hinj he).symm)
  have hcases : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 := by
    simpa [S] using huS
  rcases hcases with rfl | rfl | rfl | rfl
  · exact absurd (h 1 2 4 (by decide) (by decide) (by decide)
      (hlt 2 (by decide) (by decide)) (hlt 4 (by decide) (by decide))) (by decide)
  · exact absurd (h 2 1 5 (by decide) (by decide) (by decide)
      (hlt 1 (by decide) (by decide)) (hlt 5 (by decide) (by decide))) (by decide)
  · exact absurd (h 4 1 5 (by decide) (by decide) (by decide)
      (hlt 1 (by decide) (by decide)) (hlt 5 (by decide) (by decide))) (by decide)
  · exact absurd (h 5 2 4 (by decide) (by decide) (by decide)
      (hlt 2 (by decide) (by decide)) (hlt 4 (by decide) (by decide))) (by decide)

theorem baseTree_E_gray_affirm : BaseTree.E_gray grayBT = ({s(1, 2)} : Finset (Sym2 (Fin 4))) := by
  decide

theorem baseTree_E_gray_negate :
    BaseTree.E_gray grayBT ≠ ({s(0, 1)} : Finset (Sym2 (Fin 4))) := by
  decide

theorem baseTree_E_black_affirm :
    BaseTree.E_black grayBT = ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) := by decide

theorem baseTree_E_black_negate : BaseTree.E_black grayBT ≠ ∅ := by decide

theorem baseTree_U_affirm : BaseTree.U grayBT = ∅ := by decide

theorem baseTree_U_negate : BaseTree.U diamondBT ≠ ∅ := by decide

/-- The gray edge `{1, 2}` of `grayBT`. -/
abbrev grayEdge : {e // e ∈ grayBT.E_gray} := ⟨s((1 : Fin 4), 2), by decide⟩

theorem baseTree_grayOwner_affirm : BaseTree.grayOwner grayBT grayEdge = 1 := by
  have hI := grayBT.grayOwner_mem_I grayEdge
  have hQ := grayBT.grayOwner_Q_iff grayEdge
  generalize grayBT.grayOwner grayEdge = x at hI hQ
  revert x; decide

theorem baseTree_grayOwner_negate : BaseTree.grayOwner grayBT grayEdge ≠ 0 := by
  rw [baseTree_grayOwner_affirm]; decide

/-! ## Hypergraph systems -/

/-- The vertices `2` and `3` of `U = {2, 3}` in `diamondBT`. -/
abbrev u2 : {x : Fin 4 // x ∈ diamondBT.U \ ∅} := ⟨2, by decide⟩

abbrev u3 : {x : Fin 4 // x ∈ diamondBT.U \ ∅} := ⟨3, by decide⟩

theorem treeHypergraphSystem_affirm :
    Nonempty (TreeHypergraphSystem diamondBT.T {x : Fin 4 // x ∈ diamondBT.U \ ∅}) :=
  ⟨diamondBT.hypergraphSystem ∅⟩

/-- Loop completeness forces the loop `{0}` onto the host edge when `sub 0` is everything. -/
theorem treeHypergraphSystem_negate :
    ¬∃ sys : TreeHypergraphSystem K2 (Fin 1), sys.edges s(0, 1) = ∅ ∧ sys.sub 0 = univ := by
  rintro ⟨sys, he, hs⟩
  have := sys.loop_complete s(0, 1) (by decide) 0 (fun w _ => by rw [hs]; exact mem_univ w)
  rw [he] at this
  simp at this

theorem unionEdges_affirm :
    TreeHypergraphSystem.unionEdges (diamondBT.hypergraphSystem ∅)
      (∅ : Finset (Sym2 (Fin 2))) = ∅ :=
  Finset.biUnion_empty

theorem unionEdges_negate :
    TreeHypergraphSystem.unionEdges (diamondBT.hypergraphSystem ∅)
      ({s(0, 1)} : Finset (Sym2 (Fin 2))) ≠ ∅ := by
  decide

theorem hyperEdges_affirm :
    BaseTree.hyperEdges diamondBT ∅ s((0 : Fin 2), 1) = {{u2}, {u3}, {u2, u3}} := by decide

theorem hyperEdges_negate : BaseTree.hyperEdges diamondBT ∅ s((0 : Fin 2), 1) ≠ ∅ := by decide

theorem hypergraphSystem_affirm :
    (BaseTree.hypergraphSystem diamondBT ∅).sub u2 = univ ∧
      (BaseTree.hypergraphSystem diamondBT ∅).edges s((0 : Fin 2), 1) =
        {{u2}, {u3}, {u2, u3}} := by
  decide

theorem hypergraphSystem_negate :
    (BaseTree.hypergraphSystem diamondBT ∅).sub u2 ≠ {0} := by decide

theorem hasMatchingOfSize_affirm :
    HasMatchingOfSize ({{0}, {1}} : Finset (Finset (Fin 2))) 2 := by
  refine ⟨{{0}, {1}}, Finset.Subset.refl _, by decide, ?_⟩
  rw [Finset.coe_pair]
  refine Set.pairwise_pair.mpr fun _ => ⟨?_, ?_⟩ <;> decide

theorem hasMatchingOfSize_negate :
    ¬HasMatchingOfSize ({{0, 1}} : Finset (Finset (Fin 2))) 2 := by
  rintro ⟨M, hM, hk, -⟩
  have := card_le_card hM
  rw [card_singleton] at this
  omega

theorem hasQSDR_affirm :
    HasQSDR (diamondBT.hypergraphSystem ∅) (fun e => if e ∈ diamondBT.E_gray then 1 else 2) :=
  hasQSDR_diamond

/-- The host edge of `diamondBT` carries only three hyperedges, so four cannot be chosen. -/
theorem hasQSDR_negate : ¬HasQSDR (diamondBT.hypergraphSystem ∅) (fun _ => 4) := by
  rintro ⟨M, hM, -, -⟩
  obtain ⟨hsub, hcard⟩ := hM s((0 : Fin 2), 1) (by decide)
  have hle := card_le_card hsub
  have h3 : ((diamondBT.hypergraphSystem ∅).edges s((0 : Fin 2), 1)).card = 3 := by decide
  simp only at hcard
  rw [hcard, h3] at hle
  omega

/-! ## Hypothesis-satisfiability and binder-inhabitation witnesses for the auxiliary Challenge theorems

Every Challenge theorem with binders gets a witness (`∃ …, True`), including the symmetry,
irreflexivity and well-definedness lemmas that the definitions rest on. -/

theorem edgeListAdjBool_symm_nonvacuous : ∃ (_ : List (ℕ × ℕ)) (_ _ : ℕ), True :=
  ⟨[(0, 1)], 0, 1, trivial⟩

theorem edgeListAdjBool_irrefl_nonvacuous : ∃ (_ : List (ℕ × ℕ)) (_ : ℕ), True :=
  ⟨[(0, 1)], 0, trivial⟩

theorem graphOfEdgeList_adj_symm_nonvacuous :
    ∃ (n : ℕ) (edges : List (ℕ × ℕ)) (u v : Fin n)
      (_ : edgeListAdjBool edges ↑u ↑v = true), True :=
  ⟨2, [(0, 1)], 0, 1, by decide, trivial⟩

theorem graphOfEdgeList_adj_irrefl_nonvacuous :
    ∃ (n : ℕ) (_ : List (ℕ × ℕ)) (_ : Fin n), True :=
  ⟨1, [], 0, trivial⟩

theorem crosses_comm_nonvacuous :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Finset V) (_ _ : V), True :=
  ⟨Fin 2, inferInstance, {0}, 0, 1, trivial⟩

theorem localGadgetGraph_symm_nonvacuous :
    ∃ (ℓ c m : ℕ) (wSize : Fin m → ℕ) (_ : SimpleGraph (GenBBVVert ℓ c m wSize))
      (_ _ : Fin m → Fin c) (_ : Fin m), True :=
  ⟨1, 2, 3, fun _ => 1, ⊥, fun _ => 0, fun _ => 1, 0, trivial⟩

theorem localGadgetGraph_irrefl_nonvacuous :
    ∃ (ℓ c m : ℕ) (wSize : Fin m → ℕ) (_ : SimpleGraph (GenBBVVert ℓ c m wSize))
      (_ _ : Fin m → Fin c) (_ : Fin m), True :=
  ⟨1, 2, 3, fun _ => 1, ⊥, fun _ => 0, fun _ => 1, 0, trivial⟩

theorem bbvLGraph_symm_nonvacuous : ∃ (_ _ : ℕ), True := ⟨1, 3, trivial⟩

theorem bbvLGraph_irrefl_nonvacuous : ∃ (_ _ : ℕ), True := ⟨1, 3, trivial⟩

theorem chordalBBV_symm_nonvacuous : ∃ (_ _ : ℕ), True := ⟨1, 3, trivial⟩

theorem chordalBBV_irrefl_nonvacuous : ∃ (_ _ : ℕ), True := ⟨1, 3, trivial⟩

theorem chvatalSplit_symm_nonvacuous : ∃ (_ : ℕ), True := ⟨1, trivial⟩

theorem chvatalSplit_irrefl_nonvacuous : ∃ (_ : ℕ), True := ⟨1, trivial⟩

theorem existsUnique_grayOwner_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (bt : BaseTree G)
      (e : Sym2 (Fin bt.n)) (_ : e ∈ bt.E_gray), True :=
  ⟨Fin 3, inferInstance, inferInstance, E3, grayBT, s(1, 2), by decide, trivial⟩

theorem hyperEdges_valid_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (bt : BaseTree G) (Z : Finset V) (e : Sym2 (Fin bt.n))
      (h : Finset ↥(bt.U \ Z)) (_ : h ∈ bt.hyperEdges Z e), True :=
  ⟨Fin 4, inferInstance, inferInstance, K4m, inferInstance, diamondBT, ∅, s(0, 1), {u2},
    by decide, trivial⟩

theorem hyperEdges_loop_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (bt : BaseTree G) (Z : Finset V) (e : Sym2 (Fin bt.n))
      (x : ↥(bt.U \ Z)) (_ : ∀ w ∈ e, w ∈ bt.Q ↑x), True :=
  ⟨Fin 4, inferInstance, inferInstance, K4m, inferInstance, diamondBT, ∅, s(0, 1), u2,
    by decide, trivial⟩

theorem sharpBranchOf_lt_nonvacuous : ∃ (L : ℕ) (_ : 3 ≤ L) (_ : Fin L), True :=
  ⟨3, le_rfl, 0, trivial⟩

theorem sharpTree_symm_nonvacuous : ∃ (L : ℕ) (_ : 3 ≤ L), True := ⟨3, le_rfl, trivial⟩

theorem sharpTree_irrefl_nonvacuous : ∃ (L : ℕ) (_ : 3 ≤ L), True := ⟨3, le_rfl, trivial⟩

theorem hybridGraph_symm_nonvacuous : ∃ (_ _ _ : ℕ), True := ⟨1, 3, 0, trivial⟩

theorem hybridGraph_irrefl_nonvacuous : ∃ (_ _ _ : ℕ), True := ⟨1, 3, 0, trivial⟩

theorem hybridHostTree_symm_nonvacuous : ∃ (_ _ : ℕ), True := ⟨3, 0, trivial⟩

theorem hybridHostTree_irrefl_nonvacuous : ∃ (_ _ : ℕ), True := ⟨3, 0, trivial⟩

theorem sp1Family_symm_nonvacuous : ∃ (_ : ℕ), True := ⟨1, trivial⟩

theorem sp1Family_irrefl_nonvacuous : ∃ (_ : ℕ), True := ⟨1, trivial⟩

end ChvatalToughness.Sanity
