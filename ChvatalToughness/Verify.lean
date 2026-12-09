/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChvatalToughness

/-!
# Kernel Type and Axiom Verification Audit for `ChvatalToughness`

Verifies via `#check` and `#print axioms` that `402` explicitly listed declarations
across eleven modules of `ChvatalToughness` (`Basic`, `LeafageHamiltonicity`, `BBVRigidity`,
`SEPPhaseTransition`, `SplitAndExtremals`, `PaperDraft1`, `ChordalBaseTree`, `ChordalLeafage`,
`ChordalTraceable`, `ChordalExamples`, `SmallOrderCensus`) compile cleanly and depend ONLY on
Lean 4's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — NEVER `sorryAx`,
`Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom. Additional public structures
and definitions (such as `BaseTree`, `TreeRep`, `TreeHypergraphSystem`, `HuangTheorem1_1`, and
`hybridTableRow`) as well as the chordal bridge corollary `paper_lem_hall_chordal` (compiled in
`Solution.lean` and checked against `Challenge.lean` by Palomar Comparator after submission) are
not enumerated in this 402-query list.
-/

-- 1. Core Graph, Toughness, Hamiltonicity, & SEP Polytope Foundations (`Basic.lean`)
#check @ChvatalToughness.edgeListAdjBool
#check @ChvatalToughness.edgeListAdjBool_symm
#check @ChvatalToughness.edgeListAdjBool_irrefl
#check @ChvatalToughness.graphOfEdgeList
#check @ChvatalToughness.instDecidableRelGraphOfEdgeList
#check @ChvatalToughness.numComponents
#check @ChvatalToughness.compAfterDelete
#check @ChvatalToughness.numComponents_eq_fintype_card
#check @ChvatalToughness.numComponents_eq_one_of_connected
#check @ChvatalToughness.connected_of_numComponents_eq_one
#check @ChvatalToughness.eq_of_reachable_of_adj_eq
#check @ChvatalToughness.card_image_le_numComponents_of_adj_eq
#check @ChvatalToughness.card_le_numComponents_of_adj_eq
#check @ChvatalToughness.numComponents_le_card_of_cover
#check @ChvatalToughness.IsIndepFinset
#check @ChvatalToughness.exists_indepFinset_card_eq_numComponents
#check @ChvatalToughness.compAfterDelete_compl_indep
#check @ChvatalToughness.IsSeparatingSet
#check @ChvatalToughness.IsTough
#check @ChvatalToughness.IsTough.mono
#check @ChvatalToughness.IsTough.le_div_of_separating
#check @ChvatalToughness.IsTough.not_isTough_of_cut
#check @ChvatalToughness.IsTough.le_of_indepFinset
#check @ChvatalToughness.isTough_kappa_div_alpha
#check @ChvatalToughness.IsTough.connected_of_pos
#check @ChvatalToughness.HasHamiltonianPathBetween
#check @ChvatalToughness.IsHamiltonConnected
#check @ChvatalToughness.cycNext
#check @ChvatalToughness.cycPrev
#check @ChvatalToughness.cycNext_cycPrev
#check @ChvatalToughness.cycPrev_cycNext
#check @ChvatalToughness.cycNext_injective
#check @ChvatalToughness.cycNext_ne_self
#check @ChvatalToughness.isHamiltonian_exists_cyclic_equiv
#check @ChvatalToughness.isTough_one_of_isHamiltonian
#check @ChvatalToughness.even_card_of_bipartite_isHamiltonian
#check @ChvatalToughness.crosses
#check @ChvatalToughness.crosses_mk
#check @ChvatalToughness.crosses_compl
#check @ChvatalToughness.crosses_singleton_iff
#check @ChvatalToughness.cutWeight
#check @ChvatalToughness.fracDeg
#check @ChvatalToughness.totalWeight
#check @ChvatalToughness.cutWeight_compl
#check @ChvatalToughness.cutWeight_singleton
#check @ChvatalToughness.cutWeight_eq_sum_ite
#check @ChvatalToughness.sum_fracDeg_eq_two_mul_totalWeight
#check @ChvatalToughness.IsUnboundedSEP
#check @ChvatalToughness.IsBoundedSEP
#check @ChvatalToughness.IsSEPPolytope
#check @ChvatalToughness.IsSEPPolytope.totalWeight_eq_card
#check @ChvatalToughness.SEPDualCert
#check @ChvatalToughness.SEPDualCert.dualObj
#check @ChvatalToughness.SEPDualCert.weak_duality
#check @ChvatalToughness.SEPDualCert.not_sep_polytope_of_card_lt

#print axioms ChvatalToughness.edgeListAdjBool
#print axioms ChvatalToughness.edgeListAdjBool_symm
#print axioms ChvatalToughness.edgeListAdjBool_irrefl
#print axioms ChvatalToughness.graphOfEdgeList
#print axioms ChvatalToughness.instDecidableRelGraphOfEdgeList
#print axioms ChvatalToughness.numComponents
#print axioms ChvatalToughness.compAfterDelete
#print axioms ChvatalToughness.numComponents_eq_fintype_card
#print axioms ChvatalToughness.numComponents_eq_one_of_connected
#print axioms ChvatalToughness.connected_of_numComponents_eq_one
#print axioms ChvatalToughness.eq_of_reachable_of_adj_eq
#print axioms ChvatalToughness.card_image_le_numComponents_of_adj_eq
#print axioms ChvatalToughness.card_le_numComponents_of_adj_eq
#print axioms ChvatalToughness.numComponents_le_card_of_cover
#print axioms ChvatalToughness.IsIndepFinset
#print axioms ChvatalToughness.exists_indepFinset_card_eq_numComponents
#print axioms ChvatalToughness.compAfterDelete_compl_indep
#print axioms ChvatalToughness.IsSeparatingSet
#print axioms ChvatalToughness.IsTough
#print axioms ChvatalToughness.IsTough.mono
#print axioms ChvatalToughness.IsTough.le_div_of_separating
#print axioms ChvatalToughness.IsTough.not_isTough_of_cut
#print axioms ChvatalToughness.IsTough.le_of_indepFinset
#print axioms ChvatalToughness.isTough_kappa_div_alpha
#print axioms ChvatalToughness.IsTough.connected_of_pos
#print axioms ChvatalToughness.HasHamiltonianPathBetween
#print axioms ChvatalToughness.IsHamiltonConnected
#print axioms ChvatalToughness.cycNext
#print axioms ChvatalToughness.cycPrev
#print axioms ChvatalToughness.cycNext_cycPrev
#print axioms ChvatalToughness.cycPrev_cycNext
#print axioms ChvatalToughness.cycNext_injective
#print axioms ChvatalToughness.cycNext_ne_self
#print axioms ChvatalToughness.isHamiltonian_exists_cyclic_equiv
#print axioms ChvatalToughness.isTough_one_of_isHamiltonian
#print axioms ChvatalToughness.even_card_of_bipartite_isHamiltonian
#print axioms ChvatalToughness.crosses
#print axioms ChvatalToughness.crosses_mk
#print axioms ChvatalToughness.crosses_compl
#print axioms ChvatalToughness.crosses_singleton_iff
#print axioms ChvatalToughness.cutWeight
#print axioms ChvatalToughness.fracDeg
#print axioms ChvatalToughness.totalWeight
#print axioms ChvatalToughness.cutWeight_compl
#print axioms ChvatalToughness.cutWeight_singleton
#print axioms ChvatalToughness.cutWeight_eq_sum_ite
#print axioms ChvatalToughness.sum_fracDeg_eq_two_mul_totalWeight
#print axioms ChvatalToughness.IsUnboundedSEP
#print axioms ChvatalToughness.IsBoundedSEP
#print axioms ChvatalToughness.IsSEPPolytope
#print axioms ChvatalToughness.IsSEPPolytope.totalWeight_eq_card
#print axioms ChvatalToughness.SEPDualCert
#print axioms ChvatalToughness.SEPDualCert.dualObj
#print axioms ChvatalToughness.SEPDualCert.weak_duality
#print axioms ChvatalToughness.SEPDualCert.not_sep_polytope_of_card_lt

-- 2. Core-Tree Discharging (`Theorem 1.1`) & Chordal Leafage Thresholds (`Theorem 1.2`) (`LeafageHamiltonicity.lean`)
#check @ChvatalToughness.leafCount
#check @ChvatalToughness.branchCount
#check @ChvatalToughness.tree_one_le_degree
#check @ChvatalToughness.tree_branchCount_add_two_le_leafCount
#check @ChvatalToughness.degree_connectedComponent_toSimpleGraph_eq
#check @ChvatalToughness.acyclic_sum_degree_component
#check @ChvatalToughness.sum_over_components
#check @ChvatalToughness.acyclic_card_edges_add_numComponents
#check @ChvatalToughness.tree_deleteEdges_numComponents
#check @ChvatalToughness.edgeSubsetDeg
#check @ChvatalToughness.sum_edgeSubsetDeg
#check @ChvatalToughness.deleteEdges_degree_add_edgeSubsetDeg
#check @ChvatalToughness.activeCompCount
#check @ChvatalToughness.inactiveCompCount
#check @ChvatalToughness.IsEdgeMatching
#check @ChvatalToughness.ValidGrayMatching
#check @ChvatalToughness.theorem1_1_core_tree_discharging
#check @ChvatalToughness.HuangHallFailure
#check @ChvatalToughness.huang_ham_failure_bounds
#check @ChvatalToughness.huang_hamconn_failure_bounds
#check @ChvatalToughness.theorem1_2_no_ham_failure_4tough
#check @ChvatalToughness.theorem1_2_ham_4tough_leafage_le_6
#check @ChvatalToughness.theorem1_2_ham_general_leafage
#check @ChvatalToughness.theorem1_2_no_hamconn_failure_4tough
#check @ChvatalToughness.theorem1_2_hamconn_4tough_leafage_le_4
#check @ChvatalToughness.theorem1_2_hamconn_general_leafage
#check @ChvatalToughness.extremalLeafNeckEdges
#check @ChvatalToughness.extremalLeafNeckTree
#check @ChvatalToughness.instDecidableRelExtremalLeafNeckTree
#check @ChvatalToughness.extremalBlackCut
#check @ChvatalToughness.extremalGrayEdges
#check @ChvatalToughness.extremalLeafNeckTree_leafCount
#check @ChvatalToughness.extremalLeafNeckTree_branchCount
#check @ChvatalToughness.extremalLeafNeckTree_validGray
#check @ChvatalToughness.extremalLeafNeckTree_sharp_discharging

#print axioms ChvatalToughness.leafCount
#print axioms ChvatalToughness.branchCount
#print axioms ChvatalToughness.tree_one_le_degree
#print axioms ChvatalToughness.tree_branchCount_add_two_le_leafCount
#print axioms ChvatalToughness.degree_connectedComponent_toSimpleGraph_eq
#print axioms ChvatalToughness.acyclic_sum_degree_component
#print axioms ChvatalToughness.sum_over_components
#print axioms ChvatalToughness.acyclic_card_edges_add_numComponents
#print axioms ChvatalToughness.tree_deleteEdges_numComponents
#print axioms ChvatalToughness.edgeSubsetDeg
#print axioms ChvatalToughness.sum_edgeSubsetDeg
#print axioms ChvatalToughness.deleteEdges_degree_add_edgeSubsetDeg
#print axioms ChvatalToughness.activeCompCount
#print axioms ChvatalToughness.inactiveCompCount
#print axioms ChvatalToughness.IsEdgeMatching
#print axioms ChvatalToughness.ValidGrayMatching
#print axioms ChvatalToughness.theorem1_1_core_tree_discharging
#print axioms ChvatalToughness.HuangHallFailure
#print axioms ChvatalToughness.huang_ham_failure_bounds
#print axioms ChvatalToughness.huang_hamconn_failure_bounds
#print axioms ChvatalToughness.theorem1_2_no_ham_failure_4tough
#print axioms ChvatalToughness.theorem1_2_ham_4tough_leafage_le_6
#print axioms ChvatalToughness.theorem1_2_ham_general_leafage
#print axioms ChvatalToughness.theorem1_2_no_hamconn_failure_4tough
#print axioms ChvatalToughness.theorem1_2_hamconn_4tough_leafage_le_4
#print axioms ChvatalToughness.theorem1_2_hamconn_general_leafage
#print axioms ChvatalToughness.extremalLeafNeckEdges
#print axioms ChvatalToughness.extremalLeafNeckTree
#print axioms ChvatalToughness.instDecidableRelExtremalLeafNeckTree
#print axioms ChvatalToughness.extremalBlackCut
#print axioms ChvatalToughness.extremalGrayEdges
#print axioms ChvatalToughness.extremalLeafNeckTree_leafCount
#print axioms ChvatalToughness.extremalLeafNeckTree_branchCount
#print axioms ChvatalToughness.extremalLeafNeckTree_validGray
#print axioms ChvatalToughness.extremalLeafNeckTree_sharp_discharging

-- 3. Chvátal–Erdős Envelope (`Theorem 2.1`), 7-Vertex Gadget Barrier (`Theorem 2.3`), & Unconditional BBV Rigidity `25, 42, 59` (`Theorem 2.4`) (`BBVRigidity.lean`)
#check @ChvatalToughness.card_compl_set_finset
#check @ChvatalToughness.ceTerm
#check @ChvatalToughness.chvatalErdosEnvelope
#check @ChvatalToughness.chvatalErdosEnvelope_nonneg
#check @ChvatalToughness.ceTerm_le_chvatalErdosEnvelope
#check @ChvatalToughness.chvatal_erdos_nonham_toughness_bound
#check @ChvatalToughness.chvatal_erdos_envelope_values_3_to_10
#check @ChvatalToughness.petersenEdges
#check @ChvatalToughness.petersenGraph
#check @ChvatalToughness.instDecidableRelPetersen
#check @ChvatalToughness.petersen_degree_three
#check @ChvatalToughness.petersen_card_edges
#check @ChvatalToughness.petersen_no_triangle
#check @ChvatalToughness.petersen_no_four_cycle
#check @ChvatalToughness.petersen_common_neighbors_le_one
#check @ChvatalToughness.petersen_alpha_le_four
#check @ChvatalToughness.petersen_not_isHamiltonian
#check @ChvatalToughness.petersen_toughness_le_four_thirds
#check @ChvatalToughness.petersen_three_connected
#check @ChvatalToughness.petersen_isTough_four_thirds
#check @ChvatalToughness.omegaPrime
#check @ChvatalToughness.BBVInteriorCutCond
#check @ChvatalToughness.card_le_omegaPrime_of_adj_eq
#check @ChvatalToughness.omegaPrime_add_card_le
#check @ChvatalToughness.omegaPrime_iso
#check @ChvatalToughness.theorem2_3_gadget_barrier_le_5
#check @ChvatalToughness.theorem2_3_7vertex_gadget_barrier
#check @ChvatalToughness.bbvGadgetMEdges
#check @ChvatalToughness.bbvGadgetM
#check @ChvatalToughness.instDecidableRelBBVGadgetM
#check @ChvatalToughness.bbvGadgetLEdges
#check @ChvatalToughness.bbvGadgetL
#check @ChvatalToughness.instDecidableRelBBVGadgetL
#check @ChvatalToughness.hasHamPath_exists_order
#check @ChvatalToughness.bbvGadgetM_no_ham_path
#check @ChvatalToughness.bbvGadgetM_violates_cut_cond
#check @ChvatalToughness.bbvGadgetL_no_ham_path
#check @ChvatalToughness.bbvGadgetL_cut_profile
#check @ChvatalToughness.bbvGadgetL_interior_cut_cond
#check @ChvatalToughness.GenBBVVert
#check @ChvatalToughness.card_genBBVVert
#check @ChvatalToughness.LocalGadgetVert
#check @ChvatalToughness.localToGen
#check @ChvatalToughness.localToGen_injective
#check @ChvatalToughness.localGadgetGraph
#check @ChvatalToughness.IsGenBBVGraph
#check @ChvatalToughness.genBBV_not_isHamiltonian
#check @ChvatalToughness.genBBV_cut_C1_port
#check @ChvatalToughness.genBBV_cut_C2_connector
#check @ChvatalToughness.genBBV_cut_C3_shared_connector
#check @ChvatalToughness.genBBV_two_mul_m_le_c_of_no_shared
#check @ChvatalToughness.genBBV_cut_C4_multicopy
#check @ChvatalToughness.theorem2_4_bbv_min_order_25
#check @ChvatalToughness.theorem2_4_bbv_min_order_42
#check @ChvatalToughness.theorem2_4_bbv_min_order_59
#check @ChvatalToughness.theorem2_4_bbv_unconditional_min_orders_25_42_59
#check @ChvatalToughness.BBVLVert
#check @ChvatalToughness.card_bbvLVert
#check @ChvatalToughness.bbvLAdj
#check @ChvatalToughness.bbvLGraph
#check @ChvatalToughness.instDecidableRelBBVLGraph
#check @ChvatalToughness.bbvLGraph_not_isHamiltonian
#check @ChvatalToughness.bbvLGraph_separating_cut_bounds
#check @ChvatalToughness.bbvLGraph_isTough_ell1
#check @ChvatalToughness.bbvLGraph_isTough_ell2
#check @ChvatalToughness.bbvLGraph_isTough_ell_ge3
#check @ChvatalToughness.bbvLGraph_attainment_25_42_59

#print axioms ChvatalToughness.card_compl_set_finset
#print axioms ChvatalToughness.ceTerm
#print axioms ChvatalToughness.chvatalErdosEnvelope
#print axioms ChvatalToughness.chvatalErdosEnvelope_nonneg
#print axioms ChvatalToughness.ceTerm_le_chvatalErdosEnvelope
#print axioms ChvatalToughness.chvatal_erdos_nonham_toughness_bound
#print axioms ChvatalToughness.chvatal_erdos_envelope_values_3_to_10
#print axioms ChvatalToughness.petersenEdges
#print axioms ChvatalToughness.petersenGraph
#print axioms ChvatalToughness.instDecidableRelPetersen
#print axioms ChvatalToughness.petersen_degree_three
#print axioms ChvatalToughness.petersen_card_edges
#print axioms ChvatalToughness.petersen_no_triangle
#print axioms ChvatalToughness.petersen_no_four_cycle
#print axioms ChvatalToughness.petersen_common_neighbors_le_one
#print axioms ChvatalToughness.petersen_alpha_le_four
#print axioms ChvatalToughness.petersen_not_isHamiltonian
#print axioms ChvatalToughness.petersen_toughness_le_four_thirds
#print axioms ChvatalToughness.petersen_three_connected
#print axioms ChvatalToughness.petersen_isTough_four_thirds
#print axioms ChvatalToughness.omegaPrime
#print axioms ChvatalToughness.BBVInteriorCutCond
#print axioms ChvatalToughness.card_le_omegaPrime_of_adj_eq
#print axioms ChvatalToughness.omegaPrime_add_card_le
#print axioms ChvatalToughness.omegaPrime_iso
#print axioms ChvatalToughness.theorem2_3_gadget_barrier_le_5
#print axioms ChvatalToughness.theorem2_3_7vertex_gadget_barrier
#print axioms ChvatalToughness.bbvGadgetMEdges
#print axioms ChvatalToughness.bbvGadgetM
#print axioms ChvatalToughness.instDecidableRelBBVGadgetM
#print axioms ChvatalToughness.bbvGadgetLEdges
#print axioms ChvatalToughness.bbvGadgetL
#print axioms ChvatalToughness.instDecidableRelBBVGadgetL
#print axioms ChvatalToughness.hasHamPath_exists_order
#print axioms ChvatalToughness.bbvGadgetM_no_ham_path
#print axioms ChvatalToughness.bbvGadgetM_violates_cut_cond
#print axioms ChvatalToughness.bbvGadgetL_no_ham_path
#print axioms ChvatalToughness.bbvGadgetL_cut_profile
#print axioms ChvatalToughness.bbvGadgetL_interior_cut_cond
#print axioms ChvatalToughness.GenBBVVert
#print axioms ChvatalToughness.card_genBBVVert
#print axioms ChvatalToughness.LocalGadgetVert
#print axioms ChvatalToughness.localToGen
#print axioms ChvatalToughness.localToGen_injective
#print axioms ChvatalToughness.localGadgetGraph
#print axioms ChvatalToughness.IsGenBBVGraph
#print axioms ChvatalToughness.genBBV_not_isHamiltonian
#print axioms ChvatalToughness.genBBV_cut_C1_port
#print axioms ChvatalToughness.genBBV_cut_C2_connector
#print axioms ChvatalToughness.genBBV_cut_C3_shared_connector
#print axioms ChvatalToughness.genBBV_two_mul_m_le_c_of_no_shared
#print axioms ChvatalToughness.genBBV_cut_C4_multicopy
#print axioms ChvatalToughness.theorem2_4_bbv_min_order_25
#print axioms ChvatalToughness.theorem2_4_bbv_min_order_42
#print axioms ChvatalToughness.theorem2_4_bbv_min_order_59
#print axioms ChvatalToughness.theorem2_4_bbv_unconditional_min_orders_25_42_59
#print axioms ChvatalToughness.BBVLVert
#print axioms ChvatalToughness.card_bbvLVert
#print axioms ChvatalToughness.bbvLAdj
#print axioms ChvatalToughness.bbvLGraph
#print axioms ChvatalToughness.instDecidableRelBBVLGraph
#print axioms ChvatalToughness.bbvLGraph_not_isHamiltonian
#print axioms ChvatalToughness.bbvLGraph_separating_cut_bounds
#print axioms ChvatalToughness.bbvLGraph_isTough_ell1
#print axioms ChvatalToughness.bbvLGraph_isTough_ell2
#print axioms ChvatalToughness.bbvLGraph_isTough_ell_ge3
#print axioms ChvatalToughness.bbvLGraph_attainment_25_42_59

-- 4. Exact `iff` Chordal BBV `SEP` Phase Transition & Universal General-BBV Fractional Hamiltonicity (`Theorem 3.1`) (`SEPPhaseTransition.lean`)
#check @ChvatalToughness.sym2Weight
#check @ChvatalToughness.sym2Weight_mk
#check @ChvatalToughness.fracDeg_sym2Weight
#check @ChvatalToughness.cutWeight_sym2Weight
#check @ChvatalToughness.ChordalBBVVert
#check @ChvatalToughness.card_chordalBBVVert
#check @ChvatalToughness.chordalBBVAdj
#check @ChvatalToughness.ChordalBBV
#check @ChvatalToughness.instDecidableRelChordalBBV
#check @ChvatalToughness.chordalBBV_not_isHamiltonian
#check @ChvatalToughness.chordalDualLocalSet
#check @ChvatalToughness.chordalDualWeightNum
#check @ChvatalToughness.chordalDualWeight
#check @ChvatalToughness.chordalBBVDualCert
#check @ChvatalToughness.chordalBBVDualCert_dualObj
#check @ChvatalToughness.chordalBBV_sep_dual_lower_bound
#check @ChvatalToughness.chordalBBV_not_sep_feasible
#check @ChvatalToughness.bit7
#check @ChvatalToughness.chordalW0Num
#check @ChvatalToughness.chordalW1Num
#check @ChvatalToughness.chordalCorner00
#check @ChvatalToughness.chordalCorner01
#check @ChvatalToughness.chordalCorner10
#check @ChvatalToughness.chordalCorner11
#check @ChvatalToughness.chordalTheta
#check @ChvatalToughness.chordalBBVPrimalW
#check @ChvatalToughness.chordalBBVPrimalW_symm
#check @ChvatalToughness.chordalBBVPrimalW_supp
#check @ChvatalToughness.chordalBBVPrimal
#check @ChvatalToughness.chordalBBV_sep_feasible
#check @ChvatalToughness.theorem3_1_chordal_bbv_sep_iff
#check @ChvatalToughness.chordalBBV_benchmark_instances
#check @ChvatalToughness.bit8
#check @ChvatalToughness.bbvLWLocNum
#check @ChvatalToughness.bbvLLocalCut2
#check @ChvatalToughness.bbvLPrimalW
#check @ChvatalToughness.bbvLPrimalW_symm
#check @ChvatalToughness.bbvLPrimalW_supp
#check @ChvatalToughness.bbvLPrimal
#check @ChvatalToughness.theorem3_1_bbvLGraph_sep_feasible

#print axioms ChvatalToughness.sym2Weight
#print axioms ChvatalToughness.sym2Weight_mk
#print axioms ChvatalToughness.fracDeg_sym2Weight
#print axioms ChvatalToughness.cutWeight_sym2Weight
#print axioms ChvatalToughness.ChordalBBVVert
#print axioms ChvatalToughness.card_chordalBBVVert
#print axioms ChvatalToughness.chordalBBVAdj
#print axioms ChvatalToughness.ChordalBBV
#print axioms ChvatalToughness.instDecidableRelChordalBBV
#print axioms ChvatalToughness.chordalBBV_not_isHamiltonian
#print axioms ChvatalToughness.chordalDualLocalSet
#print axioms ChvatalToughness.chordalDualWeightNum
#print axioms ChvatalToughness.chordalDualWeight
#print axioms ChvatalToughness.chordalBBVDualCert
#print axioms ChvatalToughness.chordalBBVDualCert_dualObj
#print axioms ChvatalToughness.chordalBBV_sep_dual_lower_bound
#print axioms ChvatalToughness.chordalBBV_not_sep_feasible
#print axioms ChvatalToughness.bit7
#print axioms ChvatalToughness.chordalW0Num
#print axioms ChvatalToughness.chordalW1Num
#print axioms ChvatalToughness.chordalCorner00
#print axioms ChvatalToughness.chordalCorner01
#print axioms ChvatalToughness.chordalCorner10
#print axioms ChvatalToughness.chordalCorner11
#print axioms ChvatalToughness.chordalTheta
#print axioms ChvatalToughness.chordalBBVPrimalW
#print axioms ChvatalToughness.chordalBBVPrimalW_symm
#print axioms ChvatalToughness.chordalBBVPrimalW_supp
#print axioms ChvatalToughness.chordalBBVPrimal
#print axioms ChvatalToughness.chordalBBV_sep_feasible
#print axioms ChvatalToughness.theorem3_1_chordal_bbv_sep_iff
#print axioms ChvatalToughness.chordalBBV_benchmark_instances
#print axioms ChvatalToughness.bit8
#print axioms ChvatalToughness.bbvLWLocNum
#print axioms ChvatalToughness.bbvLLocalCut2
#print axioms ChvatalToughness.bbvLPrimalW
#print axioms ChvatalToughness.bbvLPrimalW_symm
#print axioms ChvatalToughness.bbvLPrimalW_supp
#print axioms ChvatalToughness.bbvLPrimal
#print axioms ChvatalToughness.theorem3_1_bbvLGraph_sep_feasible

-- 5. Chvátal Split Exact `SEP` Optimum (`Theorem 3.2`), Petersen `f ≡ 2/3`, & Planar Herschel `τ = 5/6` (`SplitAndExtremals.lean`)
#check @ChvatalToughness.ChvatalSplitVert
#check @ChvatalToughness.card_chvatalSplitVert
#check @ChvatalToughness.chvatalSplitAdj
#check @ChvatalToughness.ChvatalSplit
#check @ChvatalToughness.instDecidableRelChvatalSplit
#check @ChvatalToughness.chvatalSplit_not_isHamiltonian
#check @ChvatalToughness.chvatalSplit_toughness_le
#check @ChvatalToughness.chvatalSplit_isTough
#check @ChvatalToughness.chvatalDualSet
#check @ChvatalToughness.chvatalDualW
#check @ChvatalToughness.chvatalSplitDualCert
#check @ChvatalToughness.chvatalSplitDualCert_dualObj
#check @ChvatalToughness.chvatalSplit_sep_lower_bound
#check @ChvatalToughness.chvatalSplit_not_sep_feasible
#check @ChvatalToughness.chvatalSplitPrimalW
#check @ChvatalToughness.chvatalSplitPrimalW_symm
#check @ChvatalToughness.chvatalSplitPrimalW_supp
#check @ChvatalToughness.chvatalSplitPrimal
#check @ChvatalToughness.chvatalSplit_sep_primal
#check @ChvatalToughness.theorem3_2_chvatalSplit_sep_opt
#check @ChvatalToughness.chvatalSplit_G1_G2_benchmarks
#check @ChvatalToughness.petersenPrimalW
#check @ChvatalToughness.petersenPrimalW_symm
#check @ChvatalToughness.petersenPrimal
#check @ChvatalToughness.petersen_three_edge_connected
#check @ChvatalToughness.petersen_sep_feasible
#check @ChvatalToughness.herschelEdges
#check @ChvatalToughness.herschelGraph
#check @ChvatalToughness.instDecidableRelHerschel
#check @ChvatalToughness.herschelColor
#check @ChvatalToughness.herschel_bipartite
#check @ChvatalToughness.herschel_not_isHamiltonian
#check @ChvatalToughness.herschel_toughness_le_5_6
#check @ChvatalToughness.herschel_isTough_5_6

#print axioms ChvatalToughness.ChvatalSplitVert
#print axioms ChvatalToughness.card_chvatalSplitVert
#print axioms ChvatalToughness.chvatalSplitAdj
#print axioms ChvatalToughness.ChvatalSplit
#print axioms ChvatalToughness.instDecidableRelChvatalSplit
#print axioms ChvatalToughness.chvatalSplit_not_isHamiltonian
#print axioms ChvatalToughness.chvatalSplit_toughness_le
#print axioms ChvatalToughness.chvatalSplit_isTough
#print axioms ChvatalToughness.chvatalDualSet
#print axioms ChvatalToughness.chvatalDualW
#print axioms ChvatalToughness.chvatalSplitDualCert
#print axioms ChvatalToughness.chvatalSplitDualCert_dualObj
#print axioms ChvatalToughness.chvatalSplit_sep_lower_bound
#print axioms ChvatalToughness.chvatalSplit_not_sep_feasible
#print axioms ChvatalToughness.chvatalSplitPrimalW
#print axioms ChvatalToughness.chvatalSplitPrimalW_symm
#print axioms ChvatalToughness.chvatalSplitPrimalW_supp
#print axioms ChvatalToughness.chvatalSplitPrimal
#print axioms ChvatalToughness.chvatalSplit_sep_primal
#print axioms ChvatalToughness.theorem3_2_chvatalSplit_sep_opt
#print axioms ChvatalToughness.chvatalSplit_G1_G2_benchmarks
#print axioms ChvatalToughness.petersenPrimalW
#print axioms ChvatalToughness.petersenPrimalW_symm
#print axioms ChvatalToughness.petersenPrimal
#print axioms ChvatalToughness.petersen_three_edge_connected
#print axioms ChvatalToughness.petersen_sep_feasible
#print axioms ChvatalToughness.herschelEdges
#print axioms ChvatalToughness.herschelGraph
#print axioms ChvatalToughness.instDecidableRelHerschel
#print axioms ChvatalToughness.herschelColor
#print axioms ChvatalToughness.herschel_bipartite
#print axioms ChvatalToughness.herschel_not_isHamiltonian
#print axioms ChvatalToughness.herschel_toughness_le_5_6
#print axioms ChvatalToughness.herschel_isTough_5_6

-- Modules added to the root import (PaperDraft1, Chordal*, SmallOrderCensus) and
-- the helper lemmas split out of definitions for the Palomar Challenge.

-- Basic.lean
#print axioms ChvatalToughness.crosses_comm
#print axioms ChvatalToughness.graphOfEdgeList_adj_irrefl
#print axioms ChvatalToughness.graphOfEdgeList_adj_symm

-- BBVRigidity.lean
#print axioms ChvatalToughness.bbvLGraph_irrefl
#print axioms ChvatalToughness.bbvLGraph_symm
#print axioms ChvatalToughness.localGadgetGraph_irrefl
#print axioms ChvatalToughness.localGadgetGraph_symm

-- SEPPhaseTransition.lean
#print axioms ChvatalToughness.chordalBBV_irrefl
#print axioms ChvatalToughness.chordalBBV_symm

-- SplitAndExtremals.lean
#print axioms ChvatalToughness.chvatalSplit_irrefl
#print axioms ChvatalToughness.chvatalSplit_symm

-- PaperDraft1.lean
#print axioms ChvatalToughness.bbvGadgetM_cut_profile
#print axioms ChvatalToughness.chordalBBVRank_injective
#print axioms ChvatalToughness.chordalBBVRank_inr_lt
#print axioms ChvatalToughness.chordalBBVRank_le
#print axioms ChvatalToughness.chordalBBV_hasPEO
#print axioms ChvatalToughness.chordalBBV_isTough
#print axioms ChvatalToughness.chordalBBV_separating_cut_bounds
#print axioms ChvatalToughness.gadgetMRank_injective
#print axioms ChvatalToughness.gadgetMRank_lt_seven
#print axioms ChvatalToughness.gadgetMRank_port
#print axioms ChvatalToughness.gadgetMRank_spec
#print axioms ChvatalToughness.gadgetM_clique1
#print axioms ChvatalToughness.gadgetM_clique2
#print axioms ChvatalToughness.gadgetM_exit
#print axioms ChvatalToughness.gadgetM_interior
#print axioms ChvatalToughness.mul_step
#print axioms ChvatalToughness.paper_bbvL_sep
#print axioms ChvatalToughness.paper_bbv_orders
#print axioms ChvatalToughness.paper_chordalBBV
#print axioms ChvatalToughness.paper_chordal_not_fractional
#print axioms ChvatalToughness.paper_discharge
#print axioms ChvatalToughness.paper_gadget
#print axioms ChvatalToughness.paper_gadgetL
#print axioms ChvatalToughness.paper_petersen
#print axioms ChvatalToughness.paper_split
#print axioms ChvatalToughness.sanity_branchCount
#print axioms ChvatalToughness.sanity_gadgetL_edges
#print axioms ChvatalToughness.sanity_gadgetM_edges
#print axioms ChvatalToughness.sanity_leafCount

-- ChordalBaseTree.lean
#print axioms ChvatalToughness.BaseTree.existsUnique_grayOwner
#print axioms ChvatalToughness.BaseTree.grayOwner_Q_iff
#print axioms ChvatalToughness.BaseTree.grayOwner_injective
#print axioms ChvatalToughness.BaseTree.grayOwner_mem_I
#print axioms ChvatalToughness.BaseTree.hyperEdges_valid
#print axioms ChvatalToughness.BaseTree.hyperEdges_loop
#print axioms ChvatalToughness.BaseTree.hypergraphSystem_pair_adj
#print axioms ChvatalToughness.BaseTree.leaf_singleton_I
#print axioms ChvatalToughness.BaseTree.mem_E_gray_of_I_edge
#print axioms ChvatalToughness.BaseTree.mem_hypergraphSystem_loop
#print axioms ChvatalToughness.BaseTree.mem_hypergraphSystem_pair
#print axioms ChvatalToughness.BaseTree.validGrayMatching
#print axioms ChvatalToughness.HuangTheorem1_1.apply
#print axioms ChvatalToughness.TreeRep.complete_of_card_le_one
#print axioms ChvatalToughness.TreeRep.hasPerfectEliminationOrdering
#print axioms ChvatalToughness.activeCompCount_empty
#print axioms ChvatalToughness.connected_erase_leaf
#print axioms ChvatalToughness.contractEdge_step
#print axioms ChvatalToughness.exists_baseTree
#print axioms ChvatalToughness.exists_reduced_treeRep
#print axioms ChvatalToughness.exists_two_leaves_of_isTree
#print axioms ChvatalToughness.graphMapEquiv_branchCount
#print axioms ChvatalToughness.graphMapEquiv_degree
#print axioms ChvatalToughness.graphMapEquiv_isTree
#print axioms ChvatalToughness.graphMapEquiv_leafCount
#print axioms ChvatalToughness.hall_failure_vertex_cover
#print axioms ChvatalToughness.hall_separating_set_components
#print axioms ChvatalToughness.isTree_induce_ne_leaf
#print axioms ChvatalToughness.isTree_induce_of_connected
#print axioms ChvatalToughness.isTree_no_triangle
#print axioms ChvatalToughness.isTree_of_connected_and_card_edgeFinset
#print axioms ChvatalToughness.konig_bipartite_vertex_cover
#print axioms ChvatalToughness.mem_of_connected_of_leaf
#print axioms ChvatalToughness.paper_lem_hall
#print axioms ChvatalToughness.suppressDegTwo_props
#print axioms ChvatalToughness.tree_edgeCut_two_coloring
#print axioms ChvatalToughness.walk_snd_mem_support
#print axioms ChvatalToughness.walk_snd_mem_support_tail

-- ChordalLeafage.lean
#print axioms ChvatalToughness.exists_tree_path_doubleBranch_walk
#print axioms ChvatalToughness.hasHamPathBetween_of_list
#print axioms ChvatalToughness.hyperedge_to_block
#print axioms ChvatalToughness.isHamiltonConnected_of_complete
#print axioms ChvatalToughness.isHamiltonian_of_complete
#print axioms ChvatalToughness.isHamiltonian_of_cyclic_list
#print axioms ChvatalToughness.list_countP_eq_card_fin_filter
#print axioms ChvatalToughness.nodup_getElem_eq
#print axioms ChvatalToughness.nonham_gives_huangHallFailure
#print axioms ChvatalToughness.nonhamconn_gives_huangHallFailure
#print axioms ChvatalToughness.paper_leafage
#print axioms ChvatalToughness.sdr_avoid_gives_hamPathBetween
#print axioms ChvatalToughness.sdr_gives_isHamiltonian
#print axioms ChvatalToughness.splice_blocks_into_hamCycle
#print axioms ChvatalToughness.splice_blocks_into_hamPath
#print axioms ChvatalToughness.stepIsFirst_eq_true_of_countP_eq_one
#print axioms ChvatalToughness.stepIsFirst_ne_of_countP_le_two
#print axioms ChvatalToughness.tree_exists_endpoint_path_uses_edge
#print axioms ChvatalToughness.tree_exists_endpoints_path_uses_two_edges
#print axioms ChvatalToughness.walkDirEdges_adj
#print axioms ChvatalToughness.walkDirEdges_getLast_snd
#print axioms ChvatalToughness.walkDirEdges_head
#print axioms ChvatalToughness.walkDirEdges_isChain
#print axioms ChvatalToughness.walkDirEdges_map_sym2

-- ChordalTraceable.lean
#print axioms ChvatalToughness.exists_leaf_path_branch_bound
#print axioms ChvatalToughness.hasHamiltonianPath_of_complete
#print axioms ChvatalToughness.non_traceable_gives_path_cut
#print axioms ChvatalToughness.paper_trace
#print axioms ChvatalToughness.path_discharging_ineq
#print axioms ChvatalToughness.tree_append_isPath_of_first_step_ne
#print axioms ChvatalToughness.tree_exists_leaf_beyond_edge
#print axioms ChvatalToughness.tree_extend_branch_path_to_leaves
#print axioms ChvatalToughness.walk_append_isPath_of_inter_eq_mid

-- ChordalExamples.lean
#print axioms ChvatalToughness.card_hybridVert
#print axioms ChvatalToughness.hybridGraph_irrefl
#print axioms ChvatalToughness.hybridGraph_symm
#print axioms ChvatalToughness.hybridHostTree_irrefl
#print axioms ChvatalToughness.hybridHostTree_symm
#print axioms ChvatalToughness.hybrid_cut_bound
#print axioms ChvatalToughness.hybrid_leafage_lower_bound
#print axioms ChvatalToughness.hybrid_not_isHamiltonian
#print axioms ChvatalToughness.hybrid_separating_profile
#print axioms ChvatalToughness.hybrid_treeRep
#print axioms ChvatalToughness.paper_hybrid
#print axioms ChvatalToughness.paper_hybrid_2_4_1
#print axioms ChvatalToughness.paper_hybrid_table_3_to_14
#print axioms ChvatalToughness.paper_hybridtau_all
#print axioms ChvatalToughness.paper_sharp_discharging
#print axioms ChvatalToughness.sharpBranchOf_lt
#print axioms ChvatalToughness.sharpTree_degrees
#print axioms ChvatalToughness.sharpTree_irrefl
#print axioms ChvatalToughness.sharpTree_symm

-- SmallOrderCensus.lean
#print axioms ChvatalToughness.IsCycleList.adj_cycPrev
#print axioms ChvatalToughness.IsCycleList.isHamiltonian
#print axioms ChvatalToughness.IsCycleList.reverse
#print axioms ChvatalToughness.IsCycleList.rotate
#print axioms ChvatalToughness.IsKConnected.min_degree
#print axioms ChvatalToughness.IsKConnected.mono
#print axioms ChvatalToughness.chvatal_erdos_hamiltonian
#print axioms ChvatalToughness.chvatal_erdos_nonham_toughness_bound_uncond
#print axioms ChvatalToughness.compAfterDelete_add_card_le
#print axioms ChvatalToughness.compAfterDelete_ge_of_isolated_and_other
#print axioms ChvatalToughness.cycAdd_one
#print axioms ChvatalToughness.cycle_crossover_at_0_d
#print axioms ChvatalToughness.cycle_replace_arc_at_0_d
#print axioms ChvatalToughness.exists_cycle_length_ge_minDeg_add_one
#print axioms ChvatalToughness.fan_lemma
#print axioms ChvatalToughness.fan_pair_path
#print axioms ChvatalToughness.isKConnected_of_isTough
#print axioms ChvatalToughness.k23Graph_witness
#print axioms ChvatalToughness.list_drop_last_mem
#print axioms ChvatalToughness.list_take_first_mem
#print axioms ChvatalToughness.longest_cycle_no_P3_dist123
#print axioms ChvatalToughness.longest_cycle_no_consec
#print axioms ChvatalToughness.longest_cycle_no_edge_dist12
#print axioms ChvatalToughness.longest_cycle_no_pred_adj
#print axioms ChvatalToughness.longest_cycle_no_succ_adj
#print axioms ChvatalToughness.longest_cycle_no_two_crossover
#print axioms ChvatalToughness.longest_cycle_no_two_crossover_prev
#print axioms ChvatalToughness.menger_vertex_theorem
#print axioms ChvatalToughness.nonham_toughness_gt_one_reduction
#print axioms ChvatalToughness.nonham_toughness_le_exact_3_to_9
#print axioms ChvatalToughness.nonham_toughness_le_one_of_card_eq_9
#print axioms ChvatalToughness.nonham_toughness_le_two_thirds_of_card_eq_6
#print axioms ChvatalToughness.not_isKConnected_of_cut_partition
#print axioms ChvatalToughness.paper_small_order_census_maxlean
#print axioms ChvatalToughness.path3Graph_witness
#print axioms ChvatalToughness.path4Graph_witness
#print axioms ChvatalToughness.sp1Family_irrefl
#print axioms ChvatalToughness.sp1Family_symm
#print axioms ChvatalToughness.sp1Family_witness
#print axioms ChvatalToughness.w6Graph_witness
#print axioms ChvatalToughness.walk_of_chain_list
