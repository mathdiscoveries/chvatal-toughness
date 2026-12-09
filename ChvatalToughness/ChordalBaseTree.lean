/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import ChvatalToughness.Basic
public import ChvatalToughness.LeafageHamiltonicity

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic

/-!
# Chordal Tree Representations, Base-Tree Construction, and Hall-to-Cut Reduction

Formalizes all structural chordal-graph and hypergraph machinery underlying Theorems `thm:leafage`
and `thm:trace` of `papers/chvatal-toughness/draft1`:

1. **Tree representations & Gavril chordality (`TreeRep`, `TreeRep.hasPerfectEliminationOrdering`)**:
   Every graph admitting a subtree intersection representation on a finite tree has a perfect
   elimination ordering.
2. **Host-tree reduction (`lem:host`, `exists_reduced_treeRep`)**:
   Repeatedly contracting edges whose bags satisfy `bag z ⊆ bag y` never increases `leafCount` or
   `branchCount` and terminates in a reduced representation where every leaf `z` satisfies
   `F_x = {z}` for some `x ∈ V(G)`.
3. **Base-tree construction (`BaseTree`, `exists_baseTree`)**:
   Choosing a maximal valid independent set `I` and iteratively suppressing non-endpoint degree-2
   nodes yields the base tree `T` with identical `leafCount` and `branchCount`, a valid gray
   matching `E_gray`, nonempty connected intersections `Q_x`, coverage of all degree-`≤ 2` nodes
   by `I`, and the edge-bridge adjacency invariant.
4. **Tree-structured hypergraph systems & atomic Huang Theorem 1.1 (`HuangTheorem1_1`)**:
   States Theorem 1.1 of Huang (`arXiv:2608.10193v2`, Aug 2026) as a clean, atomic external
   hypothesis containing zero chordal/toughness/leafage glue.
5. **Kőnig's theorem (`konig_bipartite_vertex_cover`) and Lemma `lem:hall` (i)–(ii)**
   (`hall_failure_vertex_cover`, `hall_separating_set_components`):
   Proves Kőnig's vertex-cover theorem from Mathlib's Hall's Marriage Theorem, 2-colors the tree
   cut `T - F_0` by path edge-count parity to extract a small cover `C` (`|C| ≤ q(F_0) - 1`), and
   proves the separating cut component lower bound `r + |D| ≤ compAfterDelete G S`.
-/

@[expose] public section

namespace ChvatalToughness

open Finset

/-! ## Section 1: Finite Tree Utilities -/

section TreeUtilities

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A connected finite graph with `|E| + 1 = |V|` is a tree. -/
theorem isTree_of_connected_and_card_edgeFinset {T : SimpleGraph W} [DecidableRel T.Adj]
    (hconn : T.Connected) (hcard : T.edgeFinset.card + 1 = Fintype.card W) : T.IsTree := by
  classical
  obtain ⟨F, hFle, hFacyc, hFreach⟩ := T.exists_isAcyclic_reachable_eq_le
  have hFconn : F.Connected := by
    haveI : Nonempty W := hconn.nonempty
    refine ⟨fun u v => ?_⟩
    rw [hFreach]
    exact hconn u v
  have hFtree : F.IsTree := ⟨hFconn, hFacyc⟩
  have hFcard : F.edgeFinset.card + 1 = Fintype.card W := hFtree.card_edgeFinset
  have hsub : F.edgeFinset ⊆ T.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hFle he
  have hFeqT_edges : F.edgeFinset = T.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hFeqT : F = T := by
    ext u v
    constructor
    · exact fun h => hFle h
    · intro h
      have hm : s(u, v) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr h
      rw [← hFeqT_edges, SimpleGraph.mem_edgeFinset] at hm
      exact hm
  rwa [← hFeqT]

/-- Transporting a `SimpleGraph` along a vertex equivalence preserves `IsTree`, `degree`,
`leafCount`, and `branchCount`. -/
def graphMapEquiv {W₁ W₂ : Type*} (T : SimpleGraph W₁) (e : W₁ ≃ W₂) : SimpleGraph W₂ :=
  T.comap e.symm

def graphMapEquivIso {W₁ W₂ : Type*} (T : SimpleGraph W₁) (e : W₁ ≃ W₂) :
    T ≃g graphMapEquiv T e where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    change T.Adj (e.symm (e a)) (e.symm (e b)) ↔ T.Adj a b
    simp

theorem graphMapEquiv_isTree {W₁ W₂ : Type*} {T : SimpleGraph W₁} (e : W₁ ≃ W₂)
    (hT : T.IsTree) : (graphMapEquiv T e).IsTree := by
  let iso := graphMapEquivIso T e
  refine ⟨?_, ?_⟩
  · haveI : Nonempty W₂ := ⟨e hT.connected.nonempty.some⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨w⟩ := hT.connected (e.symm u) (e.symm v)
    exact ⟨(w.map iso.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply v)⟩
  · intro u c hc
    have hc' : (c.map iso.symm.toHom).IsCycle := hc.map iso.symm.injective
    exact hT.isAcyclic _ hc'

theorem graphMapEquiv_degree {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {T : SimpleGraph W₁} [DecidableRel T.Adj] (e : W₁ ≃ W₂)
    [DecidableRel (graphMapEquiv T e).Adj] (v : W₁) :
    (graphMapEquiv T e).degree (e v) = T.degree v :=
  (graphMapEquivIso T e).degree_eq v

theorem graphMapEquiv_leafCount {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {T : SimpleGraph W₁} [DecidableRel T.Adj] (e : W₁ ≃ W₂)
    [DecidableRel (graphMapEquiv T e).Adj] :
    leafCount (graphMapEquiv T e) = leafCount T := by
  unfold leafCount
  refine Finset.card_bij (fun w _ => e.symm w) (fun w hw => ?_)
    (fun a _ b _ h => e.symm.injective h) (fun v hv => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have := graphMapEquiv_degree (T := T) e (e.symm w)
    rw [e.apply_symm_apply] at this
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨e v, ?_, e.symm_apply_apply v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [graphMapEquiv_degree (T := T) e v]
    exact hv

theorem graphMapEquiv_branchCount {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {T : SimpleGraph W₁} [DecidableRel T.Adj] (e : W₁ ≃ W₂)
    [DecidableRel (graphMapEquiv T e).Adj] :
    branchCount (graphMapEquiv T e) = branchCount T := by
  unfold branchCount
  refine Finset.card_bij (fun w _ => e.symm w) (fun w hw => ?_)
    (fun a _ b _ h => e.symm.injective h) (fun v hv => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have := graphMapEquiv_degree (T := T) e (e.symm w)
    rw [e.apply_symm_apply] at this
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨e v, ?_, e.symm_apply_apply v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [graphMapEquiv_degree (T := T) e v]
    exact hv

omit [DecidableEq W] in
/-- A tree on `≥ 2` vertices has at least two leaves. -/
theorem exists_two_leaves_of_isTree {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W) :
    ∃ z₁ z₂ : W, z₁ ≠ z₂ ∧ T.degree z₁ = 1 ∧ T.degree z₂ = 1 := by
  have hl : 2 ≤ leafCount T := by
    have := tree_branchCount_add_two_le_leafCount hT hcard
    omega
  unfold leafCount at hl
  obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter (fun v : W => T.degree v = 1)).card)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
  exact ⟨z₁, z₂, hne, hz₁, hz₂⟩

omit [DecidableEq W] in
/-- A tree has no triangles (`T.Adj a b → T.Adj b c → ¬T.Adj a c`). -/
theorem isTree_no_triangle {T : SimpleGraph W} (hT : T.IsTree) {a b c : W}
    (hab : T.Adj a b) (hbc : T.Adj b c) : ¬T.Adj a c := by
  intro hac
  have hne_ab : a ≠ b := T.ne_of_adj hab
  have hne_bc : b ≠ c := T.ne_of_adj hbc
  have hne_ac : a ≠ c := T.ne_of_adj hac
  let p : T.Walk a a := .cons hab (.cons hbc (.cons hac.symm .nil))
  have hp : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨?_⟩, by simp [p], ?_⟩
    · simp [p, Sym2.eq_iff, hne_ab, hne_bc, hne_ac, hne_ab.symm, hne_bc.symm, hne_ac.symm]
    · simp [p, hne_ab, hne_bc, hne_ac, hne_ab.symm, hne_bc.symm, hne_ac.symm]
  exact hT.isAcyclic p hp

theorem walk_snd_mem_support {V' : Type*} {G : SimpleGraph V'} {a b : V'}
    (q : G.Walk a b) : q.snd ∈ q.support := by
  cases q <;> simp

theorem walk_snd_mem_support_tail {V' : Type*} {G : SimpleGraph V'} {a b : V'}
    (q : G.Walk a b) (hne : ¬q.Nil) : q.snd ∈ q.support.tail := by
  cases q with
  | nil => exact (hne .nil).elim
  | cons _ _ => simp

/-- Deleting a leaf `z` from a tree `T` leaves a tree on `{w // w ≠ z}`. -/
theorem isTree_induce_ne_leaf {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W) {z : W} (hz : T.degree z = 1) :
    (T.induce ({w : W | w ≠ z})).IsTree := by
  have hacyc : (T.induce ({w : W | w ≠ z})).IsAcyclic := by
    intro u c hc
    have hc' : (c.map (SimpleGraph.Embedding.induce _).toHom).IsCycle :=
      hc.map Subtype.val_injective
    exact hT.isAcyclic _ hc'
  refine ⟨?_, hacyc⟩
  have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w₀, hw₀⟩ := exists_ne z
  have : Nonempty ↑{w : W | w ≠ z} := ⟨⟨w₀, hw₀⟩⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨p, hp⟩ := (hT.existsUnique_path u.1 v.1).exists
  have hz_not_mem : z ∉ p.support := by
    intro hzmem
    have hpos_ne_u : z ≠ u.1 := u.2.symm
    have hpos_ne_v : z ≠ v.1 := v.2.symm
    have hdeg2 : 2 ≤ T.degree z := by
      have h1_ne : ¬(p.takeUntil z hzmem).Nil :=
        SimpleGraph.Walk.not_nil_of_ne (Ne.symm hpos_ne_u)
      have h2_ne : ¬(p.dropUntil z hzmem).Nil :=
        SimpleGraph.Walk.not_nil_of_ne hpos_ne_v
      let a := (p.takeUntil z hzmem).reverse.snd
      let b := (p.dropUntil z hzmem).snd
      have ha_adj : T.Adj z a := (p.takeUntil z hzmem).reverse.adj_snd (by
        intro hnil; exact h1_ne (by simpa using hnil))
      have hb_adj : T.Adj z b := (p.dropUntil z hzmem).adj_snd h2_ne
      have hab_ne : a ≠ b := by
        intro heq
        have ha_mem : a ∈ (p.takeUntil z hzmem).support := by
          have : a ∈ (p.takeUntil z hzmem).reverse.support := walk_snd_mem_support _
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
        have hnodup : p.support.Nodup := hp.support_nodup
        have hsupp : p.support = (p.takeUntil z hzmem).support ++ (p.dropUntil z hzmem).support.tail := by
          have hspec := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec p hzmem)
          rw [SimpleGraph.Walk.support_append] at hspec
          exact hspec.symm
        rw [hsupp, List.nodup_append] at hnodup
        have hb_tail : b ∈ (p.dropUntil z hzmem).support.tail :=
          walk_snd_mem_support_tail (p.dropUntil z hzmem) h2_ne
        exact hnodup.2.2 a ha_mem b hb_tail heq
      have hsub : ({a, b} : Finset W) ⊆ T.neighborFinset z := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ha_adj
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hb_adj
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hab_ne, SimpleGraph.card_neighborFinset_eq_degree] at hle
      exact hle
    omega
  exact ⟨p.induce {w : W | w ≠ z} (fun w hw => fun heq => hz_not_mem (heq ▸ hw))⟩

/-- A connected nonempty subset `S` of a tree `T` induces a tree. -/
theorem isTree_induce_of_connected {T : SimpleGraph W} (hT : T.IsTree) {S : Set W}
    (hconn : (T.induce S).Connected) : (T.induce S).IsTree := by
  refine ⟨hconn, fun u c hc => ?_⟩
  exact hT.isAcyclic _ (hc.map (f := (SimpleGraph.Embedding.induce S).toHom) Subtype.val_injective)

/-- Removing a single vertex `z` of degree `1` from a connected subtree `S` with `|S| ≥ 2`
leaves `S \ {z}` connected. -/
theorem connected_erase_leaf {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) {S : Finset W} (hconn : (T.induce (S : Set W)).Connected)
    {z : W} (hz_deg : T.degree z = 1) (hrest : (S.erase z).Nonempty) :
    (T.induce ((S.erase z : Finset W) : Set W)).Connected := by
  obtain ⟨w₀, hw₀⟩ := hrest
  have : Nonempty ↑((S.erase z : Finset W) : Set W) := ⟨⟨w₀, hw₀⟩⟩
  refine ⟨fun u v => ?_⟩
  have huS : u.1 ∈ S := (Finset.mem_erase.mp u.2).2
  have hvS : v.1 ∈ S := (Finset.mem_erase.mp v.2).2
  have hu_ne : u.1 ≠ z := (Finset.mem_erase.mp u.2).1
  have hv_ne : v.1 ≠ z := (Finset.mem_erase.mp v.2).1
  have hStree : (T.induce (S : Set W)).IsTree := isTree_induce_of_connected hT hconn
  obtain ⟨p, hp⟩ := (hStree.existsUnique_path ⟨u.1, huS⟩ ⟨v.1, hvS⟩).exists
  have hz_not : ∀ x ∈ p.support, x.1 ≠ z := by
    intro x hx heq
    have hpT : (p.map (SimpleGraph.Embedding.induce (S : Set W)).toHom).IsPath :=
      hp.map Subtype.val_injective
    have hzmem : z ∈ (p.map (SimpleGraph.Embedding.induce (S : Set W)).toHom).support := by
      rw [SimpleGraph.Walk.support_map]
      exact List.mem_map.mpr ⟨x, hx, heq⟩
    let q := p.map (SimpleGraph.Embedding.induce (S : Set W)).toHom
    have h1_ne : ¬(q.takeUntil z hzmem).Nil := SimpleGraph.Walk.not_nil_of_ne hu_ne
    have h2_ne : ¬(q.dropUntil z hzmem).Nil := SimpleGraph.Walk.not_nil_of_ne hv_ne.symm
    let a := (q.takeUntil z hzmem).reverse.snd
    let b := (q.dropUntil z hzmem).snd
    have ha_adj : T.Adj z a := (q.takeUntil z hzmem).reverse.adj_snd (by
      intro hnil; exact h1_ne (by simpa using hnil))
    have hb_adj : T.Adj z b := (q.dropUntil z hzmem).adj_snd h2_ne
    have hab_ne : a ≠ b := by
      intro heq'
      have ha_mem : a ∈ (q.takeUntil z hzmem).support := by
        have : a ∈ (q.takeUntil z hzmem).reverse.support := walk_snd_mem_support _
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
      have hnodup : q.support.Nodup := hpT.support_nodup
      have hsupp : q.support = (q.takeUntil z hzmem).support ++ (q.dropUntil z hzmem).support.tail := by
        have hspec := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec q hzmem)
        rw [SimpleGraph.Walk.support_append] at hspec
        exact hspec.symm
      rw [hsupp, List.nodup_append] at hnodup
      have hb_tail : b ∈ (q.dropUntil z hzmem).support.tail :=
        walk_snd_mem_support_tail (q.dropUntil z hzmem) h2_ne
      exact hnodup.2.2 a ha_mem b hb_tail heq'
    have hsub : ({a, b} : Finset W) ⊆ T.neighborFinset z := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ha_adj
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hb_adj
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hab_ne, SimpleGraph.card_neighborFinset_eq_degree] at hle
    omega
  let q := p.map (SimpleGraph.Embedding.induce (S : Set W)).toHom
  have hq_sub : ∀ w ∈ q.support, w ∈ ((S.erase z : Finset W) : Set W) := by
    intro w hw
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
    rcases hw with ⟨x, hx, rfl⟩
    exact Finset.mem_erase.mpr ⟨hz_not x hx, x.2⟩
  exact ⟨q.induce ((S.erase z : Finset W) : Set W) hq_sub⟩

omit [DecidableEq W] in
/-- A leaf `z` (`T.degree z = 1`) has a unique neighbor `y`, and every connected set `S`
containing `z` and another vertex must contain `y`. -/
theorem mem_of_connected_of_leaf {T : SimpleGraph W} [DecidableRel T.Adj]
    {z y : W} (hz : T.degree z = 1) (hy : T.Adj z y)
    {S : Finset W} (hconn : (T.induce (S : Set W)).Connected)
    (hzS : z ∈ S) {w : W} (hwS : w ∈ S) (hwz : w ≠ z) : y ∈ S := by
  obtain ⟨p⟩ := hconn ⟨z, hzS⟩ ⟨w, hwS⟩
  have hne : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne (fun h => hwz (congrArg Subtype.val h).symm)
  have hadj : T.Adj z p.snd.1 := p.adj_snd hne
  have hnb_eq : T.neighborFinset z = {y} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hy
    · rw [SimpleGraph.card_neighborFinset_eq_degree, hz, Finset.card_singleton]
  have hmem : p.snd.1 ∈ T.neighborFinset z := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
  rw [hnb_eq, Finset.mem_singleton] at hmem
  rw [← hmem]
  exact p.snd.2

end TreeUtilities

/-! ## Section 2: Tree Representations and Lemma `lem:host` -/

section TreeRepresentations

/-- A tree representation of `G` with host tree `T`: each vertex `x` of `G` is assigned a
nonempty connected subtree `sub x ⊆ V(T)`, and distinct vertices are adjacent iff their subtrees
intersect. -/
structure TreeRep {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (T : SimpleGraph W) where
  isTree : T.IsTree
  sub : V → Finset W
  sub_nonempty : ∀ x : V, (sub x).Nonempty
  sub_conn : ∀ x : V, (T.induce (sub x : Set W)).Connected
  adj_iff : ∀ x y : V, x ≠ y → (G.Adj x y ↔ ¬Disjoint (sub x) (sub y))

/-- The bag of a host-tree node `z`: the set of vertices of `G` whose subtree contains `z`. -/
def TreeRep.bag {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {T : SimpleGraph W} (rep : TreeRep G T) (z : W) : Finset V :=
  Finset.univ.filter (fun x : V => z ∈ rep.sub x)

/-- Transport a `TreeRep` along a bijection of the host tree's vertex set. -/
def TreeRep.mapEquiv {V W₁ W₂ : Type*} [Fintype V] [DecidableEq V]
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {G : SimpleGraph V} {T : SimpleGraph W₁} (rep : TreeRep G T) (e : W₁ ≃ W₂) :
    TreeRep G (graphMapEquiv T e) where
  isTree := graphMapEquiv_isTree e rep.isTree
  sub := fun x => (rep.sub x).image e
  sub_nonempty := fun x => (rep.sub_nonempty x).image e
  sub_conn := fun x => by
    let iso := graphMapEquivIso T e
    haveI : Nonempty ↑(((rep.sub x).image e : Finset W₂) : Set W₂) := by
      obtain ⟨w, hw⟩ := rep.sub_nonempty x
      exact ⟨⟨e w, Finset.mem_image_of_mem e hw⟩⟩
    refine ⟨fun u v => ?_⟩
    have hu : e.symm u.1 ∈ rep.sub x := by
      rcases Finset.mem_image.mp u.2 with ⟨a, ha, heq⟩
      rwa [← heq, e.symm_apply_apply]
    have hv : e.symm v.1 ∈ rep.sub x := by
      rcases Finset.mem_image.mp v.2 with ⟨a, ha, heq⟩
      rwa [← heq, e.symm_apply_apply]
    obtain ⟨p⟩ := rep.sub_conn x ⟨e.symm u.1, hu⟩ ⟨e.symm v.1, hv⟩
    let f : (T.induce (rep.sub x : Set W₁)) →g
        ((graphMapEquiv T e).induce (((rep.sub x).image e : Finset W₂) : Set W₂)) :=
      { toFun := fun a => ⟨e a.1, Finset.mem_image_of_mem e a.2⟩
        map_rel' := fun {a b} hab => by
          change T.Adj (e.symm (e a.1)) (e.symm (e b.1))
          simpa using hab }
    exact ⟨(p.map f).copy (Subtype.ext (e.apply_symm_apply u.1))
      (Subtype.ext (e.apply_symm_apply v.1))⟩
  adj_iff := fun x y hxy => by
    rw [rep.adj_iff x y hxy]
    simp only [Finset.not_disjoint_iff]
    constructor
    · rintro ⟨w, hwx, hwy⟩
      exact ⟨e w, Finset.mem_image_of_mem e hwx, Finset.mem_image_of_mem e hwy⟩
    · rintro ⟨w, hwx, hwy⟩
      rcases Finset.mem_image.mp hwx with ⟨a, hax, rfl⟩
      rcases Finset.mem_image.mp hwy with ⟨b, hby, hab⟩
      exact ⟨a, hax, (e.injective hab) ▸ hby⟩

/-- If `G` has a tree representation on a 1-vertex tree, `G` is complete (`∀ x ≠ y, G.Adj x y`). -/
theorem TreeRep.complete_of_card_le_one {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {T : SimpleGraph W}
    (rep : TreeRep G T) (hcard : Fintype.card W ≤ 1) : ∀ x y : V, x ≠ y → G.Adj x y := by
  intro x y hxy
  rw [rep.adj_iff x y hxy, Finset.not_disjoint_iff]
  obtain ⟨wx, hwx⟩ := rep.sub_nonempty x
  obtain ⟨wy, hwy⟩ := rep.sub_nonempty y
  have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hcard
  exact ⟨wx, hwx, hsub.elim wy wx ▸ hwy⟩

/-- Edge contraction on a finite tree `T`: contracts edge `y - z` onto `y`, removing `z`. -/
def contractEdgeGraph {W : Type*} [DecidableEq W] (T : SimpleGraph W) (y z : W) :
    SimpleGraph {w : W // w ≠ z} where
  Adj a b := a ≠ b ∧
    (T.Adj a.1 b.1 ∨ (a.1 = y ∧ T.Adj z b.1) ∨ (b.1 = y ∧ T.Adj a.1 z))
  symm := ⟨fun a b ⟨hne, h⟩ => by
    refine ⟨hne.symm, ?_⟩
    rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)
    · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)⟩
  loopless := ⟨fun a ⟨hne, _⟩ => hne rfl⟩

/-- One step of Lemma `lem:host`: contracting edge `y - z` with `bag z ⊆ bag y` preserves
`TreeRep`, never increases `leafCount` or `branchCount`, and decreases `|V(T)|` by 1. -/
theorem contractEdge_step {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {T : SimpleGraph W} [DecidableRel T.Adj]
    (rep : TreeRep G T) {y z : W} (hyz : T.Adj y z) (hbag : rep.bag z ⊆ rep.bag y) :
    let T' := contractEdgeGraph T y z
    ∃ (_ : DecidableRel T'.Adj),
      ∃ rep' : TreeRep G T',
        leafCount T' ≤ leafCount T ∧ branchCount T' ≤ branchCount T := by
  classical
  let T' := contractEdgeGraph T y z
  have hy_ne_z : y ≠ z := T.ne_of_adj hyz
  let y' : {w : W // w ≠ z} := ⟨y, hy_ne_z⟩
  -- Map `w : W` to `{w // w ≠ z}` sending `z ↦ y'`.
  let proj : W → {w : W // w ≠ z} := fun w => if h : w = z then y' else ⟨w, h⟩
  have hproj_eq : ∀ a : {w : W // w ≠ z}, proj a.1 = a := fun a => by
    simp [proj, a.2]
  have hproj_adj : ∀ a b : W, T.Adj a b → proj a = proj b ∨ T'.Adj (proj a) (proj b) := by
    intro a b hab
    by_cases ha : a = z <;> by_cases hb : b = z
    · rw [ha, hb] at hab; exact (T.loopless.irrefl z hab).elim
    · subst ha
      by_cases hby : b = y
      · left; simp [proj, y', hby]
      · right
        have hne : y' ≠ ⟨b, hb⟩ := fun h => hby (congrArg Subtype.val h).symm
        simp only [proj, ↓reduceDIte, hb]
        exact ⟨hne, Or.inr (Or.inl ⟨rfl, hab⟩)⟩
    · subst hb
      by_cases hay : a = y
      · left; simp [proj, y', hay]
      · right
        have hne : ⟨a, ha⟩ ≠ y' := fun h => hay (congrArg Subtype.val h)
        simp only [proj, ha, ↓reduceDIte]
        exact ⟨hne, Or.inr (Or.inr ⟨rfl, hab⟩)⟩
    · right
      have hne : (⟨a, ha⟩ : {w : W // w ≠ z}) ≠ ⟨b, hb⟩ := fun h =>
        T.ne_of_adj hab (congrArg Subtype.val h)
      simp only [proj, ha, hb, ↓reduceDIte]
      exact ⟨hne, Or.inl hab⟩
  -- Lifting walks in `T` to `T'` via `proj`.
  have hproj_reach : ∀ {a b : W}, T.Reachable a b → T'.Reachable (proj a) (proj b) := by
    intro a b ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih =>
      rcases hproj_adj _ _ hadj with heq | hadj'
      · rwa [heq]
      · exact hadj'.reachable.trans ih
  have hT'_conn : T'.Connected := by
    haveI : Nonempty {w : W // w ≠ z} := ⟨y'⟩
    refine ⟨fun a b => ?_⟩
    have := hproj_reach (rep.isTree.connected a.1 b.1)
    rwa [hproj_eq a, hproj_eq b] at this
  -- Exact degrees in `T'`:
  have hdeg_ne : ∀ a : {w : W // w ≠ z}, a.1 ≠ y → T'.degree a = T.degree a.1 := by
    intro a hay
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun b _ => if T.Adj a.1 b.1 then b.1 else z) (fun b hb => ?_)
      (fun b₁ hb₁ b₂ hb₂ heq => ?_) (fun w hw => ?_)
    · rw [SimpleGraph.mem_neighborFinset] at hb ⊢
      split_ifs with h1
      · exact h1
      · rcases hb.2 with h | ⟨h, _⟩ | ⟨_, h⟩
        · exact (h1 h).elim
        · exact (hay h).elim
        · exact h
    · rw [SimpleGraph.mem_neighborFinset] at hb₁ hb₂
      split_ifs at heq with h1 h2 h2
      · exact Subtype.ext heq
      · exact (b₁.2 heq).elim
      · exact (b₂.2 heq.symm).elim
      · -- Both `b₁, b₂` are not adjacent to `a` in `T`, so both equal `y'`.
        have hb1y : b₁.1 = y := by
          rcases hb₁.2 with h | ⟨h, _⟩ | ⟨h, _⟩
          · exact (h1 h).elim
          · exact (hay h).elim
          · exact h
        have hb2y : b₂.1 = y := by
          rcases hb₂.2 with h | ⟨h, _⟩ | ⟨h, _⟩
          · exact (h2 h).elim
          · exact (hay h).elim
          · exact h
        exact Subtype.ext (hb1y.trans hb2y.symm)
    · rw [SimpleGraph.mem_neighborFinset] at hw
      by_cases hwz : w = z
      · subst hwz
        refine ⟨y', ?_, ?_⟩
        · rw [SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => hay (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, hw⟩)⟩
        · have hnay : ¬T.Adj a.1 y := fun h => isTree_no_triangle rep.isTree h hyz hw
          simp [y', hnay]
      · refine ⟨⟨w, hwz⟩, ?_, ?_⟩
        · rw [SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => T.ne_of_adj hw (congrArg Subtype.val h), Or.inl hw⟩
        · simp [hw]
  have hdeg_y : T'.degree y' + 2 = T.degree y + T.degree z := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    let Ny := (T.neighborFinset y).erase z
    let Nz := (T.neighborFinset z).erase y
    have hdisj : Disjoint Ny Nz := by
      rw [Finset.disjoint_left]
      intro w hwy hwz
      have h1 : T.Adj y w := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hwy).2
      have h2 : T.Adj z w := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hwz).2
      exact isTree_no_triangle rep.isTree hyz h2 h1
    have hcard_ny : Ny.card + 1 = (T.neighborFinset y).card := by
      have hm : z ∈ T.neighborFinset y := (SimpleGraph.mem_neighborFinset _ _ _).mpr hyz
      rw [Finset.card_erase_of_mem hm]
      have := Finset.card_pos.mpr ⟨z, hm⟩
      omega
    have hcard_nz : Nz.card + 1 = (T.neighborFinset z).card := by
      have hm : y ∈ T.neighborFinset z := (SimpleGraph.mem_neighborFinset _ _ _).mpr hyz.symm
      rw [Finset.card_erase_of_mem hm]
      have := Finset.card_pos.mpr ⟨y, hm⟩
      omega
    have hbij : (T'.neighborFinset y').card = (Ny ∪ Nz).card := by
      refine Finset.card_bij (fun b _ => b.1) (fun b hb => ?_)
        (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ?_)
      · rw [SimpleGraph.mem_neighborFinset] at hb
        simp only [Finset.mem_union, Ny, Nz, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        have hbne : b.1 ≠ y := fun h => hb.1 (Subtype.ext h.symm)
        rcases hb.2 with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
        · exact Or.inl ⟨b.2, h1⟩
        · exact Or.inr ⟨hbne, h2⟩
        · exact (hbne h3).elim
      · simp only [Finset.mem_union, Ny, Nz, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
        rcases hw with ⟨hwz, hwy⟩ | ⟨hwy, hwz⟩
        · refine ⟨⟨w, hwz⟩, ?_, rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => T.ne_of_adj hwy (congrArg Subtype.val h), Or.inl hwy⟩
        · have hwne : w ≠ z := T.ne_of_adj hwz.symm
          refine ⟨⟨w, hwne⟩, ?_, rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => hwy (congrArg Subtype.val h).symm, Or.inr (Or.inl ⟨rfl, hwz⟩)⟩
    rw [hbij, Finset.card_union_of_disjoint hdisj]
    omega
  -- Verify `T'.IsTree` via edge count.
  have hT'_edges : T'.edgeFinset.card + 1 = Fintype.card {w : W // w ≠ z} := by
    have hsum' := T'.sum_degrees_eq_twice_card_edges
    have hsum := T.sum_degrees_eq_twice_card_edges
    have hTcard := rep.isTree.card_edgeFinset
    have hcard_sub : Fintype.card {w : W // w ≠ z} + 1 = Fintype.card W := by
      have h : Fintype.card {w : W // ¬w = z} = Fintype.card W - 1 := by
        simpa [Fintype.card_unique] using Fintype.card_subtype_compl (fun w : W => w = z)
      have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨z⟩
      change Fintype.card {w : W // ¬w = z} + 1 = Fintype.card W
      omega
    have hsum_eq : (∑ a : {w : W // w ≠ z}, T'.degree a) + 2 = ∑ w : W, T.degree w := by
      have h1 : ∑ a : {w : W // w ≠ z}, T'.degree a =
          T'.degree y' + ∑ a ∈ (Finset.univ : Finset {w : W // w ≠ z}).erase y', T'.degree a :=
        (Finset.add_sum_erase Finset.univ (fun a => T'.degree a) (Finset.mem_univ y')).symm
      have h2 : ∑ w : W, T.degree w =
          T.degree y + T.degree z + ∑ w ∈ (Finset.univ.erase z).erase y, T.degree w := by
        have h2a := Finset.add_sum_erase Finset.univ (fun w => T.degree w) (Finset.mem_univ z)
        have hy_mem : y ∈ (Finset.univ : Finset W).erase z :=
          Finset.mem_erase.mpr ⟨hy_ne_z, Finset.mem_univ y⟩
        have h2b := Finset.add_sum_erase ((Finset.univ : Finset W).erase z) (fun w => T.degree w) hy_mem
        omega
      have h3 : (∑ a ∈ (Finset.univ : Finset {w : W // w ≠ z}).erase y', T'.degree a) =
          ∑ w ∈ (Finset.univ.erase z).erase y, T.degree w := by
        refine Finset.sum_bij (fun a _ => a.1) (fun a ha => ?_)
          (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ?_) (fun a ha => ?_)
        · rw [Finset.mem_erase] at ha
          exact Finset.mem_erase.mpr ⟨fun h => ha.1 (Subtype.ext h),
            Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ a.1⟩⟩
        · rw [Finset.mem_erase, Finset.mem_erase] at hw
          refine ⟨⟨w, hw.2.1⟩, Finset.mem_erase.mpr ⟨fun h => hw.1 (congrArg Subtype.val h),
            Finset.mem_univ _⟩, rfl⟩
        · rw [Finset.mem_erase] at ha
          exact hdeg_ne a (fun h => ha.1 (Subtype.ext h))
      omega
    omega
  have hT'_tree : T'.IsTree := isTree_of_connected_and_card_edgeFinset hT'_conn hT'_edges
  -- Check `leafCount T' ≤ leafCount T` and `branchCount T' ≤ branchCount T`.
  have hcardW2 : 2 ≤ Fintype.card W := by
    have : ({y, z} : Finset W).card ≤ Fintype.card W := Finset.card_le_univ _
    rw [Finset.card_pair hy_ne_z] at this
    exact this
  have hdy1 : 1 ≤ T.degree y := tree_one_le_degree rep.isTree hcardW2 y
  have hdz1 : 1 ≤ T.degree z := tree_one_le_degree rep.isTree hcardW2 z
  have hleaf_le : leafCount T' ≤ leafCount T := by
    unfold leafCount
    have hsplit' : (Finset.univ.filter (fun a : {w : W // w ≠ z} => T'.degree a = 1)).card =
        (if T'.degree y' = 1 then 1 else 0) +
        ((Finset.univ.erase y').filter (fun a : {w : W // w ≠ z} => T'.degree a = 1)).card := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun a => T'.degree a = 1)) (p := fun a => a = y')
      have h1 : ((Finset.univ.filter (fun a => T'.degree a = 1)).filter (fun a => a = y')).card =
          if T'.degree y' = 1 then 1 else 0 := by
        split_ifs with hy1
        · have : (Finset.univ.filter (fun a => T'.degree a = 1)).filter (fun a => a = y') = {y'} := by
            ext a; simp [hy1]
            rintro rfl; exact hy1
          rw [this, Finset.card_singleton]
        · have : (Finset.univ.filter (fun a => T'.degree a = 1)).filter (fun a => a = y') = ∅ := by
            ext a; simp; rintro h1 rfl; exact hy1 h1
          rw [this, Finset.card_empty]
      have h2 : (Finset.univ.filter (fun a => T'.degree a = 1)).filter (fun a => ¬a = y') =
          (Finset.univ.erase y').filter (fun a => T'.degree a = 1) := by
        ext a; simp [Finset.mem_erase, and_comm]
      rw [h1, h2] at h; omega
    have hsplit : (Finset.univ.filter (fun w : W => T.degree w = 1)).card =
        (if T.degree y = 1 then 1 else 0) + (if T.degree z = 1 then 1 else 0) +
        (((Finset.univ.erase z).erase y).filter (fun w : W => T.degree w = 1)).card := by
      have heq : Finset.univ.filter (fun w : W => T.degree w = 1) =
          ({y, z} : Finset W).filter (fun w => T.degree w = 1) ∪
          ((Finset.univ.erase z).erase y).filter (fun w => T.degree w = 1) := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true]
        by_cases h1 : w = y <;> by_cases h2 : w = z <;> tauto
      have hdisj : Disjoint (({y, z} : Finset W).filter (fun w => T.degree w = 1))
          (((Finset.univ.erase z).erase y).filter (fun w => T.degree w = 1)) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_erase] at hw1 hw2
        rcases hw1.1 with rfl | rfl
        · exact hw2.1.1 rfl
        · exact hw2.1.2.1 rfl
      rw [heq, Finset.card_union_of_disjoint hdisj]
      have hpair : (({y, z} : Finset W).filter (fun w => T.degree w = 1)).card =
          (if T.degree y = 1 then 1 else 0) + (if T.degree z = 1 then 1 else 0) := by
        rw [Finset.card_filter, Finset.sum_pair hy_ne_z]
      rw [hpair]
    have hrest_eq : ((Finset.univ.erase y').filter (fun a : {w : W // w ≠ z} => T'.degree a = 1)).card =
        (((Finset.univ.erase z).erase y).filter (fun w : W => T.degree w = 1)).card := by
      refine Finset.card_bij (fun a _ => a.1) (fun a ha => ?_)
        (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ?_)
      · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at ha ⊢
        have hay : a.1 ≠ y := fun h => ha.1 (Subtype.ext h)
        exact ⟨⟨hay, a.2⟩, by rw [← hdeg_ne a hay]; exact ha.2⟩
      · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hw
        refine ⟨⟨w, hw.1.2⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => hw.1.1 (congrArg Subtype.val h), by rw [hdeg_ne _ hw.1.1]; exact hw.2⟩
    rw [hsplit', hsplit, hrest_eq]
    split_ifs <;> omega
  have hbranch_le : branchCount T' ≤ branchCount T := by
    unfold branchCount
    have hsplit' : (Finset.univ.filter (fun a : {w : W // w ≠ z} => 3 ≤ T'.degree a)).card =
        (if 3 ≤ T'.degree y' then 1 else 0) +
        ((Finset.univ.erase y').filter (fun a : {w : W // w ≠ z} => 3 ≤ T'.degree a)).card := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun a => 3 ≤ T'.degree a)) (p := fun a => a = y')
      have h1 : ((Finset.univ.filter (fun a => 3 ≤ T'.degree a)).filter (fun a => a = y')).card =
          if 3 ≤ T'.degree y' then 1 else 0 := by
        split_ifs with hy3
        · have : (Finset.univ.filter (fun a => 3 ≤ T'.degree a)).filter (fun a => a = y') = {y'} := by
            ext a; simp; rintro rfl; exact hy3
          rw [this, Finset.card_singleton]
        · have : (Finset.univ.filter (fun a => 3 ≤ T'.degree a)).filter (fun a => a = y') = ∅ := by
            ext a; simp; rintro h1 rfl; exact hy3 h1
          rw [this, Finset.card_empty]
      have h2 : (Finset.univ.filter (fun a => 3 ≤ T'.degree a)).filter (fun a => ¬a = y') =
          (Finset.univ.erase y').filter (fun a => 3 ≤ T'.degree a) := by
        ext a; simp [Finset.mem_erase, and_comm]
      rw [h1, h2] at h; omega
    have hsplit : (Finset.univ.filter (fun w : W => 3 ≤ T.degree w)).card =
        (if 3 ≤ T.degree y then 1 else 0) + (if 3 ≤ T.degree z then 1 else 0) +
        (((Finset.univ.erase z).erase y).filter (fun w : W => 3 ≤ T.degree w)).card := by
      have heq : Finset.univ.filter (fun w : W => 3 ≤ T.degree w) =
          ({y, z} : Finset W).filter (fun w => 3 ≤ T.degree w) ∪
          ((Finset.univ.erase z).erase y).filter (fun w => 3 ≤ T.degree w) := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true]
        by_cases h1 : w = y <;> by_cases h2 : w = z <;> tauto
      have hdisj : Disjoint (({y, z} : Finset W).filter (fun w => 3 ≤ T.degree w))
          (((Finset.univ.erase z).erase y).filter (fun w => 3 ≤ T.degree w)) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_erase] at hw1 hw2
        rcases hw1.1 with rfl | rfl
        · exact hw2.1.1 rfl
        · exact hw2.1.2.1 rfl
      rw [heq, Finset.card_union_of_disjoint hdisj]
      have hpair : (({y, z} : Finset W).filter (fun w => 3 ≤ T.degree w)).card =
          (if 3 ≤ T.degree y then 1 else 0) + (if 3 ≤ T.degree z then 1 else 0) := by
        rw [Finset.card_filter, Finset.sum_pair hy_ne_z]
      rw [hpair]
    have hrest_eq : ((Finset.univ.erase y').filter (fun a : {w : W // w ≠ z} => 3 ≤ T'.degree a)).card =
        (((Finset.univ.erase z).erase y).filter (fun w : W => 3 ≤ T.degree w)).card := by
      refine Finset.card_bij (fun a _ => a.1) (fun a ha => ?_)
        (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ?_)
      · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at ha ⊢
        have hay : a.1 ≠ y := fun h => ha.1 (Subtype.ext h)
        exact ⟨⟨hay, a.2⟩, by rw [← hdeg_ne a hay]; exact ha.2⟩
      · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hw
        refine ⟨⟨w, hw.1.2⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => hw.1.1 (congrArg Subtype.val h), by rw [hdeg_ne _ hw.1.1]; exact hw.2⟩
    rw [hsplit', hsplit, hrest_eq]
    split_ifs <;> omega
  -- Construct `rep' : TreeRep G T'` with `sub' x = {a | a.1 ∈ rep.sub x}`.
  have hzy_sub : ∀ x : V, z ∈ rep.sub x → y ∈ rep.sub x := fun x hzx => by
    have hm : x ∈ rep.bag z := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hzx⟩
    exact (Finset.mem_filter.mp (hbag hm)).2
  let sub' : V → Finset {w : W // w ≠ z} := fun x => Finset.univ.filter (fun a => a.1 ∈ rep.sub x)
  have hsub'_ne : ∀ x : V, (sub' x).Nonempty := fun x => by
    obtain ⟨w, hw⟩ := rep.sub_nonempty x
    by_cases hwz : w = z
    · subst hwz; exact ⟨y', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzy_sub x hw⟩⟩
    · exact ⟨⟨w, hwz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  have hsub'_conn : ∀ x : V, (T'.induce (sub' x : Set {w : W // w ≠ z})).Connected := fun x => by
    obtain ⟨w₀, hw₀⟩ := hsub'_ne x
    haveI : Nonempty ↑(sub' x : Set {w : W // w ≠ z}) := ⟨⟨w₀, hw₀⟩⟩
    refine ⟨fun a b => ?_⟩
    have ha : a.1.1 ∈ rep.sub x := (Finset.mem_filter.mp a.2).2
    have hb : b.1.1 ∈ rep.sub x := (Finset.mem_filter.mp b.2).2
    obtain ⟨p⟩ := rep.sub_conn x ⟨a.1.1, ha⟩ ⟨b.1.1, hb⟩
    have hproj_mem : ∀ w : ↑(rep.sub x : Set W), proj w.1 ∈ sub' x := fun w => by
      by_cases hwz : w.1 = z
      · simp only [proj, hwz, ↓reduceDIte, sub', Finset.mem_filter, Finset.mem_univ, true_and]
        exact hzy_sub x (hwz ▸ w.2)
      · simp only [proj, hwz, ↓reduceDIte, sub', Finset.mem_filter, Finset.mem_univ, true_and]
        exact w.2
    have hwalk : ∀ {u v : ↑(rep.sub x : Set W)}, (T.induce (rep.sub x : Set W)).Walk u v →
        (T'.induce (sub' x : Set {w : W // w ≠ z})).Reachable
          ⟨proj u.1, hproj_mem u⟩ ⟨proj v.1, hproj_mem v⟩ := by
      intro u v q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u₁ v₁ _ hadj _ ih =>
        rcases hproj_adj u₁.1 v₁.1 hadj with heq | hadj'
        · have hsub_eq : (⟨proj u₁.1, hproj_mem u₁⟩ : ↑(sub' x : Set {w : W // w ≠ z})) =
              ⟨proj v₁.1, hproj_mem v₁⟩ := Subtype.ext heq
          rwa [hsub_eq]
        · exact (SimpleGraph.Adj.reachable
            (show (T'.induce (sub' x : Set {w : W // w ≠ z})).Adj
              ⟨proj u₁.1, hproj_mem u₁⟩ ⟨proj v₁.1, hproj_mem v₁⟩ from hadj')).trans ih
    have hres := hwalk p
    have ha_eq : (⟨proj a.1.1, hproj_mem ⟨a.1.1, ha⟩⟩ : ↑(sub' x : Set {w : W // w ≠ z})) = a :=
      Subtype.ext (hproj_eq a.1)
    have hb_eq : (⟨proj b.1.1, hproj_mem ⟨b.1.1, hb⟩⟩ : ↑(sub' x : Set {w : W // w ≠ z})) = b :=
      Subtype.ext (hproj_eq b.1)
    rwa [ha_eq, hb_eq] at hres
  have hsub'_adj : ∀ x₁ x₂ : V, x₁ ≠ x₂ → (G.Adj x₁ x₂ ↔ ¬Disjoint (sub' x₁) (sub' x₂)) := by
    intro x₁ x₂ hne
    rw [rep.adj_iff x₁ x₂ hne]
    simp only [Finset.not_disjoint_iff, sub', Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, h1, h2⟩
      by_cases hwz : w = z
      · subst hwz; exact ⟨y', hzy_sub x₁ h1, hzy_sub x₂ h2⟩
      · exact ⟨⟨w, hwz⟩, h1, h2⟩
    · rintro ⟨a, h1, h2⟩
      exact ⟨a.1, h1, h2⟩
  exact ⟨inferInstance, ⟨hT'_tree, sub', hsub'_ne, hsub'_conn, hsub'_adj⟩, hleaf_le, hbranch_le⟩

/-- **Lemma `lem:host`**: Every graph with a tree representation whose host tree has `L` leaves
and `b` branch vertices admits a reduced tree representation on `Fin n` with at most `L` leaves
and at most `b` branch vertices in which no bag is contained in an adjacent node's bag; in
particular, if `2 ≤ n`, every leaf `z` satisfies `rep'.sub x = {z}` for some `x : V`. -/
theorem exists_reduced_treeRep {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {T : SimpleGraph W} [DecidableRel T.Adj]
    (rep : TreeRep G T) :
    ∃ (n : ℕ) (T' : SimpleGraph (Fin n)) (_ : DecidableRel T'.Adj) (rep' : TreeRep G T'),
      leafCount T' ≤ leafCount T ∧
      branchCount T' ≤ branchCount T ∧
      (∀ y z : Fin n, T'.Adj y z → ¬(rep'.bag z ⊆ rep'.bag y)) ∧
      (2 ≤ n → ∀ z : Fin n, T'.degree z = 1 → ∃ x : V, rep'.sub x = {z}) := by
  classical
  have hfin : ∀ (n : ℕ) (T₀ : SimpleGraph (Fin n)) [DecidableRel T₀.Adj] (rep₀ : TreeRep G T₀),
      ∃ (m : ℕ) (T' : SimpleGraph (Fin m)) (_ : DecidableRel T'.Adj) (rep' : TreeRep G T'),
        leafCount T' ≤ leafCount T₀ ∧
        branchCount T' ≤ branchCount T₀ ∧
        (∀ y z : Fin m, T'.Adj y z → ¬(rep'.bag z ⊆ rep'.bag y)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T₀ _ rep₀
      by_cases hex : ∃ y z : Fin n, T₀.Adj y z ∧ rep₀.bag z ⊆ rep₀.bag y
      · obtain ⟨y, z, hyz, hbag⟩ := hex
        obtain ⟨_, rep₁, hl1, hb1⟩ := contractEdge_step rep₀ hyz hbag
        let e : {w : Fin n // w ≠ z} ≃ Fin (n - 1) := by
          have hc : Fintype.card {w : Fin n // w ≠ z} = n - 1 := by
            have h := Fintype.card_subtype_compl (fun w : Fin n => w = z)
            simp only [Fintype.card_unique, Fintype.card_fin] at h
            exact h
          exact (Fintype.equivFin {w : Fin n // w ≠ z}).trans (Fin.castOrderIso hc).toEquiv
        let T₂ := graphMapEquiv (contractEdgeGraph T₀ y z) e
        let rep₂ := rep₁.mapEquiv e
        have hn_pos : 1 ≤ n := by have := z.isLt; omega
        have hl2 : leafCount T₂ = leafCount (contractEdgeGraph T₀ y z) := graphMapEquiv_leafCount e
        have hb2 : branchCount T₂ = branchCount (contractEdgeGraph T₀ y z) :=
          graphMapEquiv_branchCount e
        obtain ⟨m, T', hdec', rep', hl', hb', hred'⟩ := ih (n - 1) (by omega) T₂ rep₂
        exact ⟨m, T', hdec', rep', by omega, by omega, hred'⟩
      · push Not at hex
        exact ⟨n, T₀, inferInstance, rep₀, le_rfl, le_rfl, hex⟩
  let e0 := Fintype.equivFin W
  let T0 := graphMapEquiv T e0
  let rep0 := rep.mapEquiv e0
  obtain ⟨m, T', hdec', rep', hl', hb', hred'⟩ := hfin (Fintype.card W) T0 rep0
  have hl0 : leafCount T0 = leafCount T := graphMapEquiv_leafCount e0
  have hb0 : branchCount T0 = branchCount T := graphMapEquiv_branchCount e0
  refine ⟨m, T', hdec', rep', by omega, by omega, hred', fun hm2 z hz => ?_⟩
  -- Leaf `z` has a unique neighbor `y`, and `¬(bag z ⊆ bag y)` gives `x` with `sub x = {z}`.
  have hnb_card : (T'.neighborFinset z).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hz]
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hnb_card
  have hy_adj : T'.Adj z y := by
    have : y ∈ T'.neighborFinset z := by rw [hy_eq]; simp
    exact (SimpleGraph.mem_neighborFinset _ _ _).mp this
  have hnot_sub : ¬(rep'.bag z ⊆ rep'.bag y) := hred' y z hy_adj.symm
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨x, hxz, hxy⟩ := hnot_sub
  simp only [TreeRep.bag, Finset.mem_filter, Finset.mem_univ, true_and] at hxz hxy
  refine ⟨x, ?_⟩
  ext w
  simp only [Finset.mem_singleton]
  constructor
  · intro hwx
    by_contra hwz
    exact hxy (mem_of_connected_of_leaf hz hy_adj (rep'.sub_conn x) hxz hwx hwz)
  · rintro rfl; exact hxz

private theorem hasPEO_of_fin_treeRep {n : ℕ} :
    ∀ {U : Type*} [Fintype U] [DecidableEq U]
      (H : SimpleGraph U) (T₀ : SimpleGraph (Fin n)), TreeRep H T₀ →
      ∃ rank : U → ℕ, Function.Injective rank ∧
        ∀ u v w : U, H.Adj u v → H.Adj u w → v ≠ w →
          rank u < rank v → rank u < rank w → H.Adj v w := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ _ H T₀ rep₀
    by_cases hn1 : n ≤ 1
    · let e := Fintype.equivFin U
      refine ⟨fun x => (e x).val, fun a b hab => e.injective (Fin.ext hab), ?_⟩
      intro u v w _ _ hvw _ _
      exact rep₀.complete_of_card_le_one (by simpa using hn1) v w hvw
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨z, _, _, hz_deg, _⟩ := exists_two_leaves_of_isTree rep₀.isTree (by simpa using hn2)
      have hnb_card : (T₀.neighborFinset z).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hz_deg]
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hnb_card
      have hy_adj : T₀.Adj z y := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hy_eq]; simp)
      let B : Finset U := Finset.univ.filter (fun x : U => rep₀.sub x = {z})
      let U' := {x : U // x ∉ B}
      let H' : SimpleGraph U' := H.induce {x : U | x ∉ B}
      let W' := {w : Fin n // w ≠ z}
      let T' : SimpleGraph W' := T₀.induce {w : Fin n | w ≠ z}
      have hT'_tree : T'.IsTree := isTree_induce_ne_leaf rep₀.isTree (by simpa using hn2) hz_deg
      let sub' : U' → Finset W' := fun x => Finset.univ.filter (fun w => w.1 ∈ rep₀.sub x.1)
      have hsub'_ne : ∀ x : U', (sub' x).Nonempty := fun x => by
        have hne_sing : rep₀.sub x.1 ≠ {z} := by
          intro heq; exact x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        obtain ⟨w, hw⟩ := rep₀.sub_nonempty x.1
        by_cases hwz : w = z
        · have hex : ∃ w' ∈ rep₀.sub x.1, w' ≠ z := by
            by_contra hall; push Not at hall
            apply hne_sing; ext a; simp only [Finset.mem_singleton]
            exact ⟨hall a, fun h => h ▸ (hwz ▸ hw)⟩
          obtain ⟨w', hw', hw'z⟩ := hex
          exact ⟨⟨w', hw'z⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩⟩
        · exact ⟨⟨w, hwz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
      have hsub'_conn : ∀ x : U', (T'.induce (sub' x : Set W')).Connected := fun x => by
        obtain ⟨w₀, hw₀⟩ := hsub'_ne x
        have hrest : ((rep₀.sub x.1).erase z).Nonempty :=
          ⟨w₀.1, Finset.mem_erase.mpr ⟨w₀.2, (Finset.mem_filter.mp hw₀).2⟩⟩
        have hc := connected_erase_leaf rep₀.isTree (rep₀.sub_conn x.1) hz_deg hrest
        let iso : (T₀.induce (((rep₀.sub x.1).erase z : Finset (Fin n)) : Set (Fin n))) ≃g
            (T'.induce (sub' x : Set W')) :=
          { toFun := fun a => ⟨⟨a.1, (Finset.mem_erase.mp a.2).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp a.2).2⟩⟩
            invFun := fun a => ⟨a.1.1, Finset.mem_erase.mpr ⟨a.1.2, (Finset.mem_filter.mp a.2).2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        have : Nonempty ↑(sub' x : Set W') := ⟨⟨w₀, hw₀⟩⟩
        refine ⟨fun a b => ?_⟩
        obtain ⟨p⟩ := hc (iso.symm a) (iso.symm b)
        exact ⟨(p.map iso.toHom).copy (iso.apply_symm_apply a) (iso.apply_symm_apply b)⟩
      have hsub'_adj : ∀ x₁ x₂ : U', x₁ ≠ x₂ → (H'.Adj x₁ x₂ ↔ ¬Disjoint (sub' x₁) (sub' x₂)) := by
        intro x₁ x₂ hne
        change H.Adj x₁.1 x₂.1 ↔ _
        rw [rep₀.adj_iff x₁.1 x₂.1 (fun h => hne (Subtype.ext h))]
        simp only [Finset.not_disjoint_iff, sub', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨w, h1, h2⟩
          by_cases hwz : w = z
          · subst hwz
            obtain ⟨w₁, hw₁⟩ := hsub'_ne x₁
            obtain ⟨w₂, hw₂⟩ := hsub'_ne x₂
            have hy1 := mem_of_connected_of_leaf hz_deg hy_adj (rep₀.sub_conn x₁.1) h1
              (Finset.mem_filter.mp hw₁).2 w₁.2
            have hy2 := mem_of_connected_of_leaf hz_deg hy_adj (rep₀.sub_conn x₂.1) h2
              (Finset.mem_filter.mp hw₂).2 w₂.2
            exact ⟨⟨y, T₀.ne_of_adj hy_adj.symm⟩, hy1, hy2⟩
          · exact ⟨⟨w, hwz⟩, h1, h2⟩
        · rintro ⟨w, h1, h2⟩; exact ⟨w.1, h1, h2⟩
      let rep' : TreeRep H' T' := ⟨hT'_tree, sub', hsub'_ne, hsub'_conn, hsub'_adj⟩
      let eW : W' ≃ Fin (n - 1) := by
        have hc : Fintype.card W' = n - 1 := by
          have h := Fintype.card_subtype_compl (fun w : Fin n => w = z)
          simp only [Fintype.card_unique, Fintype.card_fin] at h
          exact h
        exact (Fintype.equivFin W').trans (Fin.castOrderIso hc).toEquiv
      obtain ⟨rank', hrank'_inj, hrank'_peo⟩ :=
        ih (n - 1) (by omega) H' (graphMapEquiv T' eW) (rep'.mapEquiv eW)
      let eB : {x : U // x ∈ B} ≃ Fin B.card :=
        (Fintype.equivFin {x : U // x ∈ B}).trans (Fin.castOrderIso (Fintype.card_coe B)).toEquiv
      let rank : U → ℕ := fun x =>
        if hx : x ∈ B then (eB ⟨x, hx⟩).val else B.card + rank' ⟨x, hx⟩
      refine ⟨rank, ?_, ?_⟩
      · intro a b hab
        dsimp only [rank] at hab
        split_ifs at hab with ha hb hb
        · exact congrArg Subtype.val (eB.injective (Fin.ext hab))
        · have := (eB ⟨a, ha⟩).isLt; omega
        · have := (eB ⟨b, hb⟩).isLt; omega
        · have heq' : rank' ⟨a, ha⟩ = rank' ⟨b, hb⟩ := by omega
          exact congrArg Subtype.val (hrank'_inj heq')
      · intro u v w huv huw hvw hlt1 hlt2
        by_cases huB : u ∈ B
        · have hu_sub : rep₀.sub u = {z} := (Finset.mem_filter.mp huB).2
          have hvz : z ∈ rep₀.sub v := by
            have := (rep₀.adj_iff u v (H.ne_of_adj huv)).mp huv
            rw [hu_sub, Finset.not_disjoint_iff] at this
            rcases this with ⟨a, ha, hav⟩
            rwa [Finset.mem_singleton.mp ha] at hav
          have hwz : z ∈ rep₀.sub w := by
            have := (rep₀.adj_iff u w (H.ne_of_adj huw)).mp huw
            rw [hu_sub, Finset.not_disjoint_iff] at this
            rcases this with ⟨a, ha, haw⟩
            rwa [Finset.mem_singleton.mp ha] at haw
          exact (rep₀.adj_iff v w hvw).mpr (Finset.not_disjoint_iff.mpr ⟨z, hvz, hwz⟩)
        · have hvB : v ∉ B := by
            intro hvB
            dsimp only [rank] at hlt1
            simp only [huB, hvB, ↓reduceDIte] at hlt1
            have := (eB ⟨v, hvB⟩).isLt; omega
          have hwB : w ∉ B := by
            intro hwB
            dsimp only [rank] at hlt2
            simp only [huB, hwB, ↓reduceDIte] at hlt2
            have := (eB ⟨w, hwB⟩).isLt; omega
          dsimp only [rank] at hlt1 hlt2
          simp only [huB, hvB, hwB, ↓reduceDIte] at hlt1 hlt2
          exact hrank'_peo ⟨u, huB⟩ ⟨v, hvB⟩ ⟨w, hwB⟩ huv huw
            (fun h => hvw (congrArg Subtype.val h)) (by omega) (by omega)

/-- **Gavril's easy direction**: Every graph admitting a tree representation has a perfect
elimination ordering (`HasPerfectEliminationOrdering`). -/
theorem TreeRep.hasPerfectEliminationOrdering {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {T : SimpleGraph W}
    (rep : TreeRep G T) :
    ∃ rank : V → ℕ, Function.Injective rank ∧
      ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → rank u < rank v → rank u < rank w → G.Adj v w :=
  hasPEO_of_fin_treeRep G (graphMapEquiv T (Fintype.equivFin W)) (rep.mapEquiv (Fintype.equivFin W))

end TreeRepresentations

/-! ## Section 3: Base Tree Construction -/

section BaseTreeConstruction

/-- Suppression of a degree-2 vertex `z` (with distinct neighbors `u, v`) from a tree `T`: removes
`z` and adds the edge `u - v`. -/
def suppressDegTwoGraph {W : Type*} [DecidableEq W] (T : SimpleGraph W) (z u v : W) :
    SimpleGraph {w : W // w ≠ z} where
  Adj a b := a ≠ b ∧ (T.Adj a.1 b.1 ∨ (a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u))
  symm := ⟨fun a b ⟨hne, h⟩ => by
    refine ⟨hne.symm, ?_⟩
    rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun a ⟨hne, _⟩ => hne rfl⟩

/-- Exact degree preservation and treehood under one degree-2 vertex suppression. -/
theorem suppressDegTwo_props {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree)
    {z u v : W} (hnb : T.neighborFinset z = {u, v}) (huv : u ≠ v) :
    let T' := suppressDegTwoGraph T z u v
    ∃ (_ : DecidableRel T'.Adj),
      T'.IsTree ∧
      (∀ a : {w : W // w ≠ z}, T'.degree a = T.degree a.1) ∧
      leafCount T' = leafCount T ∧
      branchCount T' = branchCount T ∧
      (∀ S : Finset W, (T.induce (S : Set W)).Connected →
        ((S.erase z).Nonempty) →
        (T'.induce ((Finset.univ.filter (fun a : {w : W // w ≠ z} => a.1 ∈ S) : Finset _) :
          Set {w : W // w ≠ z})).Connected) := by
  classical
  let T' := suppressDegTwoGraph T z u v
  have hzu : T.Adj z u := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hnb]; simp)
  have hzv : T.Adj z v := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hnb]; simp)
  have huz_ne : u ≠ z := T.ne_of_adj hzu.symm
  have hvz_ne : v ≠ z := T.ne_of_adj hzv.symm
  have hna_uv : ¬T.Adj u v := isTree_no_triangle hT hzu.symm hzv
  have hdeg_z : T.degree z = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair huv]
  have hnb_z_iff : ∀ w : W, T.Adj z w ↔ w = u ∨ w = v := fun w => by
    rw [← SimpleGraph.mem_neighborFinset, hnb, Finset.mem_insert, Finset.mem_singleton]
  -- Helper: any path in `T` between `a, b ≠ z` whose vertices avoid `z` except possibly internally
  -- gives a walk in `T'` (replacing `u - z - v` with `u - v`).
  have hpath_to_T' : ∀ (S : Finset W) (a b : {w : W // w ≠ z})
      (haS : a.1 ∈ S) (hbS : b.1 ∈ S)
      (p : (T.induce (S : Set W)).Walk ⟨a.1, haS⟩ ⟨b.1, hbS⟩),
      p.IsPath →
      (T'.induce ((Finset.univ.filter (fun x : {w : W // w ≠ z} => x.1 ∈ S) : Finset _) :
        Set {w : W // w ≠ z})).Reachable
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haS⟩⟩
        ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbS⟩⟩ := by
    intro S a b haS hbS p hp
    suffices hlen : ∀ (k : ℕ) (x y : {w : W // w ≠ z}) (u₀ v₀ : ↑(S : Set W))
        (hux : u₀.1 = x.1) (hvy : v₀.1 = y.1)
        (q : (T.induce (S : Set W)).Walk u₀ v₀),
        q.length ≤ k → q.IsPath →
        (T'.induce ((Finset.univ.filter (fun w : {w : W // w ≠ z} => w.1 ∈ S) : Finset _) :
          Set {w : W // w ≠ z})).Reachable
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux ▸ u₀.2⟩⟩
          ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy ▸ v₀.2⟩⟩ from
      hlen p.length a b ⟨a.1, haS⟩ ⟨b.1, hbS⟩ rfl rfl p le_rfl hp
    intro k
    induction k with
    | zero =>
      intro x y u₀ v₀ hux hvy q hqlen _
      cases q with
      | nil =>
        have hxy : x = y := Subtype.ext (hux.symm.trans hvy)
        subst hxy
        exact SimpleGraph.Reachable.refl _
      | cons _ _ => simp at hqlen
    | succ k ih =>
      intro x y u₀ v₀ hux hvy q hqlen hqp
      cases q with
      | nil =>
        have hxy : x = y := Subtype.ext (hux.symm.trans hvy)
        subst hxy
        exact SimpleGraph.Reachable.refl _
      | @cons _ w _ hxw qrest =>
        have hqrest_path : qrest.IsPath := hqp.of_cons
        by_cases hwz : w.1 = z
        · cases qrest with
          | nil => exact (y.2 (hvy.symm.trans hwz)).elim
          | @cons _ w₂ _ hzw₂ qrest₂ =>
            have hxw_T : T.Adj x.1 z := hux ▸ hwz ▸ hxw
            have hzw₂_T : T.Adj z w₂.1 := hwz ▸ hzw₂
            have hw₂_ne_z : w₂.1 ≠ z := T.ne_of_adj hzw₂_T.symm
            have hxw₂_ne : x.1 ≠ w₂.1 := by
              intro heq
              have hnodup := hqp.support_nodup
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
              apply hnodup.1
              right
              have : u₀ = w₂ := Subtype.ext (hux.trans heq)
              rw [this]
              exact SimpleGraph.Walk.start_mem_support _
            have hxu : x.1 = u ∨ x.1 = v := (hnb_z_iff x.1).mp hxw_T.symm
            have hw₂u : w₂.1 = u ∨ w₂.1 = v := (hnb_z_iff w₂.1).mp hzw₂_T
            have hadj' : T'.Adj x ⟨w₂.1, hw₂_ne_z⟩ := by
              refine ⟨fun h => hxw₂_ne (congrArg Subtype.val h), ?_⟩
              rcases hxu with hx1 | hx1 <;> rcases hw₂u with hw1 | hw1
              · exact (hxw₂_ne (hx1.trans hw1.symm)).elim
              · exact Or.inr (Or.inl ⟨hx1, hw1⟩)
              · exact Or.inr (Or.inr ⟨hx1, hw1⟩)
              · exact (hxw₂_ne (hx1.trans hw1.symm)).elim
            have hstep : (T'.induce ((Finset.univ.filter (fun r : {w : W // w ≠ z} => r.1 ∈ S) :
                Finset _) : Set {w : W // w ≠ z})).Adj
                ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux ▸ u₀.2⟩⟩
                ⟨⟨w₂.1, hw₂_ne_z⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₂.2⟩⟩ := hadj'
            have htail := ih ⟨w₂.1, hw₂_ne_z⟩ y w₂ v₀ rfl hvy qrest₂
              (by simp at hqlen; omega) hqrest_path.of_cons
            exact hstep.reachable.trans htail
        · have hxw_T : T.Adj x.1 w.1 := hux ▸ hxw
          have hadj' : T'.Adj x ⟨w.1, hwz⟩ :=
            ⟨fun h => T.ne_of_adj hxw_T (congrArg Subtype.val h), Or.inl hxw_T⟩
          have hstep : (T'.induce ((Finset.univ.filter (fun r : {w : W // w ≠ z} => r.1 ∈ S) :
              Finset _) : Set {w : W // w ≠ z})).Adj
              ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux ▸ u₀.2⟩⟩
              ⟨⟨w.1, hwz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩ := hadj'
          have htail := ih ⟨w.1, hwz⟩ y w v₀ rfl hvy qrest (by simp at hqlen; omega) hqrest_path
          exact hstep.reachable.trans htail
  have hsub_conn : ∀ S : Finset W, (T.induce (S : Set W)).Connected → (S.erase z).Nonempty →
      (T'.induce ((Finset.univ.filter (fun a : {w : W // w ≠ z} => a.1 ∈ S) : Finset _) :
        Set {w : W // w ≠ z})).Connected := by
    intro S hSconn hSne
    obtain ⟨w₀, hw₀⟩ := hSne
    have : Nonempty ↑((Finset.univ.filter (fun a : {w : W // w ≠ z} => a.1 ∈ S) : Finset _) :
        Set {w : W // w ≠ z}) :=
      ⟨⟨⟨w₀, (Finset.mem_erase.mp hw₀).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hw₀).2⟩⟩⟩
    refine ⟨fun a b => ?_⟩
    have haS : a.1.1 ∈ S := (Finset.mem_filter.mp a.2).2
    have hbS : b.1.1 ∈ S := (Finset.mem_filter.mp b.2).2
    obtain ⟨p⟩ := hSconn ⟨a.1.1, haS⟩ ⟨b.1.1, hbS⟩
    exact hpath_to_T' S a.1 b.1 haS hbS p.toPath.1 p.toPath.2
  -- Connectedness of `T'`.
  have hT'_conn : T'.Connected := by
    have hSne : ((Finset.univ : Finset W).erase z).Nonempty :=
      ⟨u, Finset.mem_erase.mpr ⟨huz_ne, Finset.mem_univ u⟩⟩
    have hUconn : (T.induce ((Finset.univ : Finset W) : Set W)).Connected := by
      haveI : Nonempty ↑((Finset.univ : Finset W) : Set W) := ⟨⟨u, Finset.mem_univ u⟩⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨p⟩ := hT.connected a.1 b.1
      exact ⟨p.induce _ (fun _ _ => Finset.mem_univ _)⟩
    have hc := hsub_conn Finset.univ hUconn hSne
    haveI : Nonempty {w : W // w ≠ z} := ⟨⟨u, huz_ne⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨p⟩ := hc ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    exact ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩
  -- Exact degree preservation `T'.degree a = T.degree a.1`.
  have hdeg_eq : ∀ a : {w : W // w ≠ z}, T'.degree a = T.degree a.1 := by
    intro a
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hau : a.1 = u
    · -- `u` loses neighbor `z` and gains neighbor `v`.
      refine Finset.card_bij (fun b _ => if b.1 = v then z else b.1) (fun b hb => ?_)
        (fun b₁ hb₁ b₂ hb₂ heq => ?_) (fun w hw => ?_)
      · rw [SimpleGraph.mem_neighborFinset] at hb ⊢
        split_ifs with hbv
        · rw [hau]; exact hzu.symm
        · rcases hb.2 with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h1
          · exact (hbv h2).elim
          · exact (huv (hau.symm.trans h1)).elim
      · rw [SimpleGraph.mem_neighborFinset] at hb₁ hb₂
        split_ifs at heq with h1 h2 h2
        · exact Subtype.ext (h1.trans h2.symm)
        · exact (b₂.2 heq.symm).elim
        · exact (b₁.2 heq).elim
        · exact Subtype.ext heq
      · rw [SimpleGraph.mem_neighborFinset] at hw
        by_cases hwz : w = z
        · subst hwz
          refine ⟨⟨v, hvz_ne⟩, ?_, by simp⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => huv (hau.symm.trans (congrArg Subtype.val h)), Or.inr (Or.inl ⟨hau, rfl⟩)⟩
        · have hwv : w ≠ v := fun h => hna_uv (hau ▸ h ▸ hw)
          refine ⟨⟨w, hwz⟩, ?_, by simp [hwv]⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => T.ne_of_adj hw (congrArg Subtype.val h), Or.inl hw⟩
    · by_cases hav : a.1 = v
      · -- `v` loses neighbor `z` and gains neighbor `u`.
        refine Finset.card_bij (fun b _ => if b.1 = u then z else b.1) (fun b hb => ?_)
          (fun b₁ hb₁ b₂ hb₂ heq => ?_) (fun w hw => ?_)
        · rw [SimpleGraph.mem_neighborFinset] at hb ⊢
          split_ifs with hbu
          · rw [hav]; exact hzv.symm
          · rcases hb.2 with h1 | ⟨h1, _⟩ | ⟨_, h2⟩
            · exact h1
            · exact (hau h1).elim
            · exact (hbu h2).elim
        · rw [SimpleGraph.mem_neighborFinset] at hb₁ hb₂
          split_ifs at heq with h1 h2 h2
          · exact Subtype.ext (h1.trans h2.symm)
          · exact (b₂.2 heq.symm).elim
          · exact (b₁.2 heq).elim
          · exact Subtype.ext heq
        · rw [SimpleGraph.mem_neighborFinset] at hw
          by_cases hwz : w = z
          · subst hwz
            refine ⟨⟨u, huz_ne⟩, ?_, by simp⟩
            rw [SimpleGraph.mem_neighborFinset]
            exact ⟨fun h => huv.symm (hav.symm.trans (congrArg Subtype.val h)),
              Or.inr (Or.inr ⟨hav, rfl⟩)⟩
          · have hwu : w ≠ u := fun h => hna_uv (hav ▸ h ▸ hw).symm
            refine ⟨⟨w, hwz⟩, ?_, by simp [hwu]⟩
            rw [SimpleGraph.mem_neighborFinset]
            exact ⟨fun h => T.ne_of_adj hw (congrArg Subtype.val h), Or.inl hw⟩
      · -- `a ∉ {u, v}`: exact same neighbors!
        refine Finset.card_bij (fun b _ => b.1) (fun b hb => ?_)
          (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ?_)
        · rw [SimpleGraph.mem_neighborFinset] at hb ⊢
          rcases hb.2 with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1
          · exact (hau h1).elim
          · exact (hav h1).elim
        · rw [SimpleGraph.mem_neighborFinset] at hw
          have hwz : w ≠ z := by
            intro heq; subst heq
            rcases (hnb_z_iff a.1).mp hw.symm with h | h
            · exact hau h
            · exact hav h
          refine ⟨⟨w, hwz⟩, ?_, rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => T.ne_of_adj hw (congrArg Subtype.val h), Or.inl hw⟩
  -- Treehood via edge count.
  have hT'_edges : T'.edgeFinset.card + 1 = Fintype.card {w : W // w ≠ z} := by
    have hsum' := T'.sum_degrees_eq_twice_card_edges
    have hsum := T.sum_degrees_eq_twice_card_edges
    have hTcard := hT.card_edgeFinset
    have hcard_sub : Fintype.card {w : W // w ≠ z} + 1 = Fintype.card W := by
      have h : Fintype.card {w : W // ¬w = z} = Fintype.card W - 1 := by
        simpa [Fintype.card_unique] using Fintype.card_subtype_compl (fun w : W => w = z)
      have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨z⟩
      change Fintype.card {w : W // ¬w = z} + 1 = Fintype.card W
      omega
    have hsum_eq : (∑ a : {w : W // w ≠ z}, T'.degree a) + 2 = ∑ w : W, T.degree w := by
      have hsum_z := Finset.add_sum_erase Finset.univ (fun w => T.degree w) (Finset.mem_univ z)
      rw [hdeg_z] at hsum_z
      have hbij : ∑ a : {w : W // w ≠ z}, T'.degree a =
          ∑ w ∈ (Finset.univ : Finset W).erase z, T.degree w := by
        refine Finset.sum_bij (fun a _ => a.1)
          (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ a.1⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun w hw => ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩)
          (fun a _ => hdeg_eq a)
      omega
    omega
  have hT'_tree : T'.IsTree := isTree_of_connected_and_card_edgeFinset hT'_conn hT'_edges
  have hleaf_eq : leafCount T' = leafCount T := by
    unfold leafCount
    refine Finset.card_bij (fun a _ => a.1) (fun a ha => ?_)
      (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rwa [← hdeg_eq a]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hwz : w ≠ z := by intro h; subst h; omega
      refine ⟨⟨w, hwz⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hdeg_eq]; exact hw
  have hbranch_eq : branchCount T' = branchCount T := by
    unfold branchCount
    refine Finset.card_bij (fun a _ => a.1) (fun a ha => ?_)
      (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rwa [← hdeg_eq a]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hwz : w ≠ z := by intro h; subst h; omega
      refine ⟨⟨w, hwz⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hdeg_eq]; exact hw
  exact ⟨inferInstance, hT'_tree, hdeg_eq, hleaf_eq, hbranch_eq, hsub_conn⟩

/-- Base tree extracted from a reduced tree representation of a non-complete chordal graph `G`. -/
structure BaseTree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  n : ℕ
  T : SimpleGraph (Fin n)
  [decT : DecidableRel T.Adj]
  isTree : T.IsTree
  card_ge_two : 2 ≤ n
  I : Finset V
  I_indep : IsIndepFinset G I
  Q : V → Finset (Fin n)
  Q_nonempty : ∀ x : V, (Q x).Nonempty
  Q_conn : ∀ x : V, (T.induce (Q x : Set (Fin n))).Connected
  I_disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Q i) (Q j)
  I_card_le_two : ∀ i ∈ I, (Q i).card ≤ 2
  I_card_two_deg : ∀ i ∈ I, (Q i).card = 2 → ∀ w ∈ Q i, T.degree w = 2
  deg_le_two_in_I : ∀ w : Fin n, T.degree w ≤ 2 → ∃ i ∈ I, w ∈ Q i
  adj_of_inter : ∀ x y : V, x ≠ y → ¬Disjoint (Q x) (Q y) → G.Adj x y
  adj_bridge : ∀ x y : V, G.Adj x y →
    ¬Disjoint (Q x) (Q y) ∨
      ∃ t u : Fin n, T.Adj t u ∧ t ∈ Q x ∧ u ∈ Q y ∧ x ∉ I ∧ y ∉ I

/-- The host tree's adjacency decision procedure, registered as an instance. -/
instance BaseTree.instDecidableRelT {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (bt : BaseTree G) : DecidableRel bt.T.Adj :=
  bt.decT

/-- The gray edges of a base tree: edges whose two endpoints form `Q i` for some `i ∈ I`. -/
def BaseTree.E_gray {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (bt : BaseTree G) : Finset (Sym2 (Fin bt.n)) :=
  bt.T.edgeFinset.filter (fun e => ∃ i ∈ bt.I, ∀ w : Fin bt.n, w ∈ bt.Q i ↔ w ∈ e)

/-- The black edges of a base tree: `E(T) \ E_gray`. -/
def BaseTree.E_black {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (bt : BaseTree G) : Finset (Sym2 (Fin bt.n)) :=
  bt.T.edgeFinset \ bt.E_gray

/-- The set `U = V \ I` of non-`I` vertices. -/
def BaseTree.U {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (bt : BaseTree G) : Finset V :=
  Finset.univ \ bt.I

/-- Every gray edge of a base tree has a unique owner `i ∈ bt.I` with `∀ w, w ∈ Q i ↔ w ∈ e`. -/
theorem BaseTree.existsUnique_grayOwner {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (bt : BaseTree G) {e : Sym2 (Fin bt.n)} (he : e ∈ bt.E_gray) :
    ∃! i : V, i ∈ bt.I ∧ ∀ w : Fin bt.n, w ∈ bt.Q i ↔ w ∈ e := by
  have he' := Finset.mem_filter.mp he
  rcases he'.2 with ⟨i, hiI, hiQ⟩
  refine ⟨i, ⟨hiI, hiQ⟩, ?_⟩
  rintro j ⟨hjI, hjQ⟩
  by_contra hji
  have he_edge : e ∈ bt.T.edgeSet := SimpleGraph.mem_edgeFinset.mp he'.1
  induction e using Sym2.ind with
  | _ a b =>
    have ha_i : a ∈ bt.Q i := (hiQ a).mpr (Sym2.mem_mk_left a b)
    have ha_j : a ∈ bt.Q j := (hjQ a).mpr (Sym2.mem_mk_left a b)
    exact Finset.disjoint_left.mp (bt.I_disj j hjI i hiI hji) ha_j ha_i

/-- The unique vertex `i_e ∈ I` owning a gray edge `e`. -/
noncomputable def BaseTree.grayOwner {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (bt : BaseTree G) (e : {e // e ∈ bt.E_gray}) : V :=
  (bt.existsUnique_grayOwner e.2).exists.choose

theorem BaseTree.grayOwner_mem_I {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (bt : BaseTree G) (e : {e // e ∈ bt.E_gray}) : bt.grayOwner e ∈ bt.I :=
  (bt.existsUnique_grayOwner e.2).exists.choose_spec.1

theorem BaseTree.grayOwner_Q_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (bt : BaseTree G) (e : {e // e ∈ bt.E_gray}) (w : Fin bt.n) :
    w ∈ bt.Q (bt.grayOwner e) ↔ w ∈ e.1 :=
  (bt.existsUnique_grayOwner e.2).exists.choose_spec.2 w

theorem BaseTree.grayOwner_injective {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (bt : BaseTree G) : Function.Injective bt.grayOwner := by
  intro e₁ e₂ heq
  apply Subtype.ext
  have h1 : e₁.1 ∈ bt.T.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp e₁.2).1
  have h2 : e₂.1 ∈ bt.T.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp e₂.2).1
  rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with
    | _ a₂ b₂ =>
      have ha₁ : a₁ ∈ s(a₂, b₂) :=
        (bt.grayOwner_Q_iff ⟨s(a₂, b₂), he₂⟩ a₁).mp
          (heq ▸ (bt.grayOwner_Q_iff ⟨s(a₁, b₁), he₁⟩ a₁).mpr (Sym2.mem_mk_left a₁ b₁))
      have hb₁ : b₁ ∈ s(a₂, b₂) :=
        (bt.grayOwner_Q_iff ⟨s(a₂, b₂), he₂⟩ b₁).mp
          (heq ▸ (bt.grayOwner_Q_iff ⟨s(a₁, b₁), he₁⟩ b₁).mpr (Sym2.mem_mk_right a₁ b₁))
      have hab₁ : a₁ ≠ b₁ := bt.T.ne_of_adj h1
      simp only [Sym2.mem_iff] at ha₁ hb₁
      rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
      · exact (hab₁ rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hab₁ rfl).elim

/-- The gray edges of any base tree form a `ValidGrayMatching`. -/
theorem BaseTree.validGrayMatching {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (bt : BaseTree G) : ValidGrayMatching bt.T bt.E_gray where
  subset_edges := Finset.filter_subset _ _
  is_matching := by
    intro e₁ he₁ e₂ he₂ v hv₁ hv₂
    have hi₁ := bt.grayOwner_mem_I ⟨e₁, he₁⟩
    have hi₂ := bt.grayOwner_mem_I ⟨e₂, he₂⟩
    have hv_q1 : v ∈ bt.Q (bt.grayOwner ⟨e₁, he₁⟩) := (bt.grayOwner_Q_iff ⟨e₁, he₁⟩ v).mpr hv₁
    have hv_q2 : v ∈ bt.Q (bt.grayOwner ⟨e₂, he₂⟩) := (bt.grayOwner_Q_iff ⟨e₂, he₂⟩ v).mpr hv₂
    have heq_owner : bt.grayOwner ⟨e₁, he₁⟩ = bt.grayOwner ⟨e₂, he₂⟩ := by
      by_contra hne
      exact Finset.disjoint_left.mp (bt.I_disj _ hi₁ _ hi₂ hne) hv_q1 hv_q2
    exact congrArg Subtype.val (bt.grayOwner_injective heq_owner)
  endpoints_deg_two := by
    intro e he v hv
    have he_edge : e ∈ bt.T.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
    have hi := bt.grayOwner_mem_I ⟨e, he⟩
    have hcard2 : (bt.Q (bt.grayOwner ⟨e, he⟩)).card = 2 := by
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := bt.T.ne_of_adj he_edge
        have hq : bt.Q (bt.grayOwner ⟨s(a, b), he⟩) = {a, b} := by
          ext w
          simp only [bt.grayOwner_Q_iff ⟨s(a, b), he⟩ w, Sym2.mem_iff, Finset.mem_insert,
            Finset.mem_singleton]
        rw [hq, Finset.card_pair hab]
    exact bt.I_card_two_deg _ hi hcard2 v ((bt.grayOwner_Q_iff ⟨e, he⟩ v).mpr hv)

/-- Every leaf `s` of a base tree has an owner `i ∈ I` with `Q i = {s}`. -/
theorem BaseTree.leaf_singleton_I {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (bt : BaseTree G) {s : Fin bt.n} (hs : bt.T.degree s = 1) :
    ∃ i ∈ bt.I, bt.Q i = {s} := by
  obtain ⟨i, hiI, hsi⟩ := bt.deg_le_two_in_I s (by omega)
  refine ⟨i, hiI, ?_⟩
  have hle2 := bt.I_card_le_two i hiI
  have hpos : 1 ≤ (bt.Q i).card := Finset.card_pos.mpr ⟨s, hsi⟩
  have hne2 : (bt.Q i).card ≠ 2 := by
    intro h2
    have := bt.I_card_two_deg i hiI h2 s hsi
    omega
  have h1 : (bt.Q i).card = 1 := by omega
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp h1
  rw [ht, Finset.mem_singleton] at hsi
  rw [ht, hsi]

/-- If `i ∈ bt.I` and `Q i` contains both endpoints of an edge `e ∈ E(T)`, then `e ∈ bt.E_gray`
and `i = bt.grayOwner ⟨e, _⟩`. -/
theorem BaseTree.mem_E_gray_of_I_edge {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (bt : BaseTree G) {i : V} (hi : i ∈ bt.I) {t u : Fin bt.n} (hadj : bt.T.Adj t u)
    (ht : t ∈ bt.Q i) (hu : u ∈ bt.Q i) :
    ∃ he : s(t, u) ∈ bt.E_gray, bt.grayOwner ⟨s(t, u), he⟩ = i := by
  have hne : t ≠ u := bt.T.ne_of_adj hadj
  have hsub : ({t, u} : Finset (Fin bt.n)) ⊆ bt.Q i := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hle2 := bt.I_card_le_two i hi
  have hQeq : bt.Q i = {t, u} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; exact hle2)).symm
  have he : s(t, u) ∈ bt.E_gray := by
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, i, hi, fun w => ?_⟩
    rw [hQeq]; simp [Sym2.mem_iff]
  refine ⟨he, ?_⟩
  exact (bt.existsUnique_grayOwner he).unique
    ⟨bt.grayOwner_mem_I ⟨s(t, u), he⟩, bt.grayOwner_Q_iff ⟨s(t, u), he⟩⟩
    ⟨hi, fun w => by rw [hQeq]; simp [Sym2.mem_iff]⟩

/-- Construction of the base tree from any tree representation of a non-complete graph `G`,
without increasing `leafCount` or `branchCount`. -/
theorem exists_baseTree {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {T₀ : SimpleGraph W} [DecidableRel T₀.Adj]
    (rep₀ : TreeRep G T₀) (hnc : ∃ x y : V, x ≠ y ∧ ¬G.Adj x y) :
    ∃ bt : BaseTree G, leafCount bt.T ≤ leafCount T₀ ∧ branchCount bt.T ≤ branchCount T₀ := by
  classical
  obtain ⟨n, T₁, hdec₁, rep₁, hl₁, hb₁, _, hleaf₁⟩ := exists_reduced_treeRep rep₀
  have hn2 : 2 ≤ n := by
    by_contra hlt
    obtain ⟨x, y, hxy, hna⟩ := hnc
    exact hna (rep₁.complete_of_card_le_one (by simpa using (show n ≤ 1 by omega)) x y hxy)
  -- Step 1: Choose an inclusion-maximal valid independent set `I`.
  let IsValidI (J : Finset V) : Prop :=
    IsIndepFinset G J ∧
    (∀ i ∈ J, ∀ z ∈ rep₁.sub i, T₁.degree z ≤ 2) ∧
    (∀ i ∈ J, ∀ x : V, ¬(rep₁.sub x ⊂ rep₁.sub i))
  let validFamily : Finset (Finset V) := (Finset.univ : Finset V).powerset.filter IsValidI
  have hvalid_ne : validFamily.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    refine ⟨fun u hu => (Finset.notMem_empty u hu).elim,
      fun i hi => (Finset.notMem_empty i hi).elim,
      fun i hi => (Finset.notMem_empty i hi).elim⟩
  obtain ⟨I, hI_mem, hI_max⟩ := validFamily.exists_max_image Finset.card hvalid_ne
  have hI_valid : IsValidI I := (Finset.mem_filter.mp hI_mem).2
  rcases hI_valid with ⟨hI_indep, hI_deg2, hI_min⟩
  have hI_maximality : ∀ y : V, y ∉ I → ¬IsValidI (insert y I) := by
    intro y hyI hval
    have hmem : insert y I ∈ validFamily :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hval⟩
    have hle := hI_max (insert y I) hmem
    rw [Finset.card_insert_of_notMem hyI] at hle
    omega
  -- Step 2: Define the kept vertices `K ⊆ Fin n`.
  let K : Finset (Fin n) := Finset.univ.filter (fun z : Fin n =>
    T₁.degree z ≠ 2 ∨ ∃ i ∈ I, z ∈ rep₁.sub i ∧ ∃ w : Fin n, T₁.Adj z w ∧ w ∉ rep₁.sub i)
  have hK_deg : ∀ z : Fin n, T₁.degree z ≠ 2 → z ∈ K := fun z hz =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hz⟩
  have hI_nonK_nb : ∀ i ∈ I, ∀ z ∈ rep₁.sub i, z ∉ K → ∀ w : Fin n, T₁.Adj z w → w ∈ rep₁.sub i := by
    intro i hiI z hz hzK w hzw
    by_contra hw
    exact hzK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨i, hiI, hz, w, hzw, hw⟩⟩)
  -- Helper: every `rep₁.sub i` (`i ∈ I`) contains at least one vertex of `K`.
  have hsubI_meets_K : ∀ i ∈ I, (rep₁.sub i ∩ K).Nonempty := by
    intro i hiI
    by_cases hall : rep₁.sub i = Finset.univ
    · obtain ⟨z, _, _, hz1, _⟩ := exists_two_leaves_of_isTree rep₁.isTree (by simpa using hn2)
      exact ⟨z, Finset.mem_inter.mpr ⟨by rw [hall]; exact Finset.mem_univ z, hK_deg z (by omega)⟩⟩
    · obtain ⟨a, ha⟩ := rep₁.sub_nonempty i
      obtain ⟨b, hb⟩ : ∃ b : Fin n, b ∉ rep₁.sub i := by
        by_contra h; push Not at h; exact hall (Finset.eq_univ_iff_forall.mpr h)
      obtain ⟨p⟩ := rep₁.isTree.connected a b
      have hstep : ∃ u w : Fin n, u ∈ rep₁.sub i ∧ w ∉ rep₁.sub i ∧ T₁.Adj u w := by
        clear hall
        induction p with
        | nil => exact (hb ha).elim
        | @cons x y _ hxy _ ih =>
          by_cases hy : y ∈ rep₁.sub i
          · exact ih hy hb
          · exact ⟨x, y, ha, hy, hxy⟩
      obtain ⟨u, w, hu, hw, huw⟩ := hstep
      exact ⟨u, Finset.mem_inter.mpr ⟨hu,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨i, hiI, hu, w, huw, hw⟩⟩⟩⟩
  -- Property (a): `∀ x : V, (rep₁.sub x ∩ K).Nonempty`.
  have hprop_a : ∀ x : V, (rep₁.sub x ∩ K).Nonempty := by
    intro x
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hx_notK : ∀ z ∈ rep₁.sub x, z ∉ K := fun z hz hK => by
      have : z ∈ rep₁.sub x ∩ K := Finset.mem_inter.mpr ⟨hz, hK⟩
      rw [hempty] at this; exact Finset.notMem_empty z this
    have hx_deg2 : ∀ z ∈ rep₁.sub x, T₁.degree z = 2 := fun z hz => by
      by_contra hne; exact hx_notK z hz (hK_deg z hne)
    by_cases hhit : ∃ i ∈ I, ¬Disjoint (rep₁.sub x) (rep₁.sub i)
    · obtain ⟨i, hiI, hnd⟩ := hhit
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨z₀, hz₀x, hz₀i⟩ := hnd
      -- Walk induction: `rep₁.sub x ⊆ rep₁.sub i`.
      have hsub_xi : rep₁.sub x ⊆ rep₁.sub i := by
        intro w hwx
        obtain ⟨p⟩ := rep₁.sub_conn x ⟨z₀, hz₀x⟩ ⟨w, hwx⟩
        have hstep : ∀ {a b : ↑(rep₁.sub x : Set (Fin n))},
            (T₁.induce (rep₁.sub x : Set (Fin n))).Walk a b → a.1 ∈ rep₁.sub i → b.1 ∈ rep₁.sub i := by
          intro a b q ha_i
          induction q with
          | nil => exact ha_i
          | @cons u v _ huv _ ih =>
            exact ih (hI_nonK_nb i hiI u.1 ha_i (hx_notK u.1 u.2) v.1 huv)
        exact hstep p hz₀i
      -- Since `rep₁.sub i ∩ K` is nonempty while `rep₁.sub x ∩ K = ∅`, `rep₁.sub x ⊂ rep₁.sub i`.
      have hssub : rep₁.sub x ⊂ rep₁.sub i := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hsub_xi, fun heq => ?_⟩
        obtain ⟨k, hk⟩ := hsubI_meets_K i hiI
        rw [← heq] at hk
        rw [hempty] at hk; exact Finset.notMem_empty k hk
      exact hI_min i hiI x hssub
    · -- `rep₁.sub x` is disjoint from every `rep₁.sub i` (`i ∈ I`).
      push Not at hhit
      let Cands : Finset V := Finset.univ.filter (fun y : V => rep₁.sub y ⊆ rep₁.sub x)
      have hCne : Cands.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subset.rfl⟩⟩
      obtain ⟨y, hyC, hymin⟩ := Cands.exists_min_image (fun y => (rep₁.sub y).card) hCne
      have hy_sub : rep₁.sub y ⊆ rep₁.sub x := (Finset.mem_filter.mp hyC).2
      have hy_notI : y ∉ I := by
        intro hyI
        have hdisj := hhit y hyI
        obtain ⟨w, hw⟩ := rep₁.sub_nonempty y
        exact Finset.disjoint_left.mp hdisj (hy_sub hw) hw
      have hval_ins : IsValidI (insert y I) := by
        refine ⟨?_, ?_, ?_⟩
        · intro u hu v hv hadj
          simp only [Finset.mem_insert] at hu hv
          rcases hu with rfl | hu <;> rcases hv with rfl | hv
          · exact G.loopless.irrefl _ hadj
          · have hnd := (rep₁.adj_iff u v (G.ne_of_adj hadj)).mp hadj
            rw [Finset.not_disjoint_iff] at hnd
            rcases hnd with ⟨w, hwy, hwv⟩
            exact Finset.disjoint_left.mp (hhit v hv) (hy_sub hwy) hwv
          · have hnd := (rep₁.adj_iff u v (G.ne_of_adj hadj)).mp hadj
            rw [Finset.not_disjoint_iff] at hnd
            rcases hnd with ⟨w, hwu, hwy⟩
            exact Finset.disjoint_left.mp (hhit u hu) (hy_sub hwy) hwu
          · exact hI_indep u hu v hv hadj
        · intro i hi z hz
          simp only [Finset.mem_insert] at hi
          rcases hi with rfl | hi
          · rw [hx_deg2 z (hy_sub hz)]
          · exact hI_deg2 i hi z hz
        · intro i hi v hssub
          simp only [Finset.mem_insert] at hi
          rcases hi with rfl | hi
          · have hvC : v ∈ Cands :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hssub.subset.trans hy_sub⟩
            have hle := hymin v hvC
            have hlt := Finset.card_lt_card hssub
            omega
          · exact hI_min i hi v hssub
      exact hI_maximality y hy_notI hval_ins
  -- Property (b): `∀ z ∈ K, T₁.degree z ≤ 2 → ∃ i ∈ I, z ∈ rep₁.sub i`.
  have hprop_b : ∀ z ∈ K, T₁.degree z ≤ 2 → ∃ i ∈ I, z ∈ rep₁.sub i := by
    intro z hzK hdeg
    have h1 := tree_one_le_degree rep₁.isTree (by simpa using hn2) z
    by_cases h2 : T₁.degree z = 2
    · rcases (Finset.mem_filter.mp hzK).2 with hne | ⟨i, hiI, hzi, _⟩
      · exact (hne h2).elim
      · exact ⟨i, hiI, hzi⟩
    · have hz1 : T₁.degree z = 1 := by omega
      obtain ⟨x, hx_eq⟩ := hleaf₁ hn2 z hz1
      by_cases hxI : x ∈ I
      · exact ⟨x, hxI, by rw [hx_eq]; simp⟩
      · have hnotval := hI_maximality x hxI
        have hex_adj : ∃ i ∈ I, G.Adj x i := by
          by_contra hno; push Not at hno
          apply hnotval
          refine ⟨?_, ?_, ?_⟩
          · intro u hu v hv hadj
            simp only [Finset.mem_insert] at hu hv
            rcases hu with rfl | hu <;> rcases hv with rfl | hv
            · exact G.loopless.irrefl _ hadj
            · exact hno v hv hadj
            · exact hno u hu hadj.symm
            · exact hI_indep u hu v hv hadj
          · intro i hi w hw
            simp only [Finset.mem_insert] at hi
            rcases hi with rfl | hi
            · rw [hx_eq, Finset.mem_singleton] at hw; rw [hw, hz1]; omega
            · exact hI_deg2 i hi w hw
          · intro i hi v hssub
            simp only [Finset.mem_insert] at hi
            rcases hi with rfl | hi
            · rw [hx_eq] at hssub
              have hlt := Finset.card_lt_card hssub
              rw [Finset.card_singleton] at hlt
              have hpos := (rep₁.sub_nonempty v).card_pos
              omega
            · exact hI_min i hi v hssub
        obtain ⟨i, hiI, hxi⟩ := hex_adj
        have hnd := (rep₁.adj_iff x i (G.ne_of_adj hxi)).mp hxi
        rw [hx_eq, Finset.not_disjoint_iff] at hnd
        rcases hnd with ⟨w, hw, hwi⟩
        rw [Finset.mem_singleton.mp hw] at hwi
        exact ⟨i, hiI, hwi⟩
  -- Property (c): `∀ i ∈ I, (rep₁.sub i ∩ K).card ≤ 2` and if `= 2` then both ends have deg 2.
  have hI_disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (rep₁.sub i) (rep₁.sub j) := by
    intro i hi j hj hij
    by_contra hnd
    exact hI_indep i hi j hj ((rep₁.adj_iff i j hij).mpr hnd)
  have hprop_c : ∀ i ∈ I, (rep₁.sub i ∩ K).card ≤ 2 ∧
      ((rep₁.sub i ∩ K).card = 2 → ∀ z ∈ rep₁.sub i ∩ K, T₁.degree z = 2) := by
    intro i hiI
    by_cases h1 : (rep₁.sub i).card ≤ 1
    · have hle : (rep₁.sub i ∩ K).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_left).trans h1
      exact ⟨by omega, fun h2 => by omega⟩
    · have hge2 : 2 ≤ (rep₁.sub i).card := by omega
      -- No vertex of `rep₁.sub i` has degree 1 (else `F_x = {z} ⊂ F_i`, contradicting `hI_min`).
      have hall_deg2 : ∀ z ∈ rep₁.sub i, T₁.degree z = 2 := by
        intro z hzi
        have hlo := tree_one_le_degree rep₁.isTree (by simpa using hn2) z
        have hhi := hI_deg2 i hiI z hzi
        by_contra hne2
        have hz1 : T₁.degree z = 1 := by omega
        obtain ⟨x, hx_eq⟩ := hleaf₁ hn2 z hz1
        have hssub : rep₁.sub x ⊂ rep₁.sub i := by
          rw [hx_eq, Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.singleton_subset_iff.mpr hzi, fun heq => ?_⟩
          have := congrArg Finset.card heq
          rw [Finset.card_singleton] at this; omega
        exact hI_min i hiI x hssub
      -- Every `z ∈ rep₁.sub i ∩ K` has a neighbor outside `rep₁.sub i`, so its induced degree in
      -- `T₁[rep₁.sub i]` is `≤ 1`.
      let H := T₁.induce (rep₁.sub i : Set (Fin n))
      have hHtree : H.IsTree := isTree_induce_of_connected rep₁.isTree (rep₁.sub_conn i)
      have hHsum : ∑ z : ↑(rep₁.sub i : Set (Fin n)), H.degree z =
          2 * (rep₁.sub i).card - 2 := by
        have h1 := H.sum_degrees_eq_twice_card_edges
        have h2 := hHtree.card_edgeFinset
        have h3 : Fintype.card ↑(rep₁.sub i : Set (Fin n)) = (rep₁.sub i).card :=
          Fintype.card_coe (rep₁.sub i)
        omega
      have hdeg_le : ∀ z : ↑(rep₁.sub i : Set (Fin n)),
          H.degree z + (if z.1 ∈ K then 1 else 0) ≤ 2 := by
        intro z
        have hsub_nb : (H.neighborFinset z).image Subtype.val ⊆ T₁.neighborFinset z.1 := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
          exact (SimpleGraph.mem_neighborFinset T₁ z.1 y.1).mpr
            ((SimpleGraph.mem_neighborFinset H z y).mp hy)
        have hle2 : H.degree z ≤ 2 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← Finset.card_image_of_injective _ Subtype.val_injective]
          calc ((H.neighborFinset z).image Subtype.val).card
              ≤ (T₁.neighborFinset z.1).card := Finset.card_le_card hsub_nb
            _ = T₁.degree z.1 := SimpleGraph.card_neighborFinset_eq_degree (G := T₁) (v := z.1)
            _ = 2 := hall_deg2 z.1 z.2
        split_ifs with hzK
        · -- `z.1 ∈ K` and `T₁.degree z.1 = 2`, so `z.1` has a neighbor `w ∉ rep₁.sub i`.
          rcases (Finset.mem_filter.mp hzK).2 with hne | ⟨j, hjI, hzj, w, hzw, hwj⟩
          · exact (hne (hall_deg2 z.1 z.2)).elim
          · have hji : j = i := by
              by_contra hne
              exact Finset.disjoint_left.mp (hI_disj j hjI i hiI hne) hzj z.2
            subst hji
            have hssub_nb : (H.neighborFinset z).image Subtype.val ⊂ T₁.neighborFinset z.1 := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨hsub_nb, fun heq => ?_⟩
              have hw_in : w ∈ (H.neighborFinset z).image Subtype.val := by
                rw [heq]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hzw
              rcases Finset.mem_image.mp hw_in with ⟨y, _, rfl⟩
              exact hwj y.2
            have hlt := Finset.card_lt_card hssub_nb
            rw [Finset.card_image_of_injective _ Subtype.val_injective,
              SimpleGraph.card_neighborFinset_eq_degree,
              SimpleGraph.card_neighborFinset_eq_degree, hall_deg2 z.1 z.2] at hlt
            omega
        · omega
      have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun z _ => hdeg_le z)
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Finset.sum_boole, Nat.cast_id] at hsum_le
      have hcoe : Fintype.card ↑(rep₁.sub i : Set (Fin n)) = (rep₁.sub i).card :=
        Fintype.card_coe (rep₁.sub i)
      have hfilt_eq : (Finset.univ.filter (fun z : ↑(rep₁.sub i : Set (Fin n)) => z.1 ∈ K)).card =
          (rep₁.sub i ∩ K).card := by
        refine Finset.card_bij (fun z _ => z.1)
          (fun z hz => Finset.mem_inter.mpr ⟨z.2, (Finset.mem_filter.mp hz).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun w hw => ⟨⟨w, (Finset.mem_inter.mp hw).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hw).2⟩, rfl⟩)
      rw [hHsum, hcoe] at hsum_le
      rw [← hfilt_eq]
      refine ⟨by omega, fun _ z hz => hall_deg2 z (Finset.mem_inter.mp hz).1⟩
  -- Step 3: Inductively suppress all vertices outside `K`.
  suffices hsup : ∀ (k : ℕ) (m : ℕ) (T : SimpleGraph (Fin m)) [DecidableRel T.Adj]
      (K' : Finset (Fin m)) (Q' : V → Finset (Fin m)),
      (K'ᶜ).card = k →
      T.IsTree → 2 ≤ m →
      (∀ z : Fin m, T.degree z ≠ 2 → z ∈ K') →
      (∀ x : V, (Q' x ∩ K').Nonempty) →
      (∀ x : V, (T.induce (Q' x : Set (Fin m))).Connected) →
      (∀ i ∈ I, ∀ z ∈ Q' i, z ∉ K' → ∀ w : Fin m, T.Adj z w → w ∈ Q' i) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Q' i) (Q' j)) →
      (∀ i ∈ I, (Q' i ∩ K').card ≤ 2 ∧
        ((Q' i ∩ K').card = 2 → ∀ w ∈ Q' i ∩ K', T.degree w = 2)) →
      (∀ w ∈ K', T.degree w ≤ 2 → ∃ i ∈ I, w ∈ Q' i) →
      (∀ x y : V, x ≠ y → ¬Disjoint (Q' x) (Q' y) → G.Adj x y) →
      (∀ x y : V, G.Adj x y →
        ¬Disjoint (Q' x) (Q' y) ∨
          ∃ t u : Fin m, T.Adj t u ∧ t ∈ Q' x ∧ u ∈ Q' y ∧ x ∉ I ∧ y ∉ I) →
      ∃ bt : BaseTree G, leafCount bt.T = leafCount T ∧ branchCount bt.T = branchCount T by
    obtain ⟨bt, hle, hbe⟩ := hsup (Kᶜ).card n T₁ K rep₁.sub rfl rep₁.isTree hn2
      hK_deg hprop_a rep₁.sub_conn hI_nonK_nb hI_disj hprop_c hprop_b
      (fun x y hxy hnd => (rep₁.adj_iff x y hxy).mpr hnd)
      (fun x y hadj => Or.inl ((rep₁.adj_iff x y (G.ne_of_adj hadj)).mp hadj))
    exact ⟨bt, by omega, by omega⟩
  intro k
  induction k with
  | zero =>
    intro m T _ K' Q' hK0 hTtree hm2 _ hQa hQconn _ hIdisj hIcard hdegI hadjOf hbridge
    have hKuniv : K' = Finset.univ := by
      have := Finset.card_eq_zero.mp hK0
      rwa [Finset.compl_eq_empty_iff] at this
    subst hKuniv
    simp only [Finset.inter_univ] at hQa hIcard
    exact ⟨⟨m, T, hTtree, hm2, I, hI_indep, Q', hQa, hQconn, hIdisj,
      fun i hi => (hIcard i hi).1, fun i hi => (hIcard i hi).2,
      fun w hw => hdegI w (Finset.mem_univ w) hw, hadjOf, hbridge⟩, rfl, rfl⟩
  | succ k ih =>
    intro m T _ K' Q' hKcard hTtree hm2 hKdeg hQa hQconn hInonK hIdisj hIcard hdegI hadjOf hbridge
    have hne : (K'ᶜ).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z, hzC⟩ := hne
    have hz_notK : z ∉ K' := Finset.mem_compl.mp hzC
    have hz_deg2 : T.degree z = 2 := by
      by_contra hne2; exact hz_notK (hKdeg z hne2)
    have hnb2 : (T.neighborFinset z).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hz_deg2]
    obtain ⟨u, v, huv, hnb_eq⟩ := Finset.card_eq_two.mp hnb2
    have hzu : T.Adj z u := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hnb_eq]; simp)
    have hzv : T.Adj z v := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hnb_eq]; simp)
    have huz_ne : u ≠ z := T.ne_of_adj hzu.symm
    have hvz_ne : v ≠ z := T.ne_of_adj hzv.symm
    obtain ⟨_, hT1_tree, hdeg1, hleaf1, hbranch1, hconn1⟩ :=
      suppressDegTwo_props hTtree hnb_eq huv
    let T1 := suppressDegTwoGraph T z u v
    let K1 : Finset {w : Fin m // w ≠ z} := Finset.univ.filter (fun a => a.1 ∈ K')
    let Q1 : V → Finset {w : Fin m // w ≠ z} := fun x => Finset.univ.filter (fun a => a.1 ∈ Q' x)
    -- Every `Q' x` has an element in `K'`, hence `≠ z`, so `(Q' x).erase z` is nonempty.
    have hQerase_ne : ∀ x : V, ((Q' x).erase z).Nonempty := fun x => by
      obtain ⟨w, hw⟩ := hQa x
      have hwx := (Finset.mem_inter.mp hw).1
      have hwK := (Finset.mem_inter.mp hw).2
      exact ⟨w, Finset.mem_erase.mpr ⟨fun h => hz_notK (h ▸ hwK), hwx⟩⟩
    -- Helper: if `z ∈ Q' x`, then `u ∈ Q' x` or `v ∈ Q' x` (since `Q' x` is connected and has another node).
    have hz_has_nb : ∀ x : V, z ∈ Q' x → u ∈ Q' x ∨ v ∈ Q' x := fun x hzx => by
      obtain ⟨w, hw⟩ := hQerase_ne x
      obtain ⟨p⟩ := hQconn x ⟨z, hzx⟩ ⟨w, (Finset.mem_erase.mp hw).2⟩
      have hne_p : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne
        (fun h => (Finset.mem_erase.mp hw).1 (congrArg Subtype.val h).symm)
      have hadj : T.Adj z p.snd.1 := p.adj_snd hne_p
      have hmem : p.snd.1 ∈ T.neighborFinset z := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
      rw [hnb_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · left; exact h ▸ p.snd.2
      · right; exact h ▸ p.snd.2
    -- Map `{w : Fin m // w ≠ z}` to `Fin (m - 1)`.
    have hm1_ge2 : 2 ≤ m - 1 := by
      have h3 : 3 ≤ m := by
        have hsub : ({z, u, v} : Finset (Fin m)).card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
        rw [Fintype.card_fin] at hsub
        have hcard3 : ({z, u, v} : Finset (Fin m)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair huv]
          simp [huz_ne.symm, hvz_ne.symm]
        omega
      omega
    let e : {w : Fin m // w ≠ z} ≃ Fin (m - 1) := by
      have hc : Fintype.card {w : Fin m // w ≠ z} = m - 1 := by
        have h := Fintype.card_subtype_compl (fun w : Fin m => w = z)
        simp only [Fintype.card_unique, Fintype.card_fin] at h
        exact h
      exact (Fintype.equivFin _).trans (Fin.castOrderIso hc).toEquiv
    let T2 := graphMapEquiv T1 e
    let K2 : Finset (Fin (m - 1)) := K1.image e
    let Q2 : V → Finset (Fin (m - 1)) := fun x => (Q1 x).image e
    have hK2_compl : (K2ᶜ).card = k := by
      have hK1_card : K1.card = K'.card := by
        refine Finset.card_bij (fun a _ => a.1) (fun a ha => (Finset.mem_filter.mp ha).2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun w hw => ⟨⟨w, fun h => hz_notK (h ▸ hw)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
      have hK2_card : K2.card = K'.card := by
        rw [Finset.card_image_of_injective _ e.injective, hK1_card]
      have hKc : (K'ᶜ).card = m - K'.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hK2c : (K2ᶜ).card = (m - 1) - K2.card := by rw [Finset.card_compl, Fintype.card_fin]
      omega
    -- Verify the invariants on `(T1, K1, Q1)` first, then transport via `e`.
    have h1_bridge : ∀ x y : V, G.Adj x y →
        ¬Disjoint (Q1 x) (Q1 y) ∨
          ∃ t₁ t₂ : {w : Fin m // w ≠ z}, T1.Adj t₁ t₂ ∧ t₁ ∈ Q1 x ∧ t₂ ∈ Q1 y ∧ x ∉ I ∧ y ∉ I := by
      intro x y hadj
      rcases hbridge x y hadj with hnd | ⟨t, s, hts, htx, hsy, hxI, hyI⟩
      · rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨w, hwx, hwy⟩ := hnd
        by_cases hwz : w = z
        · rw [hwz] at hwx hwy
          have hxnb := hz_has_nb x hwx
          have hynb := hz_has_nb y hwy
          by_cases hux : u ∈ Q' x <;> by_cases huy : u ∈ Q' y
          · left; exact Finset.not_disjoint_iff.mpr ⟨⟨u, huz_ne⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩⟩
          · have hvy : v ∈ Q' y := hynb.resolve_left huy
            by_cases hvx : v ∈ Q' x
            · left; exact Finset.not_disjoint_iff.mpr ⟨⟨v, hvz_ne⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩⟩
            · right
              have hxI : x ∉ I := fun hxI => hvx (hInonK x hxI z hwx hz_notK v hzv)
              have hyI : y ∉ I := fun hyI => huy (hInonK y hyI z hwy hz_notK u hzu)
              refine ⟨⟨u, huz_ne⟩, ⟨v, hvz_ne⟩,
                ⟨fun h => huv (congrArg Subtype.val h), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩, hxI, hyI⟩
          · have hvx : v ∈ Q' x := hxnb.resolve_left hux
            by_cases hvy : v ∈ Q' y
            · left; exact Finset.not_disjoint_iff.mpr ⟨⟨v, hvz_ne⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩⟩
            · right
              have hxI : x ∉ I := fun hxI => hux (hInonK x hxI z hwx hz_notK u hzu)
              have hyI : y ∉ I := fun hyI => hvy (hInonK y hyI z hwy hz_notK v hzv)
              refine ⟨⟨v, hvz_ne⟩, ⟨u, huz_ne⟩,
                ⟨fun h => huv.symm (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩, hxI, hyI⟩
          · have hvx : v ∈ Q' x := hxnb.resolve_left hux
            have hvy : v ∈ Q' y := hynb.resolve_left huy
            left; exact Finset.not_disjoint_iff.mpr ⟨⟨v, hvz_ne⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩⟩
        · left; exact Finset.not_disjoint_iff.mpr ⟨⟨w, hwz⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy⟩⟩
      · by_cases htz : t = z
        · rw [htz] at hts htx
          have hs_nb : s = u ∨ s = v := by
            have hm : s ∈ T.neighborFinset z := (SimpleGraph.mem_neighborFinset _ _ _).mpr hts
            rw [hnb_eq, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
          have hxnb := hz_has_nb x htx
          rcases hs_nb with hsu | hsv
          · rw [hsu] at hsy
            rcases hxnb with hux | hvx
            · left; exact Finset.not_disjoint_iff.mpr ⟨⟨u, huz_ne⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsy⟩⟩
            · right; exact ⟨⟨v, hvz_ne⟩, ⟨u, huz_ne⟩,
                ⟨fun h => huv.symm (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsy⟩, hxI, hyI⟩
          · rw [hsv] at hsy
            rcases hxnb with hux | hvx
            · right; exact ⟨⟨u, huz_ne⟩, ⟨v, hvz_ne⟩,
                ⟨fun h => huv (congrArg Subtype.val h), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsy⟩, hxI, hyI⟩
            · left; exact Finset.not_disjoint_iff.mpr ⟨⟨v, hvz_ne⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsy⟩⟩
        · by_cases hsz : s = z
          · rw [hsz] at hts hsy
            have ht_nb : t = u ∨ t = v := by
              have hm : t ∈ T.neighborFinset z := (SimpleGraph.mem_neighborFinset _ _ _).mpr hts.symm
              rw [hnb_eq, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
            have hynb := hz_has_nb y hsy
            rcases ht_nb with htu | htv
            · rw [htu] at htx
              rcases hynb with huy | hvy
              · left; exact Finset.not_disjoint_iff.mpr ⟨⟨u, huz_ne⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, htx⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩⟩
              · right; exact ⟨⟨u, huz_ne⟩, ⟨v, hvz_ne⟩,
                  ⟨fun h => huv (congrArg Subtype.val h), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, htx⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩, hxI, hyI⟩
            · rw [htv] at htx
              rcases hynb with huy | hvy
              · right; exact ⟨⟨v, hvz_ne⟩, ⟨u, huz_ne⟩,
                  ⟨fun h => huv.symm (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, htx⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩, hxI, hyI⟩
              · left; exact Finset.not_disjoint_iff.mpr ⟨⟨v, hvz_ne⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, htx⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩⟩
          · right; exact ⟨⟨t, htz⟩, ⟨s, hsz⟩,
              ⟨fun h => T.ne_of_adj hts (congrArg Subtype.val h), Or.inl hts⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, htx⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsy⟩, hxI, hyI⟩
    have h1_nonK : ∀ i ∈ I, ∀ a ∈ Q1 i, a ∉ K1 → ∀ b : {w : Fin m // w ≠ z}, T1.Adj a b → b ∈ Q1 i := by
      intro i hiI a haQ haK b hab
      have haQ' : a.1 ∈ Q' i := (Finset.mem_filter.mp haQ).2
      have haK' : a.1 ∉ K' := fun h => haK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hab.2 with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hInonK i hiI a.1 haQ' haK' b.1 h1
      · have hz_in : z ∈ Q' i := hInonK i hiI a.1 haQ' haK' z (h1 ▸ hzu.symm)
        exact h2 ▸ hInonK i hiI z hz_in hz_notK v hzv
      · have hz_in : z ∈ Q' i := hInonK i hiI a.1 haQ' haK' z (h1 ▸ hzv.symm)
        exact h2 ▸ hInonK i hiI z hz_in hz_notK u hzu
    have h1_inter_card : ∀ i : V, (Q2 i ∩ K2).card = (Q' i ∩ K').card := by
      intro i
      have heq : Q2 i ∩ K2 = (Q1 i ∩ K1).image e := by
        ext w; simp only [Q2, K2, Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
          exact ⟨a, ⟨ha, (e.injective hba) ▸ hb⟩, rfl⟩
        · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
          exact ⟨⟨a, ha1, rfl⟩, ⟨a, ha2, rfl⟩⟩
      rw [heq, Finset.card_image_of_injective _ e.injective]
      refine Finset.card_bij (fun a _ => a.1) (fun a ha => ?_)
        (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ?_)
      · rw [Finset.mem_inter] at ha ⊢
        exact ⟨(Finset.mem_filter.mp ha.1).2, (Finset.mem_filter.mp ha.2).2⟩
      · rw [Finset.mem_inter] at hw
        exact ⟨⟨w, fun h => hz_notK (h ▸ hw.2)⟩,
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩⟩, rfl⟩
    -- Apply induction hypothesis to `(T2, K2, Q2)`!
    obtain ⟨bt, hlt, hbt⟩ := ih (m - 1) T2 K2 Q2 hK2_compl
      (graphMapEquiv_isTree e hT1_tree) hm1_ge2
      (fun w hw => by
        have hdeg_orig : T.degree (e.symm w).1 ≠ 2 := by
          have := graphMapEquiv_degree (T := T1) e (e.symm w)
          rw [e.apply_symm_apply, hdeg1] at this
          dsimp only [T2] at hw
          omega
        exact Finset.mem_image.mpr ⟨e.symm w,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKdeg _ hdeg_orig⟩, e.apply_symm_apply w⟩)
      (fun x => by
        obtain ⟨w, hw⟩ := hQa x
        rw [Finset.mem_inter] at hw
        have hwz : w ≠ z := fun h => hz_notK (h ▸ hw.2)
        exact ⟨e ⟨w, hwz⟩, Finset.mem_inter.mpr
          ⟨Finset.mem_image_of_mem e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.1⟩),
           Finset.mem_image_of_mem e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩)⟩⟩)
      (fun x => by
        have hc := hconn1 (Q' x) (hQconn x) (hQerase_ne x)
        haveI : Nonempty ↑(Q2 x : Set (Fin (m - 1))) := by
          obtain ⟨w, hw⟩ := hQerase_ne x
          exact ⟨⟨e ⟨w, (Finset.mem_erase.mp hw).1⟩,
            Finset.mem_image_of_mem e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_erase.mp hw).2⟩)⟩⟩
        refine ⟨fun a b => ?_⟩
        have ha : e.symm a.1 ∈ Q1 x := by
          rcases Finset.mem_image.mp a.2 with ⟨c, hc', heq⟩
          rwa [← heq, e.symm_apply_apply]
        have hb : e.symm b.1 ∈ Q1 x := by
          rcases Finset.mem_image.mp b.2 with ⟨c, hc', heq⟩
          rwa [← heq, e.symm_apply_apply]
        obtain ⟨p⟩ := hc ⟨e.symm a.1, ha⟩ ⟨e.symm b.1, hb⟩
        let f : (T1.induce (Q1 x : Set {w : Fin m // w ≠ z})) →g
            (T2.induce (Q2 x : Set (Fin (m - 1)))) :=
          { toFun := fun c => ⟨e c.1, Finset.mem_image_of_mem e c.2⟩
            map_rel' := fun {c d} hcd => by
              change T1.Adj (e.symm (e c.1)) (e.symm (e d.1)); simpa using hcd }
        exact ⟨(p.map f).copy (Subtype.ext (e.apply_symm_apply a.1))
          (Subtype.ext (e.apply_symm_apply b.1))⟩)
      (fun i hiI w hwQ hwK w' hww' => by
        have haQ : e.symm w ∈ Q1 i := by
          rcases Finset.mem_image.mp hwQ with ⟨a, ha, heq⟩; rwa [← heq, e.symm_apply_apply]
        have haK : e.symm w ∉ K1 := fun h => hwK
          (Finset.mem_image.mpr ⟨e.symm w, h, e.apply_symm_apply w⟩)
        have hadj1 : T1.Adj (e.symm w) (e.symm w') := hww'
        have hbQ := h1_nonK i hiI (e.symm w) haQ haK (e.symm w') hadj1
        have := Finset.mem_image_of_mem e hbQ
        rwa [e.apply_symm_apply] at this)
      (fun i hi j hj hij => by
        rw [Finset.disjoint_left]
        intro w hwi hwj
        rcases Finset.mem_image.mp hwi with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hwj with ⟨b, hb, hba⟩
        have hab : a = b := e.injective hba.symm
        subst hab
        exact Finset.disjoint_left.mp (hIdisj i hi j hj hij)
          (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
      (fun i hi => by
        refine ⟨by rw [h1_inter_card]; exact (hIcard i hi).1, fun h2 w hw => ?_⟩
        rw [h1_inter_card] at h2
        rw [Finset.mem_inter] at hw
        rcases Finset.mem_image.mp hw.1 with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hw.2 with ⟨b, hb, hba⟩
        have hab : a = b := e.injective hba.symm
        subst hab
        rw [graphMapEquiv_degree e a, hdeg1 a]
        exact (hIcard i hi).2 h2 a.1
          (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩))
      (fun w hwK hdeg2 => by
        rcases Finset.mem_image.mp hwK with ⟨a, ha, rfl⟩
        rw [graphMapEquiv_degree e a, hdeg1 a] at hdeg2
        obtain ⟨i, hiI, hai⟩ := hdegI a.1 (Finset.mem_filter.mp ha).2 hdeg2
        exact ⟨i, hiI, Finset.mem_image_of_mem e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai⟩)⟩)
      (fun x y hxy hnd => by
        rw [Finset.not_disjoint_iff] at hnd
        rcases hnd with ⟨w, hwx, hwy⟩
        rcases Finset.mem_image.mp hwx with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hwy with ⟨b, hb, hba⟩
        have hab : a = b := e.injective hba.symm
        subst hab
        exact hadjOf x y hxy (Finset.not_disjoint_iff.mpr
          ⟨a.1, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩))
      (fun x y hadj => by
        rcases h1_bridge x y hadj with hnd | ⟨t₁, t₂, h12, ht1, ht2, hxI, hyI⟩
        · left
          rw [Finset.not_disjoint_iff] at hnd ⊢
          rcases hnd with ⟨a, ha1, ha2⟩
          exact ⟨e a, Finset.mem_image_of_mem e ha1, Finset.mem_image_of_mem e ha2⟩
        · right
          refine ⟨e t₁, e t₂, ?_, Finset.mem_image_of_mem e ht1,
            Finset.mem_image_of_mem e ht2, hxI, hyI⟩
          change T1.Adj (e.symm (e t₁)) (e.symm (e t₂))
          simpa using h12)
    rw [graphMapEquiv_leafCount e, hleaf1] at hlt
    rw [graphMapEquiv_branchCount e, hbranch1] at hbt
    exact ⟨bt, hlt, hbt⟩

end BaseTreeConstruction

/-! ## Section 4: Tree-Structured Hypergraph Systems & Atomic Huang Theorem 1.1 -/

section HypergraphSystem

/-- A tree-structured hypergraph system on a finite tree `T` with ground set `U`
(Huang `arXiv:2608.10193v2`, Definition / Theorem 1.1):
each element `x : U` owns a nonempty connected subtree `sub x` of `T`, and each tree edge `e`
carries a hypergraph `edges e` on `U` whose loops are precisely the `{x}` with both ends of `e` in
`sub x`, and whose other hyperedges are pairs `{x, y}` (`x ≠ y`) straddling `e`. -/
structure TreeHypergraphSystem {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (U : Type*) [Fintype U] [DecidableEq U] where
  sub : U → Finset W
  sub_nonempty : ∀ x : U, (sub x).Nonempty
  sub_conn : ∀ x : U, (T.induce (sub x : Set W)).Connected
  edges : Sym2 W → Finset (Finset U)
  edges_valid : ∀ e ∈ T.edgeFinset, ∀ h ∈ edges e,
    (∃ x : U, h = {x} ∧ ∀ w : W, w ∈ e → w ∈ sub x) ∨
    (∃ x y : U, x ≠ y ∧ h = {x, y} ∧
      ∃ t u : W, e = s(t, u) ∧ t ∈ sub x ∧ u ∈ sub y)
  loop_complete : ∀ e ∈ T.edgeFinset, ∀ x : U,
    (∀ w : W, w ∈ e → w ∈ sub x) → ({x} : Finset U) ∈ edges e

/-- Union `𝒜(X) = ⋃_{e ∈ X} A_e` of hyperedges over a subset `X` of edges of `T`. -/
def TreeHypergraphSystem.unionEdges {W U : Type*} [Fintype W] [DecidableEq W]
    [Fintype U] [DecidableEq U] {T : SimpleGraph W} [DecidableRel T.Adj]
    (sys : TreeHypergraphSystem T U) (X : Finset (Sym2 W)) : Finset (Finset U) :=
  X.biUnion sys.edges

/-- A hypergraph `H` on `U` has a matching of size at least `k`. -/
def HasMatchingOfSize {U : Type*} [DecidableEq U] (H : Finset (Finset U)) (k : ℕ) : Prop :=
  ∃ M : Finset (Finset U), M ⊆ H ∧ k ≤ M.card ∧ (M : Set (Finset U)).PairwiseDisjoint id

/-- A `q`-SDR of a tree-structured hypergraph system: a choice of `q(e)` hyperedges from each
`A_e` (`e ∈ E(T)`) such that all chosen hyperedges across all edges are pairwise disjoint. -/
def HasQSDR {W U : Type*} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    {T : SimpleGraph W} [DecidableRel T.Adj]
    (sys : TreeHypergraphSystem T U) (q : Sym2 W → ℕ) : Prop :=
  ∃ M : Sym2 W → Finset (Finset U),
    (∀ e ∈ T.edgeFinset, M e ⊆ sys.edges e ∧ (M e).card = q e) ∧
    (∀ e ∈ T.edgeFinset, (M e : Set (Finset U)).PairwiseDisjoint id) ∧
    (∀ e₁ ∈ T.edgeFinset, ∀ e₂ ∈ T.edgeFinset, e₁ ≠ e₂ →
      ∀ h₁ ∈ M e₁, ∀ h₂ ∈ M e₂, Disjoint h₁ h₂)

/-- **Atomic external citation: Huang (2026), Theorem 1.1 (`arXiv:2608.10193v2`)**:
A tree-structured hypergraph system on a finite tree `T` with multiplicities `q ≥ 1` admits a
`q`-SDR if (and only if) for every edge subset `X ⊆ E(T)`, `⋃_{e ∈ X} A_e` has a matching of size
at least `∑_{e ∈ X} q(e)`. Contains ZERO chordal/toughness/leafage glue. -/
def HuangTheorem1_1 : Prop :=
  ∀ (m k : ℕ) (T : SimpleGraph (Fin m)) [DecidableRel T.Adj],
    T.IsTree →
    ∀ (sys : TreeHypergraphSystem T (Fin k)) (q : Sym2 (Fin m) → ℕ),
      (∀ e ∈ T.edgeFinset, 1 ≤ q e) →
      (∀ X : Finset (Sym2 (Fin m)), X ⊆ T.edgeFinset →
        HasMatchingOfSize (sys.unionEdges X) (∑ e ∈ X, q e)) →
      HasQSDR sys q

/-- Transport `HuangTheorem1_1` to any finite vertex/ground types `W, U`. -/
theorem HuangTheorem1_1.apply {W U : Type*} [Fintype W] [DecidableEq W]
    [Fintype U] [DecidableEq U] {T : SimpleGraph W} [DecidableRel T.Adj]
    (hHuang : HuangTheorem1_1) (hT : T.IsTree)
    (sys : TreeHypergraphSystem T U) (q : Sym2 W → ℕ)
    (hq : ∀ e ∈ T.edgeFinset, 1 ≤ q e)
    (hhall : ∀ X : Finset (Sym2 W), X ⊆ T.edgeFinset →
      HasMatchingOfSize (sys.unionEdges X) (∑ e ∈ X, q e)) :
    HasQSDR sys q := by
  classical
  let eW := Fintype.equivFin W
  let eU := Fintype.equivFin U
  let T' := graphMapEquiv T eW
  have hT' : T'.IsTree := graphMapEquiv_isTree eW hT
  have he_iff : ∀ e : Sym2 (Fin (Fintype.card W)),
      e ∈ T'.edgeFinset ↔ Sym2.map eW.symm e ∈ T.edgeFinset := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      rfl
  let sys' : TreeHypergraphSystem T' (Fin (Fintype.card U)) :=
    { sub := fun x => (sys.sub (eU.symm x)).image eW
      sub_nonempty := fun x => (sys.sub_nonempty (eU.symm x)).image eW
      sub_conn := fun x => by
        have : Nonempty ↑(((sys.sub (eU.symm x)).image eW : Finset (Fin (Fintype.card W))) :
            Set (Fin (Fintype.card W))) := by
          obtain ⟨w, hw⟩ := sys.sub_nonempty (eU.symm x)
          exact ⟨⟨eW w, Finset.mem_coe.mpr (Finset.mem_image_of_mem eW hw)⟩⟩
        refine ⟨fun a b => ?_⟩
        have ha : eW.symm a.1 ∈ sys.sub (eU.symm x) := by
          rcases Finset.mem_image.mp a.2 with ⟨c, hc, heq⟩; rwa [← heq, eW.symm_apply_apply]
        have hb : eW.symm b.1 ∈ sys.sub (eU.symm x) := by
          rcases Finset.mem_image.mp b.2 with ⟨c, hc, heq⟩; rwa [← heq, eW.symm_apply_apply]
        obtain ⟨p⟩ := sys.sub_conn (eU.symm x) ⟨eW.symm a.1, ha⟩ ⟨eW.symm b.1, hb⟩
        let f : (T.induce (sys.sub (eU.symm x) : Set W)) →g
            (T'.induce (((sys.sub (eU.symm x)).image eW : Finset _) : Set _)) :=
          { toFun := fun c => ⟨eW c.1, Finset.mem_image_of_mem eW c.2⟩
            map_rel' := fun {c d} hcd => by
              change T.Adj (eW.symm (eW c.1)) (eW.symm (eW d.1)); simpa using hcd }
        exact ⟨(p.map f).copy (Subtype.ext (eW.apply_symm_apply a.1))
          (Subtype.ext (eW.apply_symm_apply b.1))⟩
      edges := fun e => (sys.edges (Sym2.map eW.symm e)).image (fun h => h.image eU)
      edges_valid := fun e he h hh => by
        rcases Finset.mem_image.mp hh with ⟨h0, hh0, rfl⟩
        rcases sys.edges_valid (Sym2.map eW.symm e) ((he_iff e).mp he) h0 hh0 with
          ⟨x, rfl, hx⟩ | ⟨x, y, hxy, rfl, t, u, htu, ht, hu⟩
        · left
          refine ⟨eU x, by simp, fun w hw => ?_⟩
          have hw' : eW.symm w ∈ Sym2.map eW.symm e := Sym2.mem_map.mpr ⟨w, hw, rfl⟩
          have hmem := Finset.mem_image_of_mem eW (hx (eW.symm w) hw')
          rw [eW.apply_symm_apply] at hmem
          rwa [eU.symm_apply_apply]
        · right
          refine ⟨eU x, eU y, fun h => hxy (eU.injective h), by simp, eW t, eW u, ?_, ?_, ?_⟩
          · have : Sym2.map eW (Sym2.map eW.symm e) = Sym2.map eW s(t, u) := congrArg (Sym2.map eW) htu
            simpa [Sym2.map_map] using this
          · rw [eU.symm_apply_apply]; exact Finset.mem_image_of_mem eW ht
          · rw [eU.symm_apply_apply]; exact Finset.mem_image_of_mem eW hu
      loop_complete := fun e he x hx => by
        refine Finset.mem_image.mpr ⟨{eU.symm x}, ?_, by simp⟩
        refine sys.loop_complete (Sym2.map eW.symm e) ((he_iff e).mp he) (eU.symm x) fun w hw => ?_
        have hw' : eW w ∈ e := by
          rcases Sym2.mem_map.mp hw with ⟨a, ha, rfl⟩
          rwa [eW.apply_symm_apply]
        have hmem := hx (eW w) hw'
        rcases Finset.mem_image.mp hmem with ⟨c, hc, heq⟩
        rwa [← eW.injective heq] }
  let q' : Sym2 (Fin (Fintype.card W)) → ℕ := fun e => q (Sym2.map eW.symm e)
  have hq' : ∀ e ∈ T'.edgeFinset, 1 ≤ q' e := fun e he => hq _ ((he_iff e).mp he)
  have hhall' : ∀ X' : Finset (Sym2 (Fin (Fintype.card W))), X' ⊆ T'.edgeFinset →
      HasMatchingOfSize (sys'.unionEdges X') (∑ e ∈ X', q' e) := by
    intro X' hX'
    let X : Finset (Sym2 W) := X'.image (Sym2.map eW.symm)
    have hXsub : X ⊆ T.edgeFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      exact (he_iff e').mp (hX' he')
    have hinj : Function.Injective (Sym2.map eW.symm) := Sym2.map.injective eW.symm.injective
    have hsum_eq : ∑ e ∈ X, q e = ∑ e' ∈ X', q' e' :=
      Finset.sum_image (fun _ _ _ _ h => hinj h)
    obtain ⟨M, hMsub, hMcard, hMdisj⟩ := hhall X hXsub
    rw [hsum_eq] at hMcard
    let fH : Finset U → Finset (Fin (Fintype.card U)) := fun h => h.image eU
    have hfH_inj : Function.Injective fH := fun h₁ h₂ heq => by
      ext u
      have := Finset.ext_iff.mp heq (eU u)
      simpa [fH, eU.injective.eq_iff] using this
    refine ⟨M.image fH, ?_, ?_, ?_⟩
    · intro h' hh'
      rcases Finset.mem_image.mp hh' with ⟨h, hhM, rfl⟩
      rcases Finset.mem_biUnion.mp (hMsub hhM) with ⟨e, heX, hhe⟩
      rcases Finset.mem_image.mp heX with ⟨e', he'X', rfl⟩
      exact Finset.mem_biUnion.mpr ⟨e', he'X', Finset.mem_image_of_mem fH hhe⟩
    · rwa [Finset.card_image_of_injective _ hfH_inj]
    · intro h₁' hh₁' h₂' hh₂' hne
      rcases Finset.mem_image.mp hh₁' with ⟨h₁, hh₁, rfl⟩
      rcases Finset.mem_image.mp hh₂' with ⟨h₂, hh₂, rfl⟩
      have hne0 : h₁ ≠ h₂ := fun h => hne (congrArg fH h)
      have hd : Disjoint h₁ h₂ := hMdisj hh₁ hh₂ hne0
      change Disjoint (fH h₁) (fH h₂)
      rw [Finset.disjoint_left] at hd ⊢
      intro u hu1 hu2
      rcases Finset.mem_image.mp hu1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨b, hb, hba⟩
      exact hd ha ((eU.injective hba.symm) ▸ hb)
  obtain ⟨M', hM'sub, hM'disj, hM'cross⟩ :=
    hHuang (Fintype.card W) (Fintype.card U) T' hT' sys' q' hq' hhall'
  let gH : Finset (Fin (Fintype.card U)) → Finset U := fun h => h.image eU.symm
  have hgH_inj : Function.Injective gH := fun h₁ h₂ heq => by
    ext u
    have := Finset.ext_iff.mp heq (eU.symm u)
    simpa [gH, eU.symm.injective.eq_iff] using this
  let M : Sym2 W → Finset (Finset U) := fun e => (M' (Sym2.map eW e)).image gH
  refine ⟨M, ?_, ?_, ?_⟩
  · intro e he
    have he' : Sym2.map eW e ∈ T'.edgeFinset := by
      rw [he_iff]; simpa [Sym2.map_map] using he
    obtain ⟨hsub', hcard'⟩ := hM'sub (Sym2.map eW e) he'
    refine ⟨?_, ?_⟩
    · intro h hh
      rcases Finset.mem_image.mp hh with ⟨h', hh', rfl⟩
      rcases Finset.mem_image.mp (hsub' hh') with ⟨h0, hh0, rfl⟩
      have h0eq : gH (h0.image eU) = h0 := by
        ext u; simp [gH, eU.symm_apply_apply]
      rw [h0eq]
      simpa [Sym2.map_map] using hh0
    · rw [Finset.card_image_of_injective _ hgH_inj, hcard']
      dsimp only [q']
      simpa [Sym2.map_map] using rfl
  · intro e he h₁ hh₁ h₂ hh₂ hne
    have he' : Sym2.map eW e ∈ T'.edgeFinset := by
      rw [he_iff]; simpa [Sym2.map_map] using he
    rcases Finset.mem_image.mp hh₁ with ⟨h₁', hh₁', rfl⟩
    rcases Finset.mem_image.mp hh₂ with ⟨h₂', hh₂', rfl⟩
    have hd : Disjoint h₁' h₂' := hM'disj _ he' hh₁' hh₂' (fun h => hne (congrArg gH h))
    change Disjoint (gH h₁') (gH h₂')
    rw [Finset.disjoint_left] at hd ⊢
    intro u hu1 hu2
    rcases Finset.mem_image.mp hu1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hu2 with ⟨b, hb, hba⟩
    exact hd ha ((eU.symm.injective hba.symm) ▸ hb)
  · intro e₁ he₁ e₂ he₂ hne h₁ hh₁ h₂ hh₂
    have he₁' : Sym2.map eW e₁ ∈ T'.edgeFinset := by
      rw [he_iff]; simpa [Sym2.map_map] using he₁
    have he₂' : Sym2.map eW e₂ ∈ T'.edgeFinset := by
      rw [he_iff]; simpa [Sym2.map_map] using he₂
    have hne' : Sym2.map eW e₁ ≠ Sym2.map eW e₂ := fun h => hne (Sym2.map.injective eW.injective h)
    rcases Finset.mem_image.mp hh₁ with ⟨h₁', hh₁', rfl⟩
    rcases Finset.mem_image.mp hh₂ with ⟨h₂', hh₂', rfl⟩
    have hd := hM'cross _ he₁' _ he₂' hne' _ hh₁' _ hh₂'
    rw [Finset.disjoint_left] at hd ⊢
    intro u hu1 hu2
    rcases Finset.mem_image.mp hu1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hu2 with ⟨b, hb, hba⟩
    exact hd ha ((eU.symm.injective hba.symm) ▸ hb)

/-- The hyperedges `A_e` of `BaseTree.hypergraphSystem` at a tree edge `e`: the loops `{x}`
with `e` inside `Q x`, and the pairs `{x, y}` of adjacent vertices straddling `e`. -/
def BaseTree.hyperEdges {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (bt : BaseTree G) (Z : Finset V) (e : Sym2 (Fin bt.n)) :
    Finset (Finset {x : V // x ∈ bt.U \ Z}) :=
  (Finset.univ.filter (fun x : {x : V // x ∈ bt.U \ Z} => ∀ w : Fin bt.n, w ∈ e → w ∈ bt.Q x.1)).image
    (fun x => {x}) ∪
  ((Finset.univ ×ˢ Finset.univ).filter
    (fun p : {x : V // x ∈ bt.U \ Z} × {x : V // x ∈ bt.U \ Z} =>
      p.1 ≠ p.2 ∧ G.Adj p.1.1 p.2.1 ∧
      ∃ t u : Fin bt.n, e = s(t, u) ∧ t ∈ bt.Q p.1.1 ∧ u ∈ bt.Q p.2.1)).image
    (fun p => {p.1, p.2})

/-- Validity of the hyperedges of `BaseTree.hypergraphSystem` (its `edges_valid` field):
each is a loop `{x}` with `e` inside `Q x`, or a pair `{x, y}` straddling `e`. -/
theorem BaseTree.hyperEdges_valid {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (bt : BaseTree G) (Z : Finset V)
    (e : Sym2 (Fin bt.n)) (h : Finset {x : V // x ∈ bt.U \ Z}) (hh : h ∈ bt.hyperEdges Z e) :
    (∃ x : {x : V // x ∈ bt.U \ Z}, h = {x} ∧ ∀ w : Fin bt.n, w ∈ e → w ∈ bt.Q x.1) ∨
    (∃ x y : {x : V // x ∈ bt.U \ Z}, x ≠ y ∧ h = {x, y} ∧
      ∃ t u : Fin bt.n, e = s(t, u) ∧ t ∈ bt.Q x.1 ∧ u ∈ bt.Q y.1) := by
  rcases Finset.mem_union.mp hh with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨x, hx, rfl⟩
    exact Or.inl ⟨x, rfl, (Finset.mem_filter.mp hx).2⟩
  · rcases Finset.mem_image.mp h2 with ⟨p, hp, rfl⟩
    rcases (Finset.mem_filter.mp hp).2 with ⟨hne, _, t, u, htu, ht, hu⟩
    exact Or.inr ⟨p.1, p.2, hne, rfl, t, u, htu, ht, hu⟩

/-- Loop completeness of the hyperedges (the `loop_complete` field). -/
theorem BaseTree.hyperEdges_loop {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (bt : BaseTree G) (Z : Finset V)
    (e : Sym2 (Fin bt.n)) (x : {x : V // x ∈ bt.U \ Z})
    (hx : ∀ w : Fin bt.n, w ∈ e → w ∈ bt.Q x.1) : ({x} : Finset _) ∈ bt.hyperEdges Z e :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)

/-- The canonical chordal tree-structured hypergraph system `(A_e)_{e ∈ E(T)}` on `U \ Z`
built from a `BaseTree G`, deleting any forbidden subset `Z ⊆ U`. -/
def BaseTree.hypergraphSystem {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (bt : BaseTree G) (Z : Finset V) :
    TreeHypergraphSystem bt.T {x : V // x ∈ bt.U \ Z} where
  sub := fun x => bt.Q x.1
  sub_nonempty := fun x => bt.Q_nonempty x.1
  sub_conn := fun x => bt.Q_conn x.1
  edges := bt.hyperEdges Z
  edges_valid := fun e _ h hh => bt.hyperEdges_valid Z e h hh
  loop_complete := fun e _ x hx => bt.hyperEdges_loop Z e x hx

/-- Membership characterization for loops and pairs in `bt.hypergraphSystem Z`. -/
theorem BaseTree.mem_hypergraphSystem_loop {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (bt : BaseTree G) (Z : Finset V)
    (e : Sym2 (Fin bt.n)) (x : {x : V // x ∈ bt.U \ Z})
    (hx : ∀ w : Fin bt.n, w ∈ e → w ∈ bt.Q x.1) :
    ({x} : Finset _) ∈ (bt.hypergraphSystem Z).edges e :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)

theorem BaseTree.mem_hypergraphSystem_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (bt : BaseTree G) (Z : Finset V)
    {t u : Fin bt.n} {x y : {x : V // x ∈ bt.U \ Z}}
    (hxy : G.Adj x.1 y.1) (ht : t ∈ bt.Q x.1) (hu : u ∈ bt.Q y.1) :
    ({x, y} : Finset _) ∈ (bt.hypergraphSystem Z).edges s(t, u) := by
  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩)
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
    fun h => G.ne_of_adj hxy (congrArg Subtype.val h), hxy, t, u, rfl, ht, hu⟩

/-- Every pair edge in `(bt.hypergraphSystem Z).edges e` joins two `G`-adjacent vertices! -/
theorem BaseTree.hypergraphSystem_pair_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (bt : BaseTree G) (Z : Finset V)
    {e : Sym2 (Fin bt.n)} {x y : {x : V // x ∈ bt.U \ Z}} (hne : x ≠ y)
    (hmem : ({x, y} : Finset _) ∈ (bt.hypergraphSystem Z).edges e) :
    G.Adj x.1 y.1 ∧ ∃ t u : Fin bt.n, e = s(t, u) ∧ t ∈ bt.Q x.1 ∧ u ∈ bt.Q y.1 := by
  rcases Finset.mem_union.mp hmem with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨z, _, heq⟩
    have hc := congrArg Finset.card heq
    rw [Finset.card_singleton, Finset.card_pair hne] at hc
    omega
  · rcases Finset.mem_image.mp h2 with ⟨⟨a, b⟩, hp, heq⟩
    rcases (Finset.mem_filter.mp hp).2 with ⟨_, hab, t, u, htu, ht, hu⟩
    have hx_in : x ∈ ({a, b} : Finset _) := by rw [heq]; simp
    have hy_in : y ∈ ({a, b} : Finset _) := by rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in
    rcases hx_in with rfl | rfl <;> rcases hy_in with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨hab, t, u, htu, ht, hu⟩
    · exact ⟨hab.symm, u, t, htu.trans Sym2.eq_swap, hu, ht⟩
    · exact (hne rfl).elim

end HypergraphSystem

/-! ## Section 5: Kőnig's Theorem & Lemma `lem:hall` (i)–(ii) -/

section KonigAndHall

/-- **Kőnig's Theorem** for finite bipartite relations, proved unconditionally from Mathlib's
Hall's Marriage Theorem (`Finset.all_card_le_biUnion_card_iff_existsInjective'`). -/
theorem konig_bipartite_vertex_cover {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (R : α → β → Prop) [DecidableRel R] :
    ∃ (CA : Finset α) (CB : Finset β) (M : Finset (α × β)),
      (∀ a : α, ∀ b : β, R a b → a ∈ CA ∨ b ∈ CB) ∧
      (∀ p ∈ M, R p.1 p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      M.card = CA.card + CB.card := by
  classical
  let IsCover (p : Finset α × Finset β) : Prop := ∀ a : α, ∀ b : β, R a b → a ∈ p.1 ∨ b ∈ p.2
  let covers : Finset (Finset α × Finset β) :=
    ((Finset.univ : Finset α).powerset ×ˢ (Finset.univ : Finset β).powerset).filter IsCover
  have hc_ne : covers.Nonempty :=
    ⟨(Finset.univ, ∅), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Subset.rfl,
        Finset.mem_powerset.mpr (Finset.empty_subset _)⟩,
       fun a _ _ => Or.inl (Finset.mem_univ a)⟩⟩
  obtain ⟨⟨CA, CB⟩, hCmem, hCmin⟩ :=
    covers.exists_min_image (fun p => p.1.card + p.2.card) hc_ne
  have hCov : ∀ a b, R a b → a ∈ CA ∨ b ∈ CB := (Finset.mem_filter.mp hCmem).2
  -- Hall's condition from `CA` into `CBᶜ`.
  let tA : {a : α // a ∈ CA} → Finset β := fun a => Finset.univ.filter (fun b => b ∉ CB ∧ R a.1 b)
  have hHallA : ∀ S : Finset {a : α // a ∈ CA}, S.card ≤ (S.biUnion tA).card := by
    intro S
    let SA : Finset α := S.image Subtype.val
    let NB : Finset β := S.biUnion tA
    have hSA_sub : SA ⊆ CA := fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩; exact x.2
    have hNB_disj : Disjoint CB NB := by
      rw [Finset.disjoint_left]
      intro b hbCB hbNB
      rcases Finset.mem_biUnion.mp hbNB with ⟨x, _, hbx⟩
      exact (Finset.mem_filter.mp hbx).2.1 hbCB
    have hnew_cov : IsCover (CA \ SA, CB ∪ NB) := by
      intro a b hab
      by_cases hbCB : b ∈ CB
      · exact Or.inr (Finset.mem_union_left _ hbCB)
      · have haCA : a ∈ CA := (hCov a b hab).resolve_right hbCB
        by_cases haSA : a ∈ SA
        · rcases Finset.mem_image.mp haSA with ⟨x, hxS, rfl⟩
          exact Or.inr (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨x, hxS,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbCB, hab⟩⟩))
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨haCA, haSA⟩)
    have hnew_mem : (CA \ SA, CB ∪ NB) ∈ covers :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
         Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, hnew_cov⟩
    have hle := hCmin (CA \ SA, CB ∪ NB) hnew_mem
    have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hSA_sub
    have hcard_un := Finset.card_union_of_disjoint hNB_disj
    have hcard_SA : SA.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
    dsimp only [NB] at hcard_un hle
    omega
  obtain ⟨fA, hfA_inj, hfA_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' tA).mp hHallA
  -- Symmetric Hall's condition from `CB` into `CAᶜ`.
  let tB : {b : β // b ∈ CB} → Finset α := fun b => Finset.univ.filter (fun a => a ∉ CA ∧ R a b.1)
  have hHallB : ∀ S : Finset {b : β // b ∈ CB}, S.card ≤ (S.biUnion tB).card := by
    intro S
    let SB : Finset β := S.image Subtype.val
    let NA : Finset α := S.biUnion tB
    have hSB_sub : SB ⊆ CB := fun b hb => by
      rcases Finset.mem_image.mp hb with ⟨x, _, rfl⟩; exact x.2
    have hNA_disj : Disjoint CA NA := by
      rw [Finset.disjoint_left]
      intro a haCA haNA
      rcases Finset.mem_biUnion.mp haNA with ⟨x, _, hax⟩
      exact (Finset.mem_filter.mp hax).2.1 haCA
    have hnew_cov : IsCover (CA ∪ NA, CB \ SB) := by
      intro a b hab
      by_cases haCA : a ∈ CA
      · exact Or.inl (Finset.mem_union_left _ haCA)
      · have hbCB : b ∈ CB := (hCov a b hab).resolve_left haCA
        by_cases hbSB : b ∈ SB
        · rcases Finset.mem_image.mp hbSB with ⟨x, hxS, rfl⟩
          exact Or.inl (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨x, hxS,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, haCA, hab⟩⟩))
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hbCB, hbSB⟩)
    have hnew_mem : (CA ∪ NA, CB \ SB) ∈ covers :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
         Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, hnew_cov⟩
    have hle := hCmin (CA ∪ NA, CB \ SB) hnew_mem
    have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hSB_sub
    have hcard_un := Finset.card_union_of_disjoint hNA_disj
    have hcard_SB : SB.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
    dsimp only [NA] at hcard_un hle
    omega
  obtain ⟨fB, hfB_inj, hfB_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' tB).mp hHallB
  let MA : Finset (α × β) := Finset.univ.image (fun a : {a : α // a ∈ CA} => (a.1, fA a))
  let MB : Finset (α × β) := Finset.univ.image (fun b : {b : β // b ∈ CB} => (fB b, b.1))
  have hMA_disj_MB : Disjoint MA MB := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨b, _, hba⟩
    have h1 : fB b = a.1 := congrArg Prod.fst hba
    exact (Finset.mem_filter.mp (hfB_mem b)).2.1 (h1 ▸ a.2)
  refine ⟨CA, CB, MA ∪ MB, hCov, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
      exact (Finset.mem_filter.mp (hfA_mem a)).2.2
    · rcases Finset.mem_image.mp h2 with ⟨b, _, rfl⟩
      exact (Finset.mem_filter.mp (hfB_mem b)).2.2
  · intro p hp q hq hpq
    rcases Finset.mem_union.mp hp with hp1 | hp2 <;> rcases Finset.mem_union.mp hq with hq1 | hq2
    · rcases Finset.mem_image.mp hp1 with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp hq1 with ⟨a₂, _, rfl⟩
      have hne : a₁ ≠ a₂ := fun h => hpq (by rw [h])
      exact ⟨fun h => hne (Subtype.ext h), fun h => hne (hfA_inj h)⟩
    · rcases Finset.mem_image.mp hp1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hq2 with ⟨b, _, rfl⟩
      exact ⟨fun h => (Finset.mem_filter.mp (hfB_mem b)).2.1 (by dsimp only at h; exact h ▸ a.2),
             fun h => (Finset.mem_filter.mp (hfA_mem a)).2.1 (by dsimp only at h; exact h ▸ b.2)⟩
    · rcases Finset.mem_image.mp hp2 with ⟨b, _, rfl⟩
      rcases Finset.mem_image.mp hq1 with ⟨a, _, rfl⟩
      exact ⟨fun h => (Finset.mem_filter.mp (hfB_mem b)).2.1 (by dsimp only at h; exact h ▸ a.2),
             fun h => (Finset.mem_filter.mp (hfA_mem a)).2.1 (by dsimp only at h; exact h ▸ b.2)⟩
    · rcases Finset.mem_image.mp hp2 with ⟨b₁, _, rfl⟩
      rcases Finset.mem_image.mp hq2 with ⟨b₂, _, rfl⟩
      have hne : b₁ ≠ b₂ := fun h => hpq (by rw [h])
      exact ⟨fun h => hne (hfB_inj h), fun h => hne (Subtype.ext h)⟩
  · rw [Finset.card_union_of_disjoint hMA_disj_MB,
      Finset.card_image_of_injective _ (fun a₁ a₂ h => Subtype.ext (congrArg Prod.fst h)),
      Finset.card_image_of_injective _ (fun b₁ b₂ h => Subtype.ext (congrArg Prod.snd h)),
      Finset.card_univ, Finset.card_univ, Fintype.card_coe, Fintype.card_coe]

/-- Tree-cut 2-coloring: for any tree `T` and any edge subset `F₀ ⊆ E(T)`, there exists a
coloring `col : W → Bool` that is constant on every edge outside `F₀` and flips across every
edge in `F₀`. -/
theorem tree_edgeCut_two_coloring {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (F₀ : Finset (Sym2 W)) :
    ∃ col : W → Bool,
      ∀ u v : W, T.Adj u v → (col u ≠ col v ↔ s(u, v) ∈ F₀) := by
  classical
  let r₀ : W := hT.connected.nonempty.some
  let pathTo (w : W) : T.Walk r₀ w := (hT.existsUnique_path r₀ w).exists.choose
  have hpath_isPath : ∀ w : W, (pathTo w).IsPath := fun w =>
    (hT.existsUnique_path r₀ w).exists.choose_spec
  let col : W → Bool := fun w => decide (((pathTo w).edges.countP (fun e => decide (e ∈ F₀))) % 2 = 1)
  refine ⟨col, fun u v huv => ?_⟩
  -- Either `v ∈ (pathTo u).support` (then `pathTo u = (pathTo v).concat huv.symm`) or
  -- `v ∉ (pathTo u).support` (then `pathTo v = (pathTo u).concat huv`).
  have hstep : pathTo v = (pathTo u).concat huv ∨ pathTo u = (pathTo v).concat huv.symm := by
    by_cases hv : v ∈ (pathTo u).support
    · right
      exact hT.isAcyclic.path_concat (hpath_isPath v) (hpath_isPath u) huv.symm hv
    · left
      have hconcat_path : ((pathTo u).concat huv).IsPath := (hpath_isPath u).concat hv huv
      exact (hT.existsUnique_path r₀ v).unique (hpath_isPath v) hconcat_path
  have hcount_concat : ∀ {a b : W} (p : T.Walk r₀ a) (hab : T.Adj a b),
      (p.concat hab).edges.countP (fun e => decide (e ∈ F₀)) =
      p.edges.countP (fun e => decide (e ∈ F₀)) + if s(a, b) ∈ F₀ then 1 else 0 := by
    intro a b p hab
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.countP_append,
      List.countP_singleton]
    by_cases hm : s(a, b) ∈ F₀ <;> simp [hm]
  rcases hstep with h1 | h2
  · dsimp only [col]
    rw [h1, hcount_concat]
    by_cases hm : s(u, v) ∈ F₀
    · simp only [hm, ↓reduceIte, iff_true]
      set n := (pathTo u).edges.countP (fun e => decide (e ∈ F₀))
      by_cases hpar : n % 2 = 1
      · have h2 : (n + 1) % 2 = 0 := by omega
        simp [hpar, h2]
      · have h2 : (n + 1) % 2 = 1 := by omega
        simp [hpar, h2]
    · simp [hm]
  · dsimp only [col]
    rw [h2, hcount_concat]
    have hsw : s(v, u) = s(u, v) := Sym2.eq_swap
    rw [hsw]
    by_cases hm : s(u, v) ∈ F₀
    · simp only [hm, ↓reduceIte, iff_true]
      set n := (pathTo v).edges.countP (fun e => decide (e ∈ F₀))
      by_cases hpar : n % 2 = 1
      · have h2 : (n + 1) % 2 = 0 := by omega
        simp [hpar, h2]
      · have h2 : (n + 1) % 2 = 1 := by omega
        simp [hpar, h2]
    · simp [hm]

/-- **Lemma `lem:hall`(i)** (Huang `arXiv:2608.10193v2`, §3.4):
On ANY tree-structured hypergraph system `sys` on a tree `T`, if `𝒜(F₀)` has no matching of
size `k ≥ 1` (`F₀ ⊆ E(T)`), then there exists a vertex cover `C ⊆ U` of `𝒜(F₀)` with
`C.card ≤ k - 1` (equivalently `C.card < k`). -/
theorem hall_failure_vertex_cover {W U : Type*} [Fintype W] [DecidableEq W]
    [Fintype U] [DecidableEq U] {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (sys : TreeHypergraphSystem T U)
    {F₀ : Finset (Sym2 W)} (hF₀ : F₀ ⊆ T.edgeFinset) {k : ℕ}
    (hno : ¬HasMatchingOfSize (sys.unionEdges F₀) k) :
    ∃ C : Finset U, C.card < k ∧ ∀ h ∈ sys.unionEdges F₀, ¬Disjoint C h := by
  classical
  -- Step 1: Extract the set `Λ` of all loops in `𝒜(F₀)`.
  let Λ : Finset U := Finset.univ.filter (fun x : U => ({x} : Finset U) ∈ sys.unionEdges F₀)
  -- Step 2: 2-color `T` flipping across `F₀`.
  obtain ⟨col, hcol⟩ := tree_edgeCut_two_coloring hT F₀
  -- Every `x ∉ Λ` has `sub x` monochromatic under `col`!
  have hmono : ∀ x : U, x ∉ Λ → ∀ a ∈ sys.sub x, ∀ b ∈ sys.sub x, col a = col b := by
    intro x hxΛ a ha b hb
    obtain ⟨p⟩ := sys.sub_conn x ⟨a, ha⟩ ⟨b, hb⟩
    have hstep : ∀ {u₀ v₀ : ↑(sys.sub x : Set W)},
        (T.induce (sys.sub x : Set W)).Walk u₀ v₀ → col u₀.1 = col v₀.1 := by
      intro u₀ v₀ q
      induction q with
      | nil => rfl
      | @cons u v _ huv _ ih =>
        have he_not : s(u.1, v.1) ∉ F₀ := by
          intro heF
          have hloop : ({x} : Finset U) ∈ sys.edges s(u.1, v.1) := by
            refine sys.loop_complete s(u.1, v.1) (SimpleGraph.mem_edgeFinset.mpr huv) x fun w hw => ?_
            simp only [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · exact u.2
            · exact v.2
          exact hxΛ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨s(u.1, v.1), heF, hloop⟩⟩)
        have hce : col u.1 = col v.1 := by
          by_contra hne
          exact he_not ((hcol u.1 v.1 huv).mp hne)
        exact hce.trans ih
    exact hstep p
  -- Define `vcol x` for `x ∉ Λ` as the unique color of `sys.sub x`.
  let vcol : {x : U // x ∉ Λ} → Bool := fun x => col (sys.sub_nonempty x.1).choose
  have hvcol_eq : ∀ (x : {x : U // x ∉ Λ}) (w : W), w ∈ sys.sub x.1 → vcol x = col w := fun x w hw =>
    hmono x.1 x.2 _ (sys.sub_nonempty x.1).choose_spec w hw
  -- Step 3: Bipartite relation `R` between `A = {x ∉ Λ | vcol x = false}` and `B = {x ∉ Λ | vcol x = true}`.
  let A := {x : {x : U // x ∉ Λ} // vcol x = false}
  let B := {x : {x : U // x ∉ Λ} // vcol x = true}
  let R : A → B → Prop := fun a b => ({a.1.1, b.1.1} : Finset U) ∈ sys.unionEdges F₀
  obtain ⟨CA, CB, M, hCov, hMR, hMdisj, hMcard⟩ := konig_bipartite_vertex_cover R
  -- Step 4: Combine `Λ` with `M` to get a matching of `𝒜(F₀)` of size `|Λ| + |CA| + |CB|`.
  let M_loops : Finset (Finset U) := Λ.image (fun x => ({x} : Finset U))
  let M_pairs : Finset (Finset U) := M.image (fun p => ({p.1.1.1, p.2.1.1} : Finset U))
  have hM_pairs_card : M_pairs.card = M.card := by
    refine Finset.card_image_of_injOn fun p hp q hq heq => ?_
    have hp_ne : p.1.1.1 ≠ p.2.1.1 := by
      intro h
      have h1 : vcol p.1.1 = false := p.1.2
      have h2 : vcol p.2.1 = true := p.2.2
      have : p.1.1 = p.2.1 := Subtype.ext h
      rw [this] at h1; rw [h1] at h2; cases h2
    have hq1_in : q.1.1.1 ∈ ({p.1.1.1, p.2.1.1} : Finset U) := by rw [heq]; simp
    have hq2_in : q.2.1.1 ∈ ({p.1.1.1, p.2.1.1} : Finset U) := by rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq1_in hq2_in
    have h1eq : q.1 = p.1 := by
      rcases hq1_in with h | h
      · exact Subtype.ext (Subtype.ext h)
      · have h1 : vcol q.1.1 = false := q.1.2
        have h2 : vcol p.2.1 = true := p.2.2
        have : q.1.1 = p.2.1 := Subtype.ext h
        rw [this] at h1; rw [h1] at h2; cases h2
    have h2eq : q.2 = p.2 := by
      rcases hq2_in with h | h
      · have h1 : vcol q.2.1 = true := q.2.2
        have h2 : vcol p.1.1 = false := p.1.2
        have : q.2.1 = p.1.1 := Subtype.ext h
        rw [this] at h1; rw [h1] at h2; cases h2
      · exact Subtype.ext (Subtype.ext h)
    exact Prod.ext h1eq.symm h2eq.symm
  have hM_disj_lp : Disjoint M_loops M_pairs := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    rcases Finset.mem_image.mp h1 with ⟨x, hxΛ, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨p, _, heq⟩
    have : p.1.1.1 ∈ ({x} : Finset U) := by rw [← heq]; simp
    rw [Finset.mem_singleton] at this
    exact p.1.1.2 (this ▸ hxΛ)
  have hmatch : HasMatchingOfSize (sys.unionEdges F₀) (Λ.card + CA.card + CB.card) := by
    refine ⟨M_loops ∪ M_pairs, ?_, ?_, ?_⟩
    · intro h hh
      rcases Finset.mem_union.mp hh with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨x, hxΛ, rfl⟩
        exact (Finset.mem_filter.mp hxΛ).2
      · rcases Finset.mem_image.mp h2 with ⟨p, hpM, rfl⟩
        exact hMR p hpM
    · rw [Finset.card_union_of_disjoint hM_disj_lp,
        Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
        hM_pairs_card, hMcard]
      omega
    · intro h₁ hh₁ h₂ hh₂ hne
      rcases Finset.mem_union.mp hh₁ with h1 | h1 <;> rcases Finset.mem_union.mp hh₂ with h2 | h2
      · rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨y, _, rfl⟩
        exact Finset.disjoint_singleton.mpr (fun h => hne (by rw [h]))
      · rcases Finset.mem_image.mp h1 with ⟨x, hxΛ, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨p, _, rfl⟩
        change Disjoint ({x} : Finset U) {p.1.1.1, p.2.1.1}
        rw [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => p.1.1.2 (h ▸ hxΛ), fun h => p.2.1.2 (h ▸ hxΛ)⟩
      · rcases Finset.mem_image.mp h1 with ⟨p, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨x, hxΛ, rfl⟩
        change Disjoint ({p.1.1.1, p.2.1.1} : Finset U) {x}
        rw [Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => p.1.1.2 (h ▸ hxΛ), fun h => p.2.1.2 (h ▸ hxΛ)⟩
      · rcases Finset.mem_image.mp h1 with ⟨p, hpM, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨q, hqM, rfl⟩
        have hpq : p ≠ q := fun h => hne (by rw [h])
        obtain ⟨h1ne, h2ne⟩ := hMdisj p hpM q hqM hpq
        change Disjoint ({p.1.1.1, p.2.1.1} : Finset U) {q.1.1.1, q.2.1.1}
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
        rcases hu1 with rfl | rfl <;> rcases hu2 with h | h
        · exact h1ne (Subtype.ext (Subtype.ext h))
        · have h1 : vcol p.1.1 = false := p.1.2
          have h2 : vcol q.2.1 = true := q.2.2
          have : p.1.1 = q.2.1 := Subtype.ext h
          rw [this] at h1; rw [h1] at h2; cases h2
        · have h1 : vcol p.2.1 = true := p.2.2
          have h2 : vcol q.1.1 = false := q.1.2
          have : p.2.1 = q.1.1 := Subtype.ext h
          rw [this] at h1; rw [h1] at h2; cases h2
        · exact h2ne (Subtype.ext (Subtype.ext h))
  -- Since `𝒜(F₀)` has no matching of size `k`, `|Λ| + |CA| + |CB| < k`.
  have hlt_k : Λ.card + CA.card + CB.card < k := by
    by_contra hge
    push Not at hge
    obtain ⟨M', hM'sub, hM'card, hM'disj⟩ := hmatch
    exact hno ⟨M', hM'sub, by omega, hM'disj⟩
  -- Step 5: `C = Λ ∪ CA ∪ CB` covers every hyperedge of `𝒜(F₀)`.
  let C : Finset U := Λ ∪ CA.image (fun a => a.1.1) ∪ CB.image (fun b => b.1.1)
  have hC_card : C.card ≤ Λ.card + CA.card + CB.card := by
    calc C.card
        ≤ (Λ ∪ CA.image (fun a => a.1.1)).card + (CB.image (fun b => b.1.1)).card :=
          Finset.card_union_le _ _
      _ ≤ Λ.card + (CA.image (fun a => a.1.1)).card + (CB.image (fun b => b.1.1)).card := by
          have := Finset.card_union_le Λ (CA.image (fun a => a.1.1)); omega
      _ ≤ Λ.card + CA.card + CB.card := by
          have h1 : (CA.image (fun a => a.1.1)).card ≤ CA.card := Finset.card_image_le
          have h2 : (CB.image (fun b => b.1.1)).card ≤ CB.card := Finset.card_image_le
          omega
  refine ⟨C, by omega, fun h hh => ?_⟩
  rcases Finset.mem_biUnion.mp hh with ⟨e, heF₀, hhe⟩
  rcases sys.edges_valid e (hF₀ heF₀) h hhe with
    ⟨x, rfl, _⟩ | ⟨x, y, _, rfl, t, u, htu, ht, hu⟩
  · have hxΛ : x ∈ Λ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
    exact Finset.not_disjoint_iff.mpr ⟨x, Finset.mem_union_left _ (Finset.mem_union_left _ hxΛ),
      Finset.mem_singleton_self x⟩
  · by_cases hxΛ : x ∈ Λ
    · exact Finset.not_disjoint_iff.mpr ⟨x, Finset.mem_union_left _ (Finset.mem_union_left _ hxΛ),
        by simp⟩
    · by_cases hyΛ : y ∈ Λ
      · exact Finset.not_disjoint_iff.mpr ⟨y, Finset.mem_union_left _ (Finset.mem_union_left _ hyΛ),
          by simp⟩
      · have htu_adj : T.Adj t u := by
          have : s(t, u) ∈ T.edgeSet := htu ▸ SimpleGraph.mem_edgeFinset.mp (hF₀ heF₀)
          exact this
        have hcol_ne : col t ≠ col u := (hcol t u htu_adj).mpr (htu ▸ heF₀)
        have hcx : vcol ⟨x, hxΛ⟩ = col t := hvcol_eq ⟨x, hxΛ⟩ t ht
        have hcy : vcol ⟨y, hyΛ⟩ = col u := hvcol_eq ⟨y, hyΛ⟩ u hu
        cases hct : col t <;> cases hcu : col u
        · exact (hcol_ne (hct.trans hcu.symm)).elim
        · have ha : vcol ⟨x, hxΛ⟩ = false := hcx.trans hct
          have hb : vcol ⟨y, hyΛ⟩ = true := hcy.trans hcu
          have hR : R ⟨⟨x, hxΛ⟩, ha⟩ ⟨⟨y, hyΛ⟩, hb⟩ := hh
          rcases hCov _ _ hR with h1 | h2
          · exact Finset.not_disjoint_iff.mpr ⟨x,
              Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨⟨⟨x, hxΛ⟩, ha⟩, h1, rfl⟩)), by simp⟩
          · exact Finset.not_disjoint_iff.mpr ⟨y,
              Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨⟨⟨y, hyΛ⟩, hb⟩, h2, rfl⟩), by simp⟩
        · have hb : vcol ⟨x, hxΛ⟩ = true := hcx.trans hct
          have ha : vcol ⟨y, hyΛ⟩ = false := hcy.trans hcu
          have hR : R ⟨⟨y, hyΛ⟩, ha⟩ ⟨⟨x, hxΛ⟩, hb⟩ := by
            dsimp only [R]; rw [Finset.pair_comm]; exact hh
          rcases hCov _ _ hR with h1 | h2
          · exact Finset.not_disjoint_iff.mpr ⟨y,
              Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨⟨⟨y, hyΛ⟩, ha⟩, h1, rfl⟩)), by simp⟩
          · exact Finset.not_disjoint_iff.mpr ⟨x,
              Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨⟨⟨x, hxΛ⟩, hb⟩, h2, rfl⟩), by simp⟩
        · exact (hcol_ne (hct.trans hcu.symm)).elim

/-- **Lemma `lem:hall`(ii)** (Separating cut component lower bound):
Given `C ⊆ bt.U`, `B` = the black edges whose `A_e` is hit by `C`, and `D` = a set of gray edges
whose `A_e` is hit by `C` that share no vertex with `B`, letting `S = C ∪ {i_e : e ∈ D}`:
- `S.card = C.card + D.card`, and
- `activeCompCount bt.T B + D.card ≤ compAfterDelete G S`
  (and note when `B = ∅`, `activeCompCount bt.T ∅ = 1`). -/
theorem hall_separating_set_components {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (bt : BaseTree G)
    {C : Finset V} (hCU : C ⊆ bt.U)
    {B D : Finset (Sym2 (Fin bt.n))}
    (hB_sub : B ⊆ bt.E_black)
    (hB_def : ∀ e ∈ bt.E_black, e ∈ B ↔
      ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C)
    (hD_sub : D ⊆ bt.E_gray)
    (hD_hit : ∀ e ∈ D, ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C)
    (hD_disj_B : ∀ d ∈ D, ∀ b ∈ B, ∀ w : Fin bt.n, w ∈ d → w ∉ b) :
    let D_owners : Finset V := (D.attach).image (fun d => bt.grayOwner ⟨d.1, hD_sub d.2⟩)
    let S : Finset V := C ∪ D_owners
    S.card = C.card + D.card ∧
    activeCompCount bt.T B + D.card ≤ compAfterDelete G S := by
  classical
  let D_owners : Finset V := (D.attach).image (fun d => bt.grayOwner ⟨d.1, hD_sub d.2⟩)
  let S : Finset V := C ∪ D_owners
  -- Part 1: `S.card = C.card + D.card`.
  have hDisj_CD : Disjoint C D_owners := by
    rw [Finset.disjoint_left]
    intro x hxC hxD
    rcases Finset.mem_image.mp hxD with ⟨d, _, rfl⟩
    have hxU := hCU hxC
    have hxI := bt.grayOwner_mem_I ⟨d.1, hD_sub d.2⟩
    exact (Finset.mem_sdiff.mp hxU).2 hxI
  have hDown_card : D_owners.card = D.card := by
    dsimp only [D_owners]
    have hinj : Function.Injective (fun d : {d // d ∈ D} => bt.grayOwner ⟨d.1, hD_sub d.2⟩) :=
      fun d₁ d₂ h => Subtype.ext (congrArg (Subtype.val : {e // e ∈ bt.E_gray} → _) (bt.grayOwner_injective h))
    rw [Finset.card_image_of_injective D.attach hinj, Finset.card_attach]
  have hScard : S.card = C.card + D.card := by
    rw [Finset.card_union_of_disjoint hDisj_CD, hDown_card]
  -- Part 2: `activeCompCount bt.T B + D.card ≤ compAfterDelete G S`.
  let F_B := bt.T.deleteEdges (B : Set (Sym2 (Fin bt.n)))
  let F_BD := bt.T.deleteEdges ((B ∪ D : Finset (Sym2 (Fin bt.n))) : Set (Sym2 (Fin bt.n)))
  have hB_edges : B ⊆ bt.T.edgeFinset := hB_sub.trans Finset.sdiff_subset
  have hD_edges : D ⊆ bt.T.edgeFinset := hD_sub.trans (Finset.filter_subset _ _)
  have hBD_disj : Disjoint B D := by
    rw [Finset.disjoint_left]
    intro e heB heD
    exact (Finset.mem_sdiff.mp (hB_sub heB)).2 (hD_sub heD)
  -- Active components of `T - B` and inactive components of `T - B`.
  let actB := Finset.univ.filter (fun c : F_B.ConnectedComponent =>
    ∃ w : Fin bt.n, w ∈ c ∧ bt.T.degree w ≤ 2)
  let inactB := Finset.univ.filter (fun c : F_B.ConnectedComponent =>
    ∀ w : Fin bt.n, w ∈ c → 3 ≤ bt.T.degree w)
  have hact_eq : activeCompCount bt.T B = actB.card := by
    unfold activeCompCount
    rw [Nat.card_eq_fintype_card]
    convert Fintype.card_ofFinset (p := {c : F_B.ConnectedComponent | ∃ w, w ∈ c ∧ bt.T.degree w ≤ 2})
      actB (by intro c; simp [actB])
  -- Regions = components of `T - (B ∪ D)` whose vertices lie in an active component of `T - B`.
  have hFBD_le_FB : F_BD ≤ F_B := by
    intro a b hab
    rw [SimpleGraph.deleteEdges_adj] at hab ⊢
    exact ⟨hab.1, fun hb => hab.2 (Finset.mem_union_left _ hb)⟩
  let regions : Finset F_BD.ConnectedComponent :=
    Finset.univ.filter (fun R : F_BD.ConnectedComponent =>
      ∃ w : Fin bt.n, w ∈ R ∧ F_B.connectedComponentMk w ∈ actB)
  -- Step 2a: `regions.card = activeCompCount bt.T B + D.card`!
  -- Every component of `F_BD` not in `regions` is an inactive component of `F_B` (untouched by `D`,
  -- since endpoints of `D` have `T`-degree 2!).
  have hregions_card : regions.card = actB.card + D.card := by
    -- Total components of `F_BD` is `(B ∪ D).card + 1 = B.card + D.card + 1`.
    have htot_BD : Fintype.card F_BD.ConnectedComponent = B.card + D.card + 1 := by
      rw [← numComponents_eq_fintype_card,
        tree_deleteEdges_numComponents bt.isTree (Finset.union_subset hB_edges hD_edges),
        Finset.card_union_of_disjoint hBD_disj]
    have htot_B : Fintype.card F_B.ConnectedComponent = B.card + 1 := by
      rw [← numComponents_eq_fintype_card, tree_deleteEdges_numComponents bt.isTree hB_edges]
    -- Count inactive components of `F_B` = non-region components of `F_BD`!
    have hdisj_ai : Disjoint actB inactB := by
      rw [Finset.disjoint_left]; intro c h1 h2
      simp only [actB, inactB, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨w, hw, hle⟩; have := h2 w hw; omega
    have hunion_ai : actB ∪ inactB = Finset.univ := by
      ext c; simp only [actB, inactB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      by_cases h : ∃ w, w ∈ c ∧ bt.T.degree w ≤ 2
      · exact Or.inl h
      · right; push Not at h; intro w hw; have := h w hw; omega
    have hai_sum : actB.card + inactB.card = B.card + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj_ai, hunion_ai, Finset.card_univ, htot_B]
    -- Bijection between `regionsᶜ` and `inactB`:
    have hnonreg_eq : (regionsᶜ).card = inactB.card := by
      -- Map `R ∉ regions` to the `F_B`-component of any representative `w ∈ R`.
      let proj : F_BD.ConnectedComponent → F_B.ConnectedComponent :=
        SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hFBD_le_FB)
      have hproj_mk : ∀ w : Fin bt.n, proj (F_BD.connectedComponentMk w) =
          F_B.connectedComponentMk w := fun _ => rfl
      refine Finset.card_bij (fun R _ => proj R) (fun R hR => ?_)
        (fun R₁ hR₁ R₂ hR₂ heq => ?_) (fun K hK => ?_)
      · rw [Finset.mem_compl] at hR
        obtain ⟨w, hw⟩ := R.nonempty_supp
        have hnotact : F_B.connectedComponentMk w ∉ actB := fun hact =>
          hR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, hact⟩)
        have : proj R = F_B.connectedComponentMk w := by
          have : R = F_BD.connectedComponentMk w := hw.symm
          rw [this, hproj_mk]
        rw [this]
        have hmem : F_B.connectedComponentMk w ∈ actB ∪ inactB := by
          rw [hunion_ai]; exact Finset.mem_univ _
        exact (Finset.mem_union.mp hmem).resolve_left hnotact
      · -- Injectivity: if `proj R₁ = proj R₂ ∈ inactB`, any `F_B`-walk stays inside `inactB`
        -- (all vertices have degree `≥ 3`, hence avoids `D` whose endpoints have degree `2`!).
        rw [Finset.mem_compl] at hR₁
        obtain ⟨w₁, hw₁⟩ := R₁.nonempty_supp
        obtain ⟨w₂, hw₂⟩ := R₂.nonempty_supp
        have hK_inact : F_B.connectedComponentMk w₁ ∈ inactB := by
          have hnotact : F_B.connectedComponentMk w₁ ∉ actB := fun hact =>
            hR₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₁, hw₁, hact⟩)
          have hmem : F_B.connectedComponentMk w₁ ∈ actB ∪ inactB := by
            rw [hunion_ai]; exact Finset.mem_univ _
          exact (Finset.mem_union.mp hmem).resolve_left hnotact
        have heqB : F_B.connectedComponentMk w₁ = F_B.connectedComponentMk w₂ := by
          have h1 : R₁ = F_BD.connectedComponentMk w₁ := hw₁.symm
          have h2 : R₂ = F_BD.connectedComponentMk w₂ := hw₂.symm
          rw [h1, h2, hproj_mk, hproj_mk] at heq; exact heq
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact heqB
        have hreach_BD : F_BD.Reachable w₁ w₂ := by
          have hstep : ∀ {a b : Fin bt.n}, F_B.Walk a b →
              F_B.connectedComponentMk a ∈ inactB → F_BD.Reachable a b := by
            intro a b q
            induction q with
            | nil => intro _; exact SimpleGraph.Reachable.refl _
            | @cons a b _ hab _ ih =>
              intro ha_inact
              have hab_notD : s(a, b) ∉ D := by
                intro hD
                have hdeg2 := bt.validGrayMatching.endpoints_deg_two _ (hD_sub hD) a
                  (Sym2.mem_mk_left a b)
                have ha_in : a ∈ F_B.connectedComponentMk a := rfl
                have hge3 := (Finset.mem_filter.mp ha_inact).2 a ha_in
                omega
              have hab_T : bt.T.Adj a b := (SimpleGraph.deleteEdges_adj ..).mp hab |>.1
              have hab_notB : s(a, b) ∉ B := (SimpleGraph.deleteEdges_adj ..).mp hab |>.2
              have hab_BD : F_BD.Adj a b := (SimpleGraph.deleteEdges_adj ..).mpr
                ⟨hab_T, fun h => by
                  rcases Finset.mem_union.mp h with hb | hd
                  · exact hab_notB hb
                  · exact hab_notD hd⟩
              have hnext : F_B.connectedComponentMk b ∈ inactB := by
                rwa [← SimpleGraph.ConnectedComponent.sound hab.reachable]
              exact hab_BD.reachable.trans (ih hnext)
          exact hstep p hK_inact
        have h1 : R₁ = F_BD.connectedComponentMk w₁ := hw₁.symm
        have h2 : R₂ = F_BD.connectedComponentMk w₂ := hw₂.symm
        rw [h1, h2]
        exact SimpleGraph.ConnectedComponent.sound hreach_BD
      · -- Surjectivity onto `inactB`.
        obtain ⟨w, hw⟩ := K.nonempty_supp
        refine ⟨F_BD.connectedComponentMk w, ?_, ?_⟩
        · rw [Finset.mem_compl]
          intro hreg
          rcases (Finset.mem_filter.mp hreg).2 with ⟨w', hw', hact'⟩
          have heqK : F_B.connectedComponentMk w' = K := by
            have hr : F_BD.Reachable w' w := SimpleGraph.ConnectedComponent.exact hw'
            have hrB : F_B.Reachable w' w := hr.mono hFBD_le_FB
            exact (SimpleGraph.ConnectedComponent.sound hrB).trans hw
          rw [heqK] at hact'
          exact Finset.disjoint_left.mp hdisj_ai hact' hK
        · rw [hproj_mk]; exact hw
    have hcomp_sum : regions.card + (regionsᶜ).card = Fintype.card F_BD.ConnectedComponent :=
      Finset.card_add_card_compl regions
    omega
  -- Step 2b: Every `x ∉ S` has `Q x` contained in a single component of `F_BD`.
  have hQx_in_comp : ∀ x : V, x ∉ S → ∀ a ∈ bt.Q x, ∀ b ∈ bt.Q x,
      F_BD.connectedComponentMk a = F_BD.connectedComponentMk b := by
    intro x hxS a ha b hb
    obtain ⟨p⟩ := bt.Q_conn x ⟨a, ha⟩ ⟨b, hb⟩
    have hreach : ∀ {u₀ v₀ : ↑(bt.Q x : Set (Fin bt.n))},
        (bt.T.induce (bt.Q x : Set (Fin bt.n))).Walk u₀ v₀ → F_BD.Reachable u₀.1 v₀.1 := by
      intro u₀ v₀ q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v _ huv _ ih =>
        have hnotBD : s(u.1, v.1) ∉ B ∪ D := by
          intro hmem
          by_cases hxI : x ∈ bt.I
          · obtain ⟨heG, hown⟩ := bt.mem_E_gray_of_I_edge hxI huv u.2 v.2
            rcases Finset.mem_union.mp hmem with hB | hD
            · exact (Finset.mem_sdiff.mp (hB_sub hB)).2 heG
            · apply hxS
              refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨s(u.1, v.1), hD⟩,
                Finset.mem_attach _ _, hown⟩)
          · have hxU : x ∈ bt.U \ ∅ := Finset.mem_sdiff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxI⟩, Finset.notMem_empty _⟩
            have hloop : ({⟨x, hxU⟩} : Finset _) ∈ (bt.hypergraphSystem ∅).edges s(u.1, v.1) := by
              refine bt.mem_hypergraphSystem_loop ∅ s(u.1, v.1) ⟨x, hxU⟩ fun w hw => ?_
              simp only [Sym2.mem_iff] at hw
              rcases hw with rfl | rfl
              · exact u.2
              · exact v.2
            have hhit : ∃ z ∈ ({⟨x, hxU⟩} : Finset {z : V // z ∈ bt.U \ ∅}), z.1 ∈ C := by
              rcases Finset.mem_union.mp hmem with hB | hD
              · exact (hB_def _ (hB_sub hB)).mp hB _ hloop
              · exact hD_hit _ hD _ hloop
            rcases hhit with ⟨z, hz, hzC⟩
            rw [Finset.mem_singleton] at hz
            rw [hz] at hzC
            exact hxS (Finset.mem_union_left _ hzC)
        exact (SimpleGraph.Adj.reachable
          (show F_BD.Adj u.1 v.1 from (SimpleGraph.deleteEdges_adj ..).mpr ⟨huv, hnotBD⟩)).trans ih
    exact SimpleGraph.ConnectedComponent.sound (hreach p)
  -- Step 2c: Define labeling `lbl : (G - S) → F_BD.ConnectedComponent` constant on edges of `G - S`.
  let lbl : ↑(S : Set V)ᶜ → F_BD.ConnectedComponent := fun x =>
    F_BD.connectedComponentMk (bt.Q_nonempty x.1).choose
  have hlbl_eq : ∀ (x : ↑(S : Set V)ᶜ) (w : Fin bt.n), w ∈ bt.Q x.1 →
      lbl x = F_BD.connectedComponentMk w := fun x w hw =>
    hQx_in_comp x.1 x.2 _ (bt.Q_nonempty x.1).choose_spec w hw
  have hlbl_adj : ∀ x y : ↑(S : Set V)ᶜ, (G.induce (S : Set V)ᶜ).Adj x y → lbl x = lbl y := by
    intro x y hadj
    change G.Adj x.1 y.1 at hadj
    rcases bt.adj_bridge x.1 y.1 hadj with hnd | ⟨t, u, htu, htx, huy, hxI, hyI⟩
    · rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨w, hwx, hwy⟩
      rw [hlbl_eq x w hwx, hlbl_eq y w hwy]
    · have hnotBD : s(t, u) ∉ B ∪ D := by
        intro hmem
        have hxU : x.1 ∈ bt.U \ ∅ := Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxI⟩, Finset.notMem_empty _⟩
        have hyU : y.1 ∈ bt.U \ ∅ := Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyI⟩, Finset.notMem_empty _⟩
        have hpair : ({⟨x.1, hxU⟩, ⟨y.1, hyU⟩} : Finset _) ∈
            (bt.hypergraphSystem ∅).edges s(t, u) :=
          bt.mem_hypergraphSystem_pair ∅ hadj htx huy
        have hhit : ∃ z ∈ ({⟨x.1, hxU⟩, ⟨y.1, hyU⟩} : Finset {z : V // z ∈ bt.U \ ∅}), z.1 ∈ C := by
          rcases Finset.mem_union.mp hmem with hB | hD
          · exact (hB_def _ (hB_sub hB)).mp hB _ hpair
          · exact hD_hit _ hD _ hpair
        rcases hhit with ⟨z, hz, hzC⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact x.2 (Finset.mem_union_left _ hzC)
        · exact y.2 (Finset.mem_union_left _ hzC)
      rw [hlbl_eq x t htx, hlbl_eq y u huy]
      exact SimpleGraph.ConnectedComponent.sound
        (SimpleGraph.Adj.reachable ((SimpleGraph.deleteEdges_adj ..).mpr ⟨htu, hnotBD⟩))
  -- Step 2d: Every region `R ∈ regions` is hit by `lbl x` for some `x ∉ S`!
  have hhit_regions : ∀ R ∈ regions, ∃ x : ↑(S : Set V)ᶜ, lbl x = R := by
    intro R hR
    rcases (Finset.mem_filter.mp hR).2 with ⟨w₀, hw₀R, hw₀_act⟩
    let K := F_B.connectedComponentMk w₀
    -- Case 1: No edge of `D` has an endpoint in `R`. Then `R` equals `K`!
    by_cases hDtouch : ∃ d ∈ D, ∃ t : Fin bt.n, t ∈ d ∧ t ∈ R
    · -- Case 2: Some `d ∈ D` touches `R` at endpoint `t ∈ R` (`bt.T.degree t = 2`).
      obtain ⟨d, hdD, t, htd, htR⟩ := hDtouch
      have ht_deg2 : bt.T.degree t = 2 :=
        bt.validGrayMatching.endpoints_deg_two d (hD_sub hdD) t htd
      have hd_edge : d ∈ bt.T.edgeSet := SimpleGraph.mem_edgeFinset.mp (hD_edges hdD)
      -- Let `u` be the other endpoint of `d`, and `v` be the other `T`-neighbor of `t`.
      have hnb2 : (bt.T.neighborFinset t).card = 2 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, ht_deg2]
      obtain ⟨u, hu_eq⟩ : ∃ u : Fin bt.n, d = s(t, u) := by
        induction d using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at htd
          rcases htd with rfl | rfl
          · exact ⟨b, rfl⟩
          · exact ⟨a, Sym2.eq_swap⟩
      have htu : bt.T.Adj t u := by rw [hu_eq] at hd_edge; exact hd_edge
      have hu_mem : u ∈ bt.T.neighborFinset t := (SimpleGraph.mem_neighborFinset _ _ _).mpr htu
      have hrest_pos : 0 < ((bt.T.neighborFinset t).erase u).card := by
        rw [Finset.card_erase_of_mem hu_mem]; omega
      obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hrest_pos
      have hvu : v ≠ u := (Finset.mem_erase.mp hv_mem).1
      have htv : bt.T.Adj t v := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hv_mem).2
      let f : Sym2 (Fin bt.n) := s(t, v)
      have hf_ne_d : f ≠ d := by
        rw [hu_eq]; intro heq
        simp only [f, Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact hvu h
        · exact bt.T.ne_of_adj htu h
      have hf_black : f ∈ bt.E_black := by
        refine Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr htv, fun hfG => ?_⟩
        exact hf_ne_d (bt.validGrayMatching.is_matching f hfG d (hD_sub hdD) t
          (Sym2.mem_mk_left t v) htd)
      have hf_notB : f ∉ B := fun hfB => hD_disj_B d hdD f hfB t htd (Sym2.mem_mk_left t v)
      have hnot_hit : ¬∀ h ∈ (bt.hypergraphSystem ∅).edges f, ∃ x ∈ h, x.1 ∈ C := by
        intro hall; exact hf_notB ((hB_def f hf_black).mpr hall)
      push Not at hnot_hit
      obtain ⟨h, hh_f, hh_avoid⟩ := hnot_hit
      rcases (bt.hypergraphSystem ∅).edges_valid f (SimpleGraph.mem_edgeFinset.mpr htv) h hh_f with
        ⟨x, rfl, hx⟩ | ⟨x, y, _, rfl, a, b, hab, ha, hb⟩
      · have hxC : x.1 ∉ C := hh_avoid x (Finset.mem_singleton_self x)
        have hxU : x.1 ∈ bt.U := (Finset.mem_sdiff.mp x.2).1
        have hxS : x.1 ∉ S := by
          intro hS
          rcases Finset.mem_union.mp hS with h1 | h2
          · exact hxC h1
          · rcases Finset.mem_image.mp h2 with ⟨d', _, heq⟩
            exact (Finset.mem_sdiff.mp hxU).2 (heq ▸ bt.grayOwner_mem_I ⟨d'.1, hD_sub d'.2⟩)
        refine ⟨⟨x.1, hxS⟩, ?_⟩
        rw [hlbl_eq ⟨x.1, hxS⟩ t (hx t (Sym2.mem_mk_left t v))]
        exact htR
      · -- Either `a = t` (`t ∈ Q x`) or `b = t` (`t ∈ Q y`).
        have htab : t = a ∨ t = b := by
          have : t ∈ s(a, b) := hab ▸ Sym2.mem_mk_left t v
          simpa [Sym2.mem_iff] using this
        rcases htab with rfl | rfl
        · have hxC : x.1 ∉ C := hh_avoid x (by simp)
          have hxS : x.1 ∉ S := by
            intro hS; rcases Finset.mem_union.mp hS with h1 | h2
            · exact hxC h1
            · rcases Finset.mem_image.mp h2 with ⟨d', _, heq⟩
              exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp x.2).1).2
                (heq ▸ bt.grayOwner_mem_I ⟨d'.1, hD_sub d'.2⟩)
          refine ⟨⟨x.1, hxS⟩, ?_⟩
          rw [hlbl_eq ⟨x.1, hxS⟩ t ha]; exact htR
        · have hyC : y.1 ∉ C := hh_avoid y (by simp)
          have hyS : y.1 ∉ S := by
            intro hS; rcases Finset.mem_union.mp hS with h1 | h2
            · exact hyC h1
            · rcases Finset.mem_image.mp h2 with ⟨d', _, heq⟩
              exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp y.2).1).2
                (heq ▸ bt.grayOwner_mem_I ⟨d'.1, hD_sub d'.2⟩)
          refine ⟨⟨y.1, hyS⟩, ?_⟩
          rw [hlbl_eq ⟨y.1, hyS⟩ t hb]; exact htR
    · -- Case 1: No edge of `D` touches `R`, so `R = K`, which contains a vertex `t` of degree `≤ 2`.
      push Not at hDtouch
      rcases (Finset.mem_filter.mp hw₀_act).2 with ⟨t, htK, ht_deg⟩
      have htR : t ∈ R := by
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (htK.trans rfl : F_B.connectedComponentMk t = F_B.connectedComponentMk w₀)
        -- Reverse walk from `w₀` to `t` in `F_B` stays inside `R` (never uses an edge of `D`!).
        have hstep : ∀ {a b : Fin bt.n}, F_B.Walk a b → a ∈ R → b ∈ R := by
          intro a b q haR
          induction q with
          | nil => exact haR
          | @cons u v _ huv _ ih =>
            have hnotD : s(u, v) ∉ D := fun hdD => hDtouch s(u, v) hdD u (Sym2.mem_mk_left u v) haR
            have huv_T : bt.T.Adj u v := (SimpleGraph.deleteEdges_adj ..).mp huv |>.1
            have huv_notB : s(u, v) ∉ B := (SimpleGraph.deleteEdges_adj ..).mp huv |>.2
            have huv_BD : F_BD.Adj u v := (SimpleGraph.deleteEdges_adj ..).mpr
              ⟨huv_T, fun h => by
                rcases Finset.mem_union.mp h with hb | hd
                · exact huv_notB hb
                · exact hnotD hd⟩
            have hvR : v ∈ R := (SimpleGraph.ConnectedComponent.sound huv_BD.reachable).symm.trans haR
            exact ih hvR
        exact hstep p.reverse hw₀R
      obtain ⟨i, hiI, hti⟩ := bt.deg_le_two_in_I t ht_deg
      have hiS : i ∉ S := by
        intro hS
        rcases Finset.mem_union.mp hS with h1 | h2
        · exact (Finset.mem_sdiff.mp (hCU h1)).2 hiI
        · rcases Finset.mem_image.mp h2 with ⟨d, _, heq⟩
          have htd : t ∈ d.1 := (bt.grayOwner_Q_iff ⟨d.1, hD_sub d.2⟩ t).mp (heq.symm ▸ hti)
          exact hDtouch d.1 d.2 t htd htR
      refine ⟨⟨i, hiS⟩, ?_⟩
      rw [hlbl_eq ⟨i, hiS⟩ t hti]; exact htR
  -- Step 2e: Conclude `regions.card ≤ compAfterDelete G S`.
  have hcomp_lb : regions.card ≤ compAfterDelete G S := by
    unfold compAfterDelete
    exact card_le_numComponents_of_adj_eq lbl hlbl_adj regions hhit_regions
  dsimp only [S, D_owners] at hScard hcomp_lb ⊢
  refine ⟨hScard, ?_⟩
  rw [hact_eq]
  omega

/-- When `B = ∅` on a tree `T`, `activeCompCount T ∅ = 1` (provided `2 ≤ |V(T)|`). -/
theorem activeCompCount_empty {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W) :
    activeCompCount T ∅ = 1 := by
  classical
  unfold activeCompCount
  rw [Nat.card_eq_fintype_card]
  have hconn : (T.deleteEdges ((∅ : Finset (Sym2 W)) : Set (Sym2 W))).Connected := by
    have heq : T.deleteEdges ((∅ : Finset (Sym2 W)) : Set (Sym2 W)) = T := by
      simp
    rw [heq]; exact hT.connected
  have h1 := numComponents_eq_one_of_connected hconn
  rw [numComponents_eq_fintype_card] at h1
  obtain ⟨z, _, _, hz1, _⟩ := exists_two_leaves_of_isTree hT hcard
  have hall : ∀ c : (T.deleteEdges ((∅ : Finset (Sym2 W)) : Set (Sym2 W))).ConnectedComponent,
      ∃ v : W, v ∈ c ∧ T.degree v ≤ 2 := by
    intro c
    have hsub : Subsingleton (T.deleteEdges ((∅ : Finset (Sym2 W)) : Set (Sym2 W))).ConnectedComponent :=
      Fintype.card_le_one_iff_subsingleton.mp h1.le
    refine ⟨z, ?_, by omega⟩
    exact hsub.elim _ c
  have heq_univ : (Finset.univ.filter (fun c : (T.deleteEdges ((∅ : Finset (Sym2 W)) : Set (Sym2 W))).ConnectedComponent =>
      ∃ v : W, v ∈ c ∧ T.degree v ≤ 2)) = Finset.univ := by
    ext c; simp [hall c]
  have hc : Fintype.card {c : (T.deleteEdges ((∅ : Finset (Sym2 W)) : Set (Sym2 W))).ConnectedComponent |
      ∃ v : W, v ∈ c ∧ T.degree v ≤ 2} =
      (Finset.univ.filter (fun c : (T.deleteEdges ((∅ : Finset (Sym2 W)) : Set (Sym2 W))).ConnectedComponent =>
        ∃ v : W, v ∈ c ∧ T.degree v ≤ 2)).card := by
    convert Fintype.card_ofFinset
      (p := {c : (T.deleteEdges ((∅ : Finset (Sym2 W)) : Set (Sym2 W))).ConnectedComponent |
        ∃ v : W, v ∈ c ∧ T.degree v ≤ 2})
      (Finset.univ.filter (fun c : (T.deleteEdges ((∅ : Finset (Sym2 W)) : Set (Sym2 W))).ConnectedComponent =>
        ∃ v : W, v ∈ c ∧ T.degree v ≤ 2)) (by intro c; simp)
  rw [hc, heq_univ, Finset.card_univ, h1]

/-- **Lemma `lem:hall` (complete two-part statement)**: combines part (i)
(`hall_failure_vertex_cover` specialized to `bt.hypergraphSystem ∅`) and part (ii)
(`hall_separating_set_components`) into a single declaration. -/
theorem paper_lem_hall {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (bt : BaseTree G) :
    (∀ {F₀ : Finset (Sym2 (Fin bt.n))}, F₀ ⊆ bt.T.edgeFinset →
      ∀ {q : Sym2 (Fin bt.n) → ℕ}, (∀ e ∈ F₀, 1 ≤ q e) →
      ¬HasMatchingOfSize ((bt.hypergraphSystem ∅).unionEdges F₀) (∑ e ∈ F₀, q e) →
      ∃ C : Finset V, C ⊆ bt.U ∧ C.card ≤ (∑ e ∈ F₀, q e) - 1 ∧
        ∀ h ∈ (bt.hypergraphSystem ∅).unionEdges F₀, ∃ x ∈ h, x.1 ∈ C) ∧
    (∀ {C : Finset V}, C ⊆ bt.U →
      ∀ {B D : Finset (Sym2 (Fin bt.n))}
      (hB_sub : B ⊆ bt.E_black)
      (_ : ∀ e ∈ bt.E_black, e ∈ B ↔
        ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C)
      (hD_sub : D ⊆ bt.E_gray)
      (_ : ∀ e ∈ D, ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C)
      (_ : ∀ d ∈ D, ∀ b ∈ B, ∀ w : Fin bt.n, w ∈ d → w ∉ b),
      let D_owners : Finset V := (D.attach).image (fun d => bt.grayOwner ⟨d.1, hD_sub d.2⟩)
      let S : Finset V := C ∪ D_owners
      S.card = C.card + D.card ∧
      activeCompCount bt.T B + D.card ≤ compAfterDelete G S) := by
  refine ⟨?_, ?_⟩
  · intro F₀ hF₀ q _ hno
    obtain ⟨Csub, hCcard, hChit⟩ :=
      hall_failure_vertex_cover bt.isTree (bt.hypergraphSystem ∅) hF₀ hno
    refine ⟨Csub.image Subtype.val, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
      exact (Finset.mem_sdiff.mp x.2).1
    · have hle : (Csub.image Subtype.val).card ≤ Csub.card := Finset.card_image_le
      omega
    · intro h hh
      have hnd := hChit h hh
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨x, hxC, hxh⟩
      exact ⟨x, hxh, Finset.mem_image_of_mem Subtype.val hxC⟩
  · intro C hCU B D hB_sub hB_def hD_sub hD_hit hD_disj_B
    exact hall_separating_set_components bt hCU hB_sub hB_def hD_sub hD_hit hD_disj_B

end KonigAndHall

end ChvatalToughness
