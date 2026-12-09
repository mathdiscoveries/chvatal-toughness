/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChvatalToughness.BBVRigidity
public import ChvatalToughness.LeafageHamiltonicity
public import ChvatalToughness.SEPPhaseTransition
public import ChvatalToughness.SplitAndExtremals

import Mathlib.Tactic

/-!
# Statements of the Draft 1 paper

Each theorem `paper_*` of this module is the Lean statement that the paper
`papers/chvatal-toughness/draft1` cites for one of its claims. `paper_discharge` proves a
sharper inequality than `theorem1_1_core_tree_discharging` (it subtracts the number of
incidences between leaves and the cut), and `paper_chordalBBV` adds the chordality of the
graphs; the other theorems collect results of the modules they import.
-/

@[expose] public section

namespace ChvatalToughness

open Finset

section Discharge

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Number of pairs `(v, e)` with `v` a leaf of `T`, `e ∈ B` and `v ∈ e`. -/
def leafIncidence (T : SimpleGraph W) [DecidableRel T.Adj] (B : Finset (Sym2 W)) : ℕ :=
  ∑ v ∈ Finset.univ.filter (fun v : W => T.degree v = 1), edgeSubsetDeg B v

/-- Discharging inequality on a tree, with the leaf term: `Q ≤ 4 r + s - 4 - λ`. -/
theorem paper_discharge {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W)
    {E_gray B F_gray : Finset (Sym2 W)}
    (hgray : ValidGrayMatching T E_gray)
    (hB_sub : B ⊆ T.edgeFinset) (hB_ne : B.Nonempty)
    (hF_sub : F_gray ⊆ E_gray)
    (hF_touch : ∀ g ∈ F_gray, ∃ b ∈ B, ∃ v : W, v ∈ g ∧ v ∈ b) :
    let r := activeCompCount T B
    let s := inactiveCompCount T B
    let Q := 2 * B.card + F_gray.card
    r + s = B.card + 1 ∧
    2 ≤ r ∧ s + 2 ≤ r ∧ s ≤ branchCount T ∧ branchCount T + 2 ≤ leafCount T ∧
    Q + 4 + leafIncidence T B ≤ 4 * r + s ∧ Q + 6 ≤ 5 * r ∧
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
  have hFgray_le_act : F_gray.card + leafIncidence T B ≤
      ∑ c ∈ actSet, ∑ v : ↥c, edgeSubsetDeg B v.1 := by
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
    let Lf : Finset W := Finset.univ.filter (fun v : W => T.degree v = 1)
    have hdisjL : Disjoint Vtouch Lf := by
      rw [Finset.disjoint_left]
      intro v hv hL
      rcases Finset.mem_image.mp hv with ⟨g, _, rfl⟩
      have h1 : T.degree (fv g) = 1 := (Finset.mem_filter.mp hL).2
      have h2 := hfv_deg g
      omega
    have hVtouch_act : ∑ v ∈ Vtouch ∪ Lf, edgeSubsetDeg B v ≤
        ∑ c ∈ actSet, ∑ v : ↥c, edgeSubsetDeg B v.1 := by
      have hsub_sum : ∑ v ∈ Vtouch ∪ Lf, edgeSubsetDeg B v ≤
          ∑ v ∈ Finset.univ.filter (fun v : W => F.connectedComponentMk v ∈ actSet),
            edgeSubsetDeg B v := by
        refine Finset.sum_le_sum_of_subset fun v hv => ?_
        have hle : T.degree v ≤ 2 := by
          rcases Finset.mem_union.mp hv with hv | hv
          · rcases Finset.mem_image.mp hv with ⟨g, _, rfl⟩
            rw [hfv_deg g]
          · rw [(Finset.mem_filter.mp hv).2]; omega
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, actSet]
        exact ⟨v, rfl, hle⟩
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
    rw [Finset.sum_union hdisjL] at hVtouch_act
    have hLf : ∑ v ∈ Lf, edgeSubsetDeg B v = leafIncidence T B := rfl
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

end Discharge

/-- `G` has a perfect elimination ordering: the neighbors of a vertex that come later in the
ordering are pairwise adjacent. A finite graph is chordal exactly when such an ordering exists. -/
def HasPerfectEliminationOrdering {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ rank : V → ℕ, Function.Injective rank ∧
    ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → rank u < rank v → rank u < rank w → G.Adj v w

/-- Position of the gadget vertices in an elimination ordering of `bbvGadgetM`. -/
def gadgetMRank (u : Fin 7) : ℕ :=
  if u = 0 then 5 else if u = 1 then 6 else if u = 2 then 4 else if u = 3 then 0
  else if u = 4 then 3 else if u = 5 then 1 else 2

theorem gadgetMRank_injective : Function.Injective gadgetMRank := by decide

theorem gadgetMRank_spec : ∀ u v w : Fin 7, bbvGadgetM.Adj u v → bbvGadgetM.Adj u w → v ≠ w →
    gadgetMRank u < gadgetMRank v → gadgetMRank u < gadgetMRank w → bbvGadgetM.Adj v w := by
  decide

theorem gadgetMRank_lt_seven : ∀ u : Fin 7, gadgetMRank u < 7 := by decide

theorem gadgetMRank_port : ∀ u : Fin 7, 5 ≤ gadgetMRank u ↔ (u = 0 ∨ u = 1) := by decide

/-- Elimination rank on the vertices of `ChordalBBV ℓ m`. Gadget interiors come first, then
the ports, then the apex vertices. -/
def chordalBBVRank (ℓ m : ℕ) : ChordalBBVVert ℓ m → ℕ
  | .inl k => 7 * m + k.val
  | .inr (i, u) => gadgetMRank u * m + i.val

theorem mul_step {a b m : ℕ} (h : a < b) : a * m + m ≤ b * m := by
  have h2 : (a + 1) * m ≤ b * m := Nat.mul_le_mul_right m h
  rwa [Nat.add_mul, Nat.one_mul] at h2

theorem chordalBBVRank_le {ℓ m : ℕ} {i j : Fin m} {u v : Fin 7}
    (h : chordalBBVRank ℓ m (.inr (i, u)) < chordalBBVRank ℓ m (.inr (j, v))) :
    gadgetMRank u ≤ gadgetMRank v := by
  by_contra hlt
  have hj := j.isLt
  have h1 := mul_step (m := m) (not_le.mp hlt)
  simp only [chordalBBVRank] at h
  omega

theorem chordalBBVRank_inr_lt {ℓ m : ℕ} (p : Fin m × Fin 7) (k : Fin ℓ) :
    chordalBBVRank ℓ m (.inr p) < chordalBBVRank ℓ m (.inl k) := by
  have hj := p.1.isLt
  have h1 := mul_step (m := m) (gadgetMRank_lt_seven p.2)
  simp only [chordalBBVRank]
  omega

theorem chordalBBVRank_injective (ℓ m : ℕ) : Function.Injective (chordalBBVRank ℓ m) := by
  rintro (k | ⟨i, u⟩) (k' | ⟨j, v⟩) h
  · simp only [chordalBBVRank] at h
    exact congrArg Sum.inl (Fin.ext (by omega))
  · have := chordalBBVRank_inr_lt (ℓ := ℓ) (j, v) k
    omega
  · have := chordalBBVRank_inr_lt (ℓ := ℓ) (i, u) k'
    omega
  · simp only [chordalBBVRank] at h
    have hi := i.isLt
    have hj := j.isLt
    have hr : gadgetMRank u = gadgetMRank v := by
      rcases lt_trichotomy (gadgetMRank u) (gadgetMRank v) with hlt | heq | hlt
      · have h2 := mul_step (m := m) hlt
        omega
      · exact heq
      · have h2 := mul_step (m := m) hlt
        omega
    have huv := gadgetMRank_injective hr
    subst huv
    have hij : i = j := Fin.ext (by omega)
    subst hij
    rfl

theorem chordalBBV_hasPEO (ℓ m : ℕ) : HasPerfectEliminationOrdering (ChordalBBV ℓ m) := by
  refine ⟨chordalBBVRank ℓ m, chordalBBVRank_injective ℓ m, ?_⟩
  rintro (k | ⟨i, u⟩) y z hxy hxz hyz hry hrz
  · have key : ∀ y : ChordalBBVVert ℓ m, chordalBBVRank ℓ m (.inl k) < chordalBBVRank ℓ m y →
        ∃ k', y = .inl k' := by
      rintro (k' | p) h
      · exact ⟨k', rfl⟩
      · have := chordalBBVRank_inr_lt (ℓ := ℓ) p k
        omega
    obtain ⟨k1, rfl⟩ := key y hry
    obtain ⟨k2, rfl⟩ := key z hrz
    exact fun h => hyz (congrArg Sum.inl h)
  · rcases y with k1 | ⟨j, v⟩
    · rcases z with k2 | ⟨j', w⟩
      · exact fun h => hyz (congrArg Sum.inl h)
      · trivial
    · rcases z with k2 | ⟨j', w⟩
      · trivial
      · have h1 := chordalBBVRank_le hry
        have h2 := chordalBBVRank_le hrz
        change chordalBBVAdj ℓ m (.inr (i, u)) (.inr (j, v)) at hxy
        change chordalBBVAdj ℓ m (.inr (i, u)) (.inr (j', w)) at hxz
        change chordalBBVAdj ℓ m (.inr (j, v)) (.inr (j', w))
        simp only [chordalBBVAdj] at hxy hxz ⊢
        have hport : ∀ {a b : Fin 7}, gadgetMRank a ≤ gadgetMRank b → (a = 0 ∨ a = 1) →
            (b = 0 ∨ b = 1) := fun hab ha =>
          (gadgetMRank_port _).mp (le_trans ((gadgetMRank_port _).mpr ha) hab)
        by_cases hij : i = j
        · by_cases hij' : i = j'
          · subst hij; subst hij'
            simp only [↓reduceIte] at hxy hxz ⊢
            have hvw : v ≠ w := fun h => hyz (by rw [h])
            have l1 : gadgetMRank u < gadgetMRank v := lt_of_le_of_ne h1 fun h =>
              bbvGadgetM.ne_of_adj hxy (gadgetMRank_injective h)
            have l2 : gadgetMRank u < gadgetMRank w := lt_of_le_of_ne h2 fun h =>
              bbvGadgetM.ne_of_adj hxz (gadgetMRank_injective h)
            exact gadgetMRank_spec u v w hxy hxz hvw l1 l2
          · subst hij
            simp only [hij', ↓reduceIte] at hxy hxz ⊢
            exact ⟨hport h1 hxz.1, hxz.2⟩
        · by_cases hij' : i = j'
          · subst hij'
            have hji : j ≠ i := Ne.symm hij
            simp only [hij, hji, ↓reduceIte] at hxy hxz ⊢
            exact ⟨hxy.2, hport h2 hxy.1⟩
          · simp only [hij, hij', ↓reduceIte] at hxy hxz
            by_cases hjj : j = j'
            · subst hjj
              simp only [↓reduceIte]
              have hvw : v ≠ w := fun h => hyz (by rw [h])
              rcases hxy.2 with rfl | rfl <;> rcases hxz.2 with rfl | rfl
              · exact absurd rfl hvw
              · decide
              · decide
              · exact absurd rfl hvw
            · simp only [hjj, ↓reduceIte]
              exact ⟨hxy.2, hxz.2⟩
section ChordalToughness

theorem gadgetM_clique1 : ∀ a b : Fin 7, (a = 2 ∨ a = 5) → (b = 2 ∨ b = 5) → a ≠ b →
    bbvGadgetM.Adj a b := by decide

theorem gadgetM_clique2 : ∀ a b : Fin 7, (a = 3 ∨ a = 4 ∨ a = 6) → (b = 3 ∨ b = 4 ∨ b = 6) →
    a ≠ b → bbvGadgetM.Adj a b := by decide

theorem gadgetM_interior : ∀ a : Fin 7, a ≠ 0 → a ≠ 1 →
    (a = 2 ∨ a = 5) ∨ (a = 3 ∨ a = 4 ∨ a = 6) := by decide

theorem gadgetM_exit : ∀ x w : Fin 7, w ≠ 0 → w ≠ 1 → w ≠ x →
    (∃ p : Fin 7, (p = 0 ∨ p = 1) ∧ p ≠ x ∧ bbvGadgetM.Adj w p) ∨
    (∃ z p : Fin 7, (p = 0 ∨ p = 1) ∧ z ≠ x ∧ p ≠ x ∧
      bbvGadgetM.Adj w z ∧ bbvGadgetM.Adj z p) := by
  decide

/-- Every vertex set of the gadget `M` leaves at most two interior components, and has at least
`3 / 2` times as many vertices as it leaves interior components. -/
theorem bbvGadgetM_cut_profile (S₀ : Finset (Fin 7)) :
    omegaPrime bbvGadgetM 0 1 S₀ ≤ 2 ∧ 3 * omegaPrime bbvGadgetM 0 1 S₀ ≤ 2 * S₀.card := by
  classical
  let H := bbvGadgetM.induce (S₀ : Set (Fin 7))ᶜ
  let goodSet := Finset.univ.filter (fun c : H.ConnectedComponent =>
    ∀ x : ↑(S₀ : Set (Fin 7))ᶜ, x ∈ c → x.1 ≠ 0 ∧ x.1 ≠ 1)
  have hom_eq : omegaPrime bbvGadgetM 0 1 S₀ = goodSet.card := by
    unfold omegaPrime
    rw [Nat.card_eq_fintype_card]
    convert Fintype.card_ofFinset
      (p := {c : H.ConnectedComponent | ∀ x : ↑(S₀ : Set (Fin 7))ᶜ, x ∈ c → x.1 ≠ 0 ∧ x.1 ≠ 1})
      goodSet (by intro c; simp [goodSet])
  rw [hom_eq]
  -- `step`: the component of `x` contains every surviving neighbor of `x`.
  have step : ∀ (c : H.ConnectedComponent) (x y : ↑(S₀ : Set (Fin 7))ᶜ), x ∈ c →
      bbvGadgetM.Adj x.1 y.1 → y ∈ c := by
    intro c x y hx hadj
    change H.connectedComponentMk y = c
    have hx' : H.connectedComponentMk x = c := hx
    rw [← hx']
    exact (SimpleGraph.ConnectedComponent.sound
      (SimpleGraph.Adj.reachable (G := H) (show H.Adj x y from hadj))).symm
  have hmem_unique : ∀ (c d : H.ConnectedComponent) (x : ↑(S₀ : Set (Fin 7))ᶜ), x ∈ c → x ∈ d →
      c = d := by
    intro c d x hc hd
    have hc' : H.connectedComponentMk x = c := hc
    have hd' : H.connectedComponentMk x = d := hd
    rw [← hc', ← hd']
  have hport : ∀ c ∈ goodSet, ∀ x : ↑(S₀ : Set (Fin 7))ᶜ, x ∈ c → ∀ p : Fin 7,
      (p = 0 ∨ p = 1) → bbvGadgetM.Adj x.1 p → p ∈ S₀ := by
    intro c hc x hx p hp hadj
    by_contra hpS
    simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have h := hc ⟨p, hpS⟩ (step c x ⟨p, hpS⟩ hx hadj)
    rcases hp with rfl | rfl
    · exact h.1 rfl
    · exact h.2 rfl
  -- a representative of every component
  let rep : H.ConnectedComponent → ↑(S₀ : Set (Fin 7))ᶜ := fun c => c.nonempty_supp.some
  have hrep : ∀ c, rep c ∈ c := fun c => c.nonempty_supp.some_mem
  have hside : ∀ c ∈ goodSet, ((rep c).1 = 2 ∨ (rep c).1 = 5) ∨
      ((rep c).1 = 3 ∨ (rep c).1 = 4 ∨ (rep c).1 = 6) := by
    intro c hc
    simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have h := hc (rep c) (hrep c)
    exact gadgetM_interior _ h.1 h.2
  have hsame1 : ∀ c d : H.ConnectedComponent, ((rep c).1 = 2 ∨ (rep c).1 = 5) →
      ((rep d).1 = 2 ∨ (rep d).1 = 5) → c = d := by
    intro c d hc hd
    by_cases h : (rep c).1 = (rep d).1
    · have h' : rep c = rep d := Subtype.ext h
      exact hmem_unique c d (rep c) (hrep c) (h' ▸ hrep d)
    · exact hmem_unique c d (rep d)
        (step c (rep c) (rep d) (hrep c) (gadgetM_clique1 _ _ hc hd h)) (hrep d)
  have hsame2 : ∀ c d : H.ConnectedComponent,
      ((rep c).1 = 3 ∨ (rep c).1 = 4 ∨ (rep c).1 = 6) →
      ((rep d).1 = 3 ∨ (rep d).1 = 4 ∨ (rep d).1 = 6) → c = d := by
    intro c d hc hd
    by_cases h : (rep c).1 = (rep d).1
    · have h' : rep c = rep d := Subtype.ext h
      exact hmem_unique c d (rep c) (hrep c) (h' ▸ hrep d)
    · exact hmem_unique c d (rep d)
        (step c (rep c) (rep d) (hrep c) (gadgetM_clique2 _ _ hc hd h)) (hrep d)
  have hgood_le2 : goodSet.card ≤ 2 := by
    by_contra hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (not_le.mp hgt)
    rcases hside a ha with ha1 | ha2 <;> rcases hside b hb with hb1 | hb2 <;>
      rcases hside c hc with hc1 | hc2
    · exact hab (hsame1 _ _ ha1 hb1)
    · exact hab (hsame1 _ _ ha1 hb1)
    · exact hac (hsame1 _ _ ha1 hc1)
    · exact hbc (hsame2 _ _ hb2 hc2)
    · exact hbc (hsame1 _ _ hb1 hc1)
    · exact hac (hsame2 _ _ ha2 hc2)
    · exact hab (hsame2 _ _ ha2 hb2)
    · exact hab (hsame2 _ _ ha2 hb2)
  refine ⟨hgood_le2, ?_⟩
  rcases Nat.le_succ_iff.mp hgood_le2 with hle1 | h2
  · rcases Nat.le_succ_iff.mp hle1 with h0 | h1
    · omega
    · suffices hge2 : 2 ≤ S₀.card by omega
      by_contra hlt2
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < goodSet.card)
      have hc' := hc
      simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      have hw := hc' (rep c) (hrep c)
      -- a vertex `x` such that everything different from `x` survives
      obtain ⟨x, hx⟩ : ∃ x : Fin 7, ∀ z : Fin 7, z ≠ x → z ∉ S₀ := by
        by_cases hS0 : S₀ = ∅
        · exact ⟨0, fun z _ => by simp [hS0]⟩
        · have h1S : S₀.card = 1 := by
            have := (Finset.nonempty_iff_ne_empty.mpr hS0).card_pos
            omega
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1S
          exact ⟨x, fun z hz => by simp [hz]⟩
      by_cases hwx : (rep c).1 = x
      · -- then `x ∉ S₀`, so `S₀ = ∅`; use any exit avoiding nothing
        have hall : ∀ z : Fin 7, z ∉ S₀ := by
          intro z
          by_cases hz : z = x
          · rw [hz, ← hwx]; exact (rep c).2
          · exact hx z hz
        rcases gadgetM_exit 0 (rep c).1 hw.1 hw.2 hw.1 with ⟨p, hp, _, hadj⟩ | ⟨z, p, hp, _, _, h1, h2⟩
        · exact hall p (hport c hc (rep c) (hrep c) p hp hadj)
        · exact hall p (hport c hc ⟨z, hall z⟩
            (step c (rep c) ⟨z, hall z⟩ (hrep c) h1) p hp h2)
      · rcases gadgetM_exit x (rep c).1 hw.1 hw.2 hwx with
          ⟨p, hp, hpx, hadj⟩ | ⟨z, p, hp, hzx, hpx, h1, h2⟩
        · exact hx p hpx (hport c hc (rep c) (hrep c) p hp hadj)
        · exact hx p hpx (hport c hc ⟨z, hx z hzx⟩
            (step c (rep c) ⟨z, hx z hzx⟩ (hrep c) h1) p hp h2)
  · suffices hge3 : 3 ≤ S₀.card by omega
    have key : ∀ c ∈ goodSet, ∀ d ∈ goodSet, c ≠ d → ((rep c).1 = 2 ∨ (rep c).1 = 5) →
        ((rep d).1 = 3 ∨ (rep d).1 = 4 ∨ (rep d).1 = 6) → 3 ≤ S₀.card := by
      intro c hc d hd hcd h25 h346
      have card3 : ∀ a b e : Fin 7, a ≠ b → a ≠ e → b ≠ e → a ∈ S₀ → b ∈ S₀ → e ∈ S₀ →
          3 ≤ S₀.card := by
        intro a b e hab hae hbe ha hb he
        have hsub : ({a, b, e} : Finset (Fin 7)) ⊆ S₀ := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hcard : ({a, b, e} : Finset (Fin 7)).card = 3 :=
          Finset.card_eq_three.mpr ⟨a, b, e, hab, hae, hbe, rfl⟩
        rw [← hcard]
        exact Finset.card_le_card hsub
      -- a surviving vertex 4 lies in `d`
      have h4d : ∀ h4 : (4 : Fin 7) ∉ S₀, (⟨4, h4⟩ : ↑(S₀ : Set (Fin 7))ᶜ) ∈ d := by
        intro h4
        by_cases h : (rep d).1 = 4
        · have h' : rep d = ⟨4, h4⟩ := Subtype.ext h
          exact h' ▸ hrep d
        · exact step d (rep d) ⟨4, h4⟩ (hrep d) (gadgetM_clique2 _ _ h346 (by simp) h)
      -- if 2 survives it lies in `c`
      have h2c : ∀ h2 : (2 : Fin 7) ∉ S₀, (⟨2, h2⟩ : ↑(S₀ : Set (Fin 7))ᶜ) ∈ c := by
        intro h2
        by_cases h : (rep c).1 = 2
        · have h' : rep c = ⟨2, h2⟩ := Subtype.ext h
          exact h' ▸ hrep c
        · exact step c (rep c) ⟨2, h2⟩ (hrep c) (gadgetM_clique1 _ _ h25 (by simp) h)
      by_cases h2S : (2 : Fin 7) ∈ S₀
      · have hr5 : (rep c).1 = 5 := by
          rcases h25 with h | h
          · exact absurd (h ▸ h2S) (rep c).2
          · exact h
        have h1S : (1 : Fin 7) ∈ S₀ :=
          hport c hc (rep c) (hrep c) 1 (Or.inr rfl) (by rw [hr5]; decide)
        by_cases h4S : (4 : Fin 7) ∈ S₀
        · exact card3 1 2 4 (by decide) (by decide) (by decide) h1S h2S h4S
        · have h0S : (0 : Fin 7) ∈ S₀ :=
            hport d hd ⟨4, h4S⟩ (h4d h4S) 0 (Or.inl rfl)
              (show bbvGadgetM.Adj 4 0 from by decide)
          exact card3 0 1 2 (by decide) (by decide) (by decide) h0S h1S h2S
      · have h0S : (0 : Fin 7) ∈ S₀ :=
          hport c hc ⟨2, h2S⟩ (h2c h2S) 0 (Or.inl rfl)
            (show bbvGadgetM.Adj 2 0 from by decide)
        have h1S : (1 : Fin 7) ∈ S₀ :=
          hport c hc ⟨2, h2S⟩ (h2c h2S) 1 (Or.inr rfl)
            (show bbvGadgetM.Adj 2 1 from by decide)
        have h4S : (4 : Fin 7) ∈ S₀ := by
          by_contra h4
          exact hcd (hmem_unique c d ⟨4, h4⟩
            (step c ⟨2, h2S⟩ ⟨4, h4⟩ (h2c h2S)
              (show bbvGadgetM.Adj 2 4 from by decide)) (h4d h4))
        exact card3 0 1 4 (by decide) (by decide) (by decide) h0S h1S h4S
    obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp (by omega : 1 < goodSet.card)
    rcases hside c hc with hc1 | hc2 <;> rcases hside d hd with hd1 | hd2
    · exact absurd (hsame1 _ _ hc1 hd1) hcd
    · exact key c hc d hd hcd hc1 hd2
    · exact key d hd c hc hcd.symm hd1 hc2
    · exact absurd (hsame2 _ _ hc2 hd2) hcd

/-- Every separating set `S` of `ChordalBBV ℓ m` leaves at most `2 m + 1` components, and
`2 ℓ + 3 (c - 1) ≤ 2 |S|` for the number `c` of components it leaves. -/
theorem chordalBBV_separating_cut_bounds {ℓ m : ℕ} (_hℓ : 1 ≤ ℓ) (_hm : 1 ≤ m)
    (S : Finset (ChordalBBVVert ℓ m)) (hS : IsSeparatingSet (ChordalBBV ℓ m) S) :
    compAfterDelete (ChordalBBV ℓ m) S ≤ 2 * m + 1 ∧
    2 * ℓ + 3 * (compAfterDelete (ChordalBBV ℓ m) S - 1) ≤ 2 * S.card := by
  classical
  let G := ChordalBBV ℓ m
  let H := G.induce (S : Set (ChordalBBVVert ℓ m))ᶜ
  have hapex_sub : ∀ k : Fin ℓ, (.inl k : ChordalBBVVert ℓ m) ∈ S := by
    intro k
    by_contra hkS
    have hconn : H.Connected := by
      have : Nonempty ↑(S : Set (ChordalBBVVert ℓ m))ᶜ := ⟨⟨.inl k, hkS⟩⟩
      refine ⟨fun x y => ?_⟩
      have hxk : H.Reachable x ⟨.inl k, hkS⟩ := by
        by_cases hx : x.1 = .inl k
        · exact (Subtype.ext hx : x = ⟨.inl k, hkS⟩) ▸ SimpleGraph.Reachable.refl _
        · refine SimpleGraph.Adj.reachable ?_
          change (ChordalBBV ℓ m).Adj x.1 (.inl k)
          cases hx1 : x.1 with
          | inl k' =>
            change k' ≠ k
            intro h; exact hx (by rw [hx1, h])
          | inr _ => trivial
      have hyk : H.Reachable y ⟨.inl k, hkS⟩ := by
        by_cases hy : y.1 = .inl k
        · exact (Subtype.ext hy : y = ⟨.inl k, hkS⟩) ▸ SimpleGraph.Reachable.refl _
        · refine SimpleGraph.Adj.reachable ?_
          change (ChordalBBV ℓ m).Adj y.1 (.inl k)
          cases hy1 : y.1 with
          | inl k' =>
            change k' ≠ k
            intro h; exact hy (by rw [hy1, h])
          | inr _ => trivial
      exact hxk.trans hyk.symm
    have h1 := numComponents_eq_one_of_connected hconn
    unfold IsSeparatingSet compAfterDelete at hS
    change 2 ≤ numComponents H at hS
    omega
  let Sloc (i : Fin m) : Finset (Fin 7) := Finset.univ.filter (fun v : Fin 7 => (.inr (i, v) : ChordalBBVVert ℓ m) ∈ S)
  have hScard_eq : S.card = ℓ + ∑ i : Fin m, (Sloc i).card := by
    have h1 : S = (Finset.univ.image (Sum.inl : Fin ℓ → ChordalBBVVert ℓ m)) ∪
        Finset.univ.biUnion (fun i : Fin m => (Sloc i).image (fun v => (.inr (i, v) : ChordalBBVVert ℓ m))) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Sloc, Finset.mem_filter]
      cases x with
      | inl k => simp [hapex_sub k]
      | inr p =>
        rcases p with ⟨i, v⟩
        constructor
        · intro h; right; exact ⟨i, v, h, rfl⟩
        · rintro (⟨_, h⟩ | ⟨j, w, hw, hEq⟩)
          · cases h
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at hEq
            rcases hEq with ⟨rfl, rfl⟩; exact hw
    rw [h1, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin,
        Finset.card_biUnion]
      · congr 1
        refine Finset.sum_congr rfl fun i _ =>
          Finset.card_image_of_injective _ (fun a b h => by simpa using h)
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro z hz1 hz2
        rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hz2 with ⟨_, _, hEq⟩
        simp only [Sum.inr.injEq, Prod.mk.injEq] at hEq
        exact hij hEq.1.symm
    · rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp hz2 with ⟨_, _, hi⟩
      rcases Finset.mem_image.mp hi with ⟨_, _, hEq⟩; cases hEq
  let Hi (i : Fin m) := bbvGadgetM.induce (Sloc i : Set (Fin 7))ᶜ
  let goodC (i : Fin m) : Finset (Hi i).ConnectedComponent :=
    Finset.univ.filter (fun comp => ∀ x : ↑(Sloc i : Set (Fin 7))ᶜ, x ∈ comp → x.1 ≠ 0 ∧ x.1 ≠ 1)
  have hgoodC_card : ∀ i : Fin m, (goodC i).card = omegaPrime bbvGadgetM 0 1 (Sloc i) := by
    intro i
    unfold omegaPrime; rw [Nat.card_eq_fintype_card]; symm
    convert Fintype.card_ofFinset
      (p := {comp : (Hi i).ConnectedComponent |
        ∀ x : ↑(Sloc i : Set (Fin 7))ᶜ, x ∈ comp → x.1 ≠ 0 ∧ x.1 ≠ 1})
      (goodC i) (by intro comp; simp [goodC])
  let connVerts : Finset ↑(S : Set (ChordalBBVVert ℓ m))ᶜ :=
    Finset.univ.filter (fun x => match x.1 with | .inr (_, v) => v = 0 ∨ v = 1 | _ => False)
  let repComp (i : Fin m) (comp : (Hi i).ConnectedComponent) : ↑(S : Set (ChordalBBVVert ℓ m))ᶜ :=
    let v := comp.nonempty_supp.some
    ⟨.inr (i, v.1), fun hS => v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)⟩
  let T_int : Finset ↑(S : Set (ChordalBBVVert ℓ m))ᶜ :=
    Finset.univ.biUnion (fun i : Fin m => (goodC i).image (repComp i))
  let T : Finset ↑(S : Set (ChordalBBVVert ℓ m))ᶜ :=
    if hconn : connVerts.Nonempty then insert hconn.choose T_int else T_int
  have hT_card : T.card ≤ (∑ i : Fin m, omegaPrime bbvGadgetM 0 1 (Sloc i)) + 1 := by
    have hTint_le : T_int.card ≤ ∑ i : Fin m, omegaPrime bbvGadgetM 0 1 (Sloc i) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← hgoodC_card i]
      exact Finset.card_image_le
    dsimp only [T]
    split_ifs with hconn
    · exact (Finset.card_insert_le _ _).trans (by omega)
    · omega
  have hT_cover : ∀ x : ↑(S : Set (ChordalBBVVert ℓ m))ᶜ, ∃ t ∈ T, H.Reachable x t := by
    intro x
    rcases hx : x.1 with k | ⟨i, v⟩
    · exact absurd (hx ▸ hapex_sub k) x.2
    · have hv_not : v ∉ Sloc i := fun hvS => x.2 (hx ▸ (Finset.mem_filter.mp hvS).2)
      let comp := (Hi i).connectedComponentMk ⟨v, hv_not⟩
      have hlift_reach : ∀ a b : ↑(Sloc i : Set (Fin 7))ᶜ, (Hi i).Reachable a b →
          H.Reachable
            ⟨.inr (i, a.1), fun hS => a.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)⟩
            ⟨.inr (i, b.1), fun hS => b.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)⟩ := by
        intro a b ⟨w⟩
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hadj _ ih =>
          refine (SimpleGraph.Adj.reachable ?_).trans ih
          change (ChordalBBV ℓ m).Adj (.inr (i, _)) (.inr (i, _))
          simp only [ChordalBBV, chordalBBVAdj, ↓reduceIte]
          exact hadj
      by_cases hgood : comp ∈ goodC i
      · refine ⟨repComp i comp, ?_, ?_⟩
        · have hmem_int : repComp i comp ∈ T_int :=
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨comp, hgood, rfl⟩⟩
          dsimp only [T]; split_ifs
          · exact Finset.mem_insert_of_mem hmem_int
          · exact hmem_int
        · have hreach_loc : (Hi i).Reachable ⟨v, hv_not⟩ comp.nonempty_supp.some :=
            SimpleGraph.ConnectedComponent.exact comp.nonempty_supp.some_mem.symm
          have hx_eq : x = ⟨.inr (i, v), fun hS => hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)⟩ :=
            Subtype.ext hx
          rw [hx_eq]
          exact hlift_reach _ _ hreach_loc
      · simp only [goodC, Finset.mem_filter, Finset.mem_univ, true_and] at hgood
        push Not at hgood
        obtain ⟨u, hu_comp, hu01⟩ := hgood
        have hu01' : u.1 = 0 ∨ u.1 = 1 := by by_cases h0 : u.1 = 0; exact Or.inl h0; exact Or.inr (hu01 h0)
        let uH : ↑(S : Set (ChordalBBVVert ℓ m))ᶜ :=
          ⟨.inr (i, u.1), fun hS => u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)⟩
        have huH_conn : uH ∈ connVerts := by simp [connVerts, uH, hu01']
        have hconn_ne : connVerts.Nonempty := ⟨uH, huH_conn⟩
        refine ⟨hconn_ne.choose, by simp [T, hconn_ne], ?_⟩
        have hreach1 : H.Reachable x uH := by
          have hrl : (Hi i).Reachable ⟨v, hv_not⟩ u :=
            SimpleGraph.ConnectedComponent.exact hu_comp.symm
          have hx_eq : x = ⟨.inr (i, v), fun hS => hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)⟩ :=
            Subtype.ext hx
          rw [hx_eq]
          exact hlift_reach _ _ hrl
        have hreach2 : H.Reachable uH hconn_ne.choose := by
          by_cases heq : uH = hconn_ne.choose
          · rw [heq]
          · refine SimpleGraph.Adj.reachable ?_
            have hc_mem := hconn_ne.choose_spec
            simp only [connVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hc_mem
            rcases hch : hconn_ne.choose.1 with k' | ⟨j, w⟩
            · simp [hch] at hc_mem
            · simp only [hch] at hc_mem
              change (ChordalBBV ℓ m).Adj (.inr (i, u.1)) hconn_ne.choose.1
              rw [hch]
              dsimp only [ChordalBBV, chordalBBVAdj]
              split_ifs with hij
              · subst hij
                have huw : u.1 ≠ w := fun h => heq (Subtype.ext (by simp [uH, hch, h]))
                rcases hu01' with h1 | h1 <;> rcases hc_mem with h2 | h2
                · exact absurd (h1.trans h2.symm) huw
                · rw [h1, h2]; decide
                · rw [h1, h2]; decide
                · exact absurd (h1.trans h2.symm) huw
              · exact ⟨hu01', hc_mem⟩
        exact hreach1.trans hreach2
  have hcomp_le : compAfterDelete G S ≤ (∑ i : Fin m, omegaPrime bbvGadgetM 0 1 (Sloc i)) + 1 := by
    unfold compAfterDelete
    exact (numComponents_le_card_of_cover T hT_cover).trans hT_card
  have hsum_ω_le : ∑ i : Fin m, omegaPrime bbvGadgetM 0 1 (Sloc i) ≤ 2 * m := by
    calc ∑ i : Fin m, omegaPrime bbvGadgetM 0 1 (Sloc i)
        ≤ ∑ _i : Fin m, 2 := Finset.sum_le_sum fun i _ => (bbvGadgetM_cut_profile (Sloc i)).1
      _ = 2 * m := by simp [mul_comm]
  have hsum_3ω_le : 3 * (∑ i : Fin m, omegaPrime bbvGadgetM 0 1 (Sloc i)) ≤
      2 * ∑ i : Fin m, (Sloc i).card := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (bbvGadgetM_cut_profile (Sloc i)).2
  dsimp only [G] at hcomp_le
  omega

/-- For `ℓ ≥ 2` the graph `ChordalBBV ℓ m` is `(ℓ + 3 m) / (2 m + 1)`-tough. -/
theorem chordalBBV_isTough {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : 1 ≤ m) :
    IsTough (ChordalBBV ℓ m) (((ℓ : ℚ) + 3 * m) / (2 * m + 1)) := by
  intro S hS
  have ⟨h1, h2⟩ := chordalBBV_separating_cut_bounds (by omega) hm S hS
  have hc2 : 2 ≤ compAfterDelete (ChordalBBV ℓ m) S := hS
  have hden : (0 : ℚ) < 2 * (m : ℚ) + 1 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  have h1q : (compAfterDelete (ChordalBBV ℓ m) S : ℚ) ≤ 2 * (m : ℚ) + 1 := by exact_mod_cast h1
  have h2n : 2 * ℓ + 3 * compAfterDelete (ChordalBBV ℓ m) S ≤ 2 * S.card + 3 := by omega
  have h2q : 2 * (ℓ : ℚ) + 3 * (compAfterDelete (ChordalBBV ℓ m) S : ℚ) ≤ 2 * (S.card : ℚ) + 3 := by
    exact_mod_cast h2n
  have hℓq : (2 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓ
  nlinarith

/-- For every `ε > 0` there is a graph that has a perfect elimination ordering, is
`(13/8 - ε)`-tough and is not fractionally Hamiltonian. -/
theorem paper_chordal_not_fractional (ε : ℚ) (hε : 0 < ε) :
    ∃ ℓ m : ℕ, 2 ≤ ℓ ∧ m = 4 * ℓ + 1 ∧
      HasPerfectEliminationOrdering (ChordalBBV ℓ m) ∧
      IsTough (ChordalBBV ℓ m) (13 / 8 - ε) ∧
      ¬∃ f : Sym2 (ChordalBBVVert ℓ m) → ℚ, IsSEPPolytope (ChordalBBV ℓ m) f := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N + 2, 4 * (N + 2) + 1, by omega, rfl, chordalBBV_hasPEO _ _, ?_,
    chordalBBV_not_sep_feasible (by omega) (by omega)⟩
  refine IsTough.mono ?_ (chordalBBV_isTough (ℓ := N + 2) (m := 4 * (N + 2) + 1)
    (by omega) (by omega))
  push_cast
  have hNpos : (0 : ℚ) ≤ N := Nat.cast_nonneg N
  have hεN : 1 < ε * N := by
    rw [div_lt_iff₀ hε] at hN
    linarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

end ChordalToughness

/-- The chordal graphs `G(M; ℓ, m)`: order, chordality, non-Hamiltonicity, the subtour lower
bound, and the exact range of fractional Hamiltonicity. -/
theorem paper_chordalBBV {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) :
    Fintype.card (ChordalBBVVert ℓ m) = ℓ + 7 * m ∧
    HasPerfectEliminationOrdering (ChordalBBV ℓ m) ∧
    (∀ f : Sym2 (ChordalBBVVert ℓ m) → ℚ, IsUnboundedSEP (ChordalBBV ℓ m) f →
      29 * (m : ℚ) / 4 ≤ totalWeight (ChordalBBV ℓ m) f) ∧
    (2 * ℓ + 1 ≤ m → ¬(ChordalBBV ℓ m).IsHamiltonian ∧
      ((∃ f : Sym2 (ChordalBBVVert ℓ m) → ℚ, IsSEPPolytope (ChordalBBV ℓ m) f) ↔ m ≤ 4 * ℓ)) :=
  ⟨card_chordalBBVVert ℓ m, chordalBBV_hasPEO ℓ m,
    fun _ hf => chordalBBV_sep_dual_lower_bound hℓ hf,
    fun hm => ⟨chordalBBV_not_isHamiltonian hℓ hm, theorem3_1_chordal_bbv_sep_iff hℓ hm⟩⟩

/-- The graphs `G(L; ℓ, m)` are non-Hamiltonian and fractionally Hamiltonian. -/
theorem paper_bbvL_sep {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 2 * ℓ + 1 ≤ m) :
    Fintype.card (BBVLVert ℓ m) = ℓ + 8 * m ∧ ¬(bbvLGraph ℓ m).IsHamiltonian ∧
    ∃ f : Sym2 (BBVLVert ℓ m) → ℚ, IsSEPPolytope (bbvLGraph ℓ m) f :=
  ⟨card_bbvLVert ℓ m, bbvLGraph_not_isHamiltonian hℓ hm,
    bbvLPrimal ℓ m, theorem3_1_bbvLGraph_sep_feasible hℓ hm⟩

/-- Orders of two-port graphs: non-Hamiltonicity and the minimum orders 25, 42 and 59. -/
theorem paper_bbv_orders :
    (∀ {ℓ c m : ℕ} {wSize : Fin m → ℕ} {G : SimpleGraph (GenBBVVert ℓ c m wSize)}
      {portU portV : Fin m → Fin c}, IsGenBBVGraph G portU portV →
      ¬G.IsHamiltonian ∧
      (IsTough G (3 / 2) → 25 ≤ Fintype.card (GenBBVVert ℓ c m wSize)) ∧
      (IsTough G 2 → 42 ≤ Fintype.card (GenBBVVert ℓ c m wSize)) ∧
      (∀ t : ℚ, 2 < t → IsTough G t → 59 ≤ Fintype.card (GenBBVVert ℓ c m wSize))) ∧
    (Fintype.card (BBVLVert 1 3) = 25 ∧ ¬(bbvLGraph 1 3).IsHamiltonian ∧
      IsTough (bbvLGraph 1 3) (3 / 2)) ∧
    (Fintype.card (BBVLVert 2 5) = 42 ∧ ¬(bbvLGraph 2 5).IsHamiltonian ∧
      IsTough (bbvLGraph 2 5) 2) ∧
    (Fintype.card (BBVLVert 3 7) = 59 ∧ ¬(bbvLGraph 3 7).IsHamiltonian ∧
      IsTough (bbvLGraph 3 7) (31 / 15) ∧ (2 : ℚ) < 31 / 15) := by
  refine ⟨fun hG => ⟨genBBV_not_isHamiltonian hG, theorem2_4_bbv_min_order_25 hG,
    theorem2_4_bbv_min_order_42 hG, fun t ht hT => theorem2_4_bbv_min_order_59 hG ht hT⟩, ?_⟩
  exact bbvLGraph_attainment_25_42_59

/-- Gadgets on at most seven vertices always have a bad interior cut. -/
theorem paper_gadget {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (hlo : 3 ≤ Fintype.card V) (hno : ¬HasHamiltonianPathBetween H u v) :
    (Fintype.card V ≤ 5 →
      ∃ S₀ : Finset V, 1 ≤ omegaPrime H u v S₀ ∧ S₀.card ≤ omegaPrime H u v S₀) ∧
    (Fintype.card V ≤ 7 →
      ∃ S₀ : Finset V, 1 ≤ omegaPrime H u v S₀ ∧ S₀.card + 1 ≤ 2 * omegaPrime H u v S₀) :=
  ⟨fun h => theorem2_3_gadget_barrier_le_5 huv hlo h hno,
    fun h => theorem2_3_7vertex_gadget_barrier huv hlo h hno⟩

/-- The gadget `L` on eight vertices has no Hamiltonian path between its ports and every
interior cut of it has at least twice as many vertices as interior components. -/
theorem paper_gadgetL : ¬HasHamiltonianPathBetween bbvGadgetL 0 1 ∧
    BBVInteriorCutCond bbvGadgetL 0 1 :=
  ⟨bbvGadgetL_no_ham_path, bbvGadgetL_interior_cut_cond⟩

/-- Chvátal's split graphs: order, toughness, and the exact subtour optimum `n + 1/2`. -/
theorem paper_split {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Fintype.card (ChvatalSplitVert ℓ) = 5 * ℓ + 2 ∧
    ¬(ChvatalSplit ℓ).IsHamiltonian ∧
    IsTough (ChvatalSplit ℓ) ((3 * (ℓ : ℚ)) / (2 * (ℓ : ℚ) + 1)) ∧
    (∀ t : ℚ, IsTough (ChvatalSplit ℓ) t → t ≤ (3 * (ℓ : ℚ)) / (2 * (ℓ : ℚ) + 1)) ∧
    (∃ f, IsBoundedSEP (ChvatalSplit ℓ) f ∧
      totalWeight (ChvatalSplit ℓ) f = (5 * (ℓ : ℚ) + 2) + 1 / 2) ∧
    (∀ f, IsUnboundedSEP (ChvatalSplit ℓ) f →
      (5 * (ℓ : ℚ) + 2) + 1 / 2 ≤ totalWeight (ChvatalSplit ℓ) f) ∧
    (¬∃ f, IsSEPPolytope (ChvatalSplit ℓ) f) := by
  have h := theorem3_2_chvatalSplit_sep_opt hℓ
  have he : (10 * (ℓ : ℚ) + 5) / 2 = (5 * (ℓ : ℚ) + 2) + 1 / 2 := by ring
  rw [he] at h
  exact h

/-- The Petersen graph: non-Hamiltonian, toughness exactly `4/3`, fractionally Hamiltonian. -/
theorem paper_petersen : ¬petersenGraph.IsHamiltonian ∧ IsTough petersenGraph (4 / 3) ∧
    (∀ t : ℚ, IsTough petersenGraph t → t ≤ 4 / 3) ∧
    ∃ f : Sym2 (Fin 10) → ℚ, IsSEPPolytope petersenGraph f :=
  ⟨petersen_not_isHamiltonian, petersen_isTough_four_thirds,
    fun _ h => petersen_toughness_le_four_thirds h, petersenPrimal, petersen_sep_feasible⟩

/-! ### Sanity values -/

theorem sanity_gadgetL_edges : bbvGadgetL.edgeFinset.card = 12 := by decide

theorem sanity_gadgetM_edges : bbvGadgetM.edgeFinset.card = 12 := by decide

theorem sanity_leafCount : leafCount extremalLeafNeckTree = 4 := by decide

theorem sanity_branchCount : branchCount extremalLeafNeckTree = 2 := by decide

end ChvatalToughness
