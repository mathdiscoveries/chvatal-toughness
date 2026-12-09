/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChvatalToughness.Basic
public import ChvatalToughness.BBVRigidity

import Mathlib.Tactic

/-!
# Prong 3.1: Exact `iff` Chordal BBV `SEP` Phase Transition (`Theorem 3.1`)

This module formalizes **Theorem 3.1** of the project's first research report:

1. **Chordal BBV Graph Family `ChordalBBV ℓ m` ($G(M, 0, 1, \ell, m)$):**
   Explicit Mathlib `SimpleGraph` on `Fin ℓ ⊕ (Fin m × Fin 7)` (`n = ℓ + 7*m`), proved
   unconditionally non-Hamiltonian for all `ℓ ≥ 1, m ≥ 2*ℓ + 1`.
2. **Necessity via 12-Set Laminar Dual (`m ≥ 4*ℓ + 1`):**
   Constructs the explicit 12-set-per-copy laminar dual certificate `chordalBBVDualCert` with
   zero upper-bound multipliers (`z_e = 0`), proving unconditionally that every unbounded `SEP`
   solution satisfies `29 * m / 4 ≤ totalWeight (ChordalBBV ℓ m) f`, and hence no fractional
   Hamiltonian vector exists whenever `m ≥ 4 * ℓ + 1` (`29 * m / 4 > ℓ + 7 * m`).
3. **Sufficiency via Explicit Primal Construction (`2*ℓ + 1 ≤ m ≤ 4*ℓ`):**
   Constructs the explicit convex-combination edge weighting `chordalBBVPrimal ℓ m` with
   parameter `θ = 4*ℓ / m - 1 ∈ [0, 1)`, proving unconditionally `0 ≤ f ≤ 1`, `fracDeg = 2`
   at every vertex, and `2 ≤ cutWeight` for every proper nonempty cut `U ⊂ V`.
4. **Sharp `iff` Phase Transition (`theorem3_1_chordal_bbv_sep_iff`):**
   Combines both directions into the exact equivalence
   `(∃ f, IsSEPPolytope (ChordalBBV ℓ m) f) ↔ m ≤ 4 * ℓ` for all `ℓ ≥ 1, m ≥ 2 * ℓ + 1`,
   together with concrete instances at `(2, 5)`, `(1, 5)`, `(2, 9)`.
5. **General BBV Family `bbvLGraph ℓ m` (`theorem3_1_bbvLGraph_sep_feasible`):**
   Proves unconditionally that `bbvLGraph ℓ m` is fractionally Hamiltonian (`∃ f, IsSEPPolytope`)
   for ALL `ℓ ≥ 1` and `m ≥ 2 * ℓ + 1` (contrasting with the chordal phase transition).
-/

@[expose] public section

namespace ChvatalToughness

/-! ## Symmetric-Weight `fracDeg` and `cutWeight` Decomposition Lemmas -/

section Sym2WeightHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lift a symmetric function `w : V → V → ℚ` to `Sym2 V → ℚ`. -/
def sym2Weight (w : V → V → ℚ) (hw : ∀ u v, w u v = w v u) : Sym2 V → ℚ :=
  Sym2.lift ⟨w, hw⟩

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem sym2Weight_mk (w : V → V → ℚ) (hw : ∀ u v, w u v = w v u) (u v : V) :
    sym2Weight w hw s(u, v) = w u v := rfl

omit [DecidableEq V] in
/-- When `w` vanishes on non-edges of `G`, `fracDeg G (sym2Weight w hw) v` is the ordinary sum
`∑ u : V, w v u`. -/
theorem fracDeg_sym2Weight {G : SimpleGraph V} [DecidableRel G.Adj]
    (w : V → V → ℚ) (hw : ∀ u v, w u v = w v u)
    (hsupp : ∀ u v, ¬G.Adj u v → w u v = 0) (v : V) :
    fracDeg G (sym2Weight w hw) v = ∑ u : V, w v u := by
  unfold fracDeg
  have h1 : ∑ e ∈ G.incidenceFinset v, sym2Weight w hw e =
      ∑ u ∈ G.neighborFinset v, w v u := by
    symm
    refine Finset.sum_nbij (fun u => s(v, u)) ?_ ?_ ?_ ?_
    · intro u hu
      have hadj : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
      exact SimpleGraph.mem_incidenceFinset.mpr ⟨hadj, Sym2.mem_mk_left v u⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have hne₁ : v ≠ u₁ := G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v u₁).mp hu₁)
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact (hne₁ h.symm).elim
    · intro e he
      rw [Finset.mem_coe, SimpleGraph.mem_incidenceFinset] at he
      rcases he with ⟨he_edge, hv_mem⟩
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
        · exact ⟨b, (SimpleGraph.mem_neighborFinset G v b).mpr he_edge, rfl⟩
        · exact ⟨a, (SimpleGraph.mem_neighborFinset G v a).mpr he_edge.symm, Sym2.eq_swap⟩
    · intro u _; rfl
  rw [h1]
  rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset v))]
  intro u _ hu
  exact hsupp v u (fun hadj => hu ((SimpleGraph.mem_neighborFinset G v u).mpr hadj))

/-- When `w` vanishes on non-edges of `G`, `cutWeight G (sym2Weight w hw) U` equals the ordered
double sum `∑ u : V, ∑ v : V, if u ∈ U ∧ v ∉ U then w u v else 0`. -/
theorem cutWeight_sym2Weight {G : SimpleGraph V} [DecidableRel G.Adj]
    (w : V → V → ℚ) (hw : ∀ u v, w u v = w v u)
    (hsupp : ∀ u v, ¬G.Adj u v → w u v = 0) (U : Finset V) :
    cutWeight G (sym2Weight w hw) U =
      ∑ u : V, ∑ v : V, if u ∈ U ∧ v ∉ U then w u v else 0 := by
  unfold cutWeight
  let P : Finset (V × V) := (U ×ˢ Uᶜ).filter (fun p => G.Adj p.1 p.2)
  have h1 : ∑ e ∈ G.edgeFinset.filter (fun e => crosses U e = true), sym2Weight w hw e =
      ∑ p ∈ P, w p.1 p.2 := by
    symm
    refine Finset.sum_nbij (fun p : V × V => s(p.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, crosses_mk, hp.1.1, hp.1.2,
        decide_true, decide_false]
      exact ⟨hp.2, rfl⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exact absurd (h1 ▸ hp₁.1.1) hp₂.1.2
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      rcases he with ⟨he_edge, hcr⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [crosses_mk] at hcr
        by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
        · simp [ha, hb] at hcr
        · refine ⟨(a, b), ?_, rfl⟩
          simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
          exact ⟨⟨ha, hb⟩, he_edge⟩
        · refine ⟨(b, a), ?_, Sym2.eq_swap⟩
          simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
          exact ⟨⟨hb, ha⟩, he_edge.symm⟩
        · simp [ha, hb] at hcr
    · intro p _; rfl
  rw [h1]
  have h2 : ∑ p ∈ P, w p.1 p.2 =
      ∑ p : V × V, if p.1 ∈ U ∧ p.2 ∉ U then w p.1 p.2 else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ P)]
    · refine Finset.sum_congr rfl fun p hp => ?_
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
      simp [hp.1.1, hp.1.2]
    · intro p _ hp
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
      split_ifs with h
      · exact hsupp p.1 p.2 (fun hadj => hp ⟨h, hadj⟩)
      · rfl
  rw [h2, Fintype.sum_prod_type]

end Sym2WeightHelpers

/-! ## Chordal BBV Family `ChordalBBV ℓ m` ($G(M, 0, 1, \ell, m)$) -/

section ChordalBBVGraph

/-- Vertex type of the chordal BBV family $G(M, 0, 1, \ell, m)$: apex clique `Fin ℓ` plus
`m` disjoint copies of BBV's 7-vertex chordal gadget `bbvGadgetM`. -/
abbrev ChordalBBVVert (ℓ m : ℕ) : Type := Fin ℓ ⊕ (Fin m × Fin 7)

theorem card_chordalBBVVert (ℓ m : ℕ) : Fintype.card (ChordalBBVVert ℓ m) = ℓ + 7 * m := by
  simp [ChordalBBVVert, Fintype.card_sum, Fintype.card_prod, mul_comm]

/-- Adjacency predicate for the chordal BBV graph $G(M, 0, 1, \ell, m)$. -/
def chordalBBVAdj (ℓ m : ℕ) : ChordalBBVVert ℓ m → ChordalBBVVert ℓ m → Prop
  | .inl k₁, .inl k₂ => k₁ ≠ k₂
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr (i, u), .inr (j, v) =>
      if i = j then
        bbvGadgetM.Adj u v
      else
        (u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1)

/-- Symmetry of `chordalBBVAdj ℓ m` (the `symm` field of `ChordalBBV`). -/
theorem chordalBBV_symm (ℓ m : ℕ) : Std.Symm (chordalBBVAdj ℓ m) :=
  ⟨fun x y h => by
    cases x with
    | inl k₁ =>
      cases y with
      | inl k₂ => exact Ne.symm h
      | inr _ => trivial
    | inr p₁ =>
      cases y with
      | inl _ => trivial
      | inr p₂ =>
        rcases p₁ with ⟨i, u⟩; rcases p₂ with ⟨j, v⟩
        dsimp only [chordalBBVAdj] at h ⊢
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte] at h ⊢; exact h.symm
        · have hji : j ≠ i := Ne.symm hij
          simp only [hij, hji, ↓reduceIte] at h ⊢
          exact ⟨h.2, h.1⟩⟩

/-- Irreflexivity of `chordalBBVAdj ℓ m` (the `loopless` field of `ChordalBBV`). -/
theorem chordalBBV_irrefl (ℓ m : ℕ) : Std.Irrefl (chordalBBVAdj ℓ m) :=
  ⟨fun x h => by
    cases x with
    | inl k => exact h rfl
    | inr p =>
      rcases p with ⟨i, u⟩
      simp only [chordalBBVAdj, ↓reduceIte] at h
      exact bbvGadgetM.loopless.irrefl u h⟩

/-- The chordal BBV graph $G(M, 0, 1, \ell, m)$ as a Mathlib `SimpleGraph`. -/
def ChordalBBV (ℓ m : ℕ) : SimpleGraph (ChordalBBVVert ℓ m) where
  Adj := chordalBBVAdj ℓ m
  symm := chordalBBV_symm ℓ m
  loopless := chordalBBV_irrefl ℓ m

instance instDecidableRelChordalBBV (ℓ m : ℕ) : DecidableRel (ChordalBBV ℓ m).Adj := fun x y => by
  cases x with
  | inl k₁ =>
    cases y with
    | inl k₂ => exact inferInstanceAs (Decidable (k₁ ≠ k₂))
    | inr _ => exact isTrue trivial
  | inr p₁ =>
    cases y with
    | inl _ => exact isTrue trivial
    | inr p₂ =>
      dsimp only [ChordalBBV, chordalBBVAdj]
      infer_instance

/-- Every chordal BBV graph `ChordalBBV ℓ m` with `ℓ ≥ 1` and `m ≥ 2*ℓ + 1` is non-Hamiltonian,
certified directly via the generalized BBV non-Hamiltonicity theorem `genBBV_not_isHamiltonian`. -/
theorem chordalBBV_not_isHamiltonian {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 2 * ℓ + 1 ≤ m) :
    ¬(ChordalBBV ℓ m).IsHamiltonian := by
  let wSize : Fin m → ℕ := fun _ => 5
  let portU : Fin m → Fin (2 * m) := fun i => ⟨2 * i.1, by omega⟩
  let portV : Fin m → Fin (2 * m) := fun i => ⟨2 * i.1 + 1, by omega⟩
  let toGen : ChordalBBVVert ℓ m → GenBBVVert ℓ (2 * m) m wSize := fun x =>
    match x with
    | .inl k => .inl k
    | .inr (i, v) =>
      if h0 : v.1 = 0 then .inr (.inl (portU i))
      else if h1 : v.1 = 1 then .inr (.inl (portV i))
      else .inr (.inr ⟨i, ⟨v.1 - 2, by dsimp only [wSize]; omega⟩⟩)
  let fromGen : GenBBVVert ℓ (2 * m) m wSize → ChordalBBVVert ℓ m := fun y =>
    match y with
    | .inl k => .inl k
    | .inr (.inl c) => .inr (⟨c.1 / 2, by omega⟩, if c.1 % 2 = 0 then 0 else 1)
    | .inr (.inr ⟨i, w⟩) => .inr (i, ⟨w.1 + 2, by have := w.isLt; dsimp only [wSize] at this; omega⟩)
  let eqv : ChordalBBVVert ℓ m ≃ GenBBVVert ℓ (2 * m) m wSize :=
    { toFun := toGen
      invFun := fromGen
      left_inv := fun x => by
        cases x with
        | inl k => rfl
        | inr p =>
          rcases p with ⟨i, v⟩
          dsimp only [toGen, fromGen]
          split_ifs with h0 h1
          · simp only [Sum.inr.injEq, Prod.mk.injEq, portU]
            refine ⟨Fin.ext (by dsimp; omega), Fin.ext (by simp [Nat.mul_mod_right]; omega)⟩
          · simp only [Sum.inr.injEq, Prod.mk.injEq, portV]
            refine ⟨Fin.ext (by dsimp; omega), Fin.ext (by
              have : (2 * i.1 + 1) % 2 = 1 := by omega
              simp [this]; omega)⟩
          · simp only [Sum.inr.injEq, Prod.mk.injEq]
            exact ⟨trivial, Fin.ext (by dsimp; omega)⟩
      right_inv := fun y => by
        rcases y with k | (c | ⟨i, w⟩)
        · rfl
        · dsimp only [fromGen, toGen]
          by_cases hev : c.1 % 2 = 0
          · simp only [hev, ↓reduceIte, Fin.val_zero, ↓reduceDIte]
            exact congrArg (fun x => Sum.inr (Sum.inl x)) (Fin.ext (by dsimp [portU]; omega))
          · simp only [hev, ↓reduceIte, Fin.val_one, one_ne_zero, ↓reduceDIte]
            exact congrArg (fun x => Sum.inr (Sum.inl x)) (Fin.ext (by dsimp [portV]; omega))
        · dsimp only [fromGen, toGen]
          have h0 : w.1 + 2 ≠ 0 := by omega
          have h1 : w.1 + 2 ≠ 1 := by omega
          simp only [h0, h1, ↓reduceDIte]
          exact congrArg (fun z : Fin (wSize i) =>
            (Sum.inr (Sum.inr (Sigma.mk i z)) : GenBBVVert ℓ (2 * m) m wSize))
            (Fin.ext (by dsimp; omega)) }
  let Ggen : SimpleGraph (GenBBVVert ℓ (2 * m) m wSize) := (ChordalBBV ℓ m).map eqv.toEmbedding
  let iso : ChordalBBV ℓ m ≃g Ggen := SimpleGraph.Iso.map eqv (ChordalBBV ℓ m)
  have hgen : IsGenBBVGraph Ggen portU portV := by
    refine ⟨hℓ, by omega, hm, fun _ => by decide, fun i h => by
      have := congrArg Fin.val h; simp [portU, portV] at this, ?_, ?_, ?_⟩
    · intro i j a b hij hadj
      have hpre := iso.symm.map_rel_iff.mpr hadj
      change (ChordalBBV ℓ m).Adj (fromGen (.inr (.inr ⟨i, a⟩))) (fromGen (.inr (.inr ⟨j, b⟩))) at hpre
      simp only [fromGen, ChordalBBV, chordalBBVAdj, hij, ↓reduceIte] at hpre
      rcases hpre with ⟨h1 | h1, _⟩
      · have := congrArg Fin.val h1; simp at this
      · have := congrArg Fin.val h1; simp at this
    · intro i a x hadj
      have hpre := iso.symm.map_rel_iff.mpr hadj
      change (ChordalBBV ℓ m).Adj (fromGen (.inr (.inr ⟨i, a⟩))) (fromGen (.inr (.inl x))) at hpre
      simp only [fromGen, ChordalBBV, chordalBBVAdj] at hpre
      by_cases heq : i = ⟨x.1 / 2, by omega⟩
      · by_cases hmod : x.1 % 2 = 0
        · left; ext; simp [portU]; have := congrArg Fin.val heq; simp at this; omega
        · right; ext; simp [portV]; have := congrArg Fin.val heq; simp at this; omega
      · simp only [heq, ↓reduceIte] at hpre
        rcases hpre with ⟨h1 | h1, _⟩
        · have := congrArg Fin.val h1; simp at this
        · have := congrArg Fin.val h1; simp at this
    · intro i hp
      let eM : LocalGadgetVert (wSize i) ≃ Fin 7 :=
        { toFun := fun z => match z with
            | .inl false => 0
            | .inl true => 1
            | .inr w => ⟨w.1 + 2, by have := w.isLt; dsimp only [wSize] at this; omega⟩
          invFun := fun v =>
            if h0 : v.1 = 0 then .inl false
            else if h1 : v.1 = 1 then .inl true
            else .inr ⟨v.1 - 2, by dsimp only [wSize]; omega⟩
          left_inv := fun z => by
            rcases z with (b | w)
            · cases b <;> rfl
            · have h1 : w.1 + 2 ≠ 1 := by omega
              simp [h1]
          right_inv := fun v => by
            dsimp only
            split_ifs with h0 h1
            · ext; exact h0.symm
            · ext; exact h1.symm
            · ext; dsimp; omega }
      have hloc_from : ∀ z : LocalGadgetVert (wSize i),
          fromGen (localToGen (ℓ := ℓ) portU portV i z) = .inr (i, eM z) := by
        intro z
        rcases z with (b | w)
        · cases b
          · dsimp only [localToGen, fromGen, eM, portU]
            simp only [Sum.inr.injEq, Prod.mk.injEq]
            exact ⟨Fin.ext (by dsimp; omega), by simp [Nat.mul_mod_right]⟩
          · dsimp only [localToGen, fromGen, eM, portV]
            simp only [Sum.inr.injEq, Prod.mk.injEq]
            have hmod : (2 * i.1 + 1) % 2 = 1 := by omega
            exact ⟨Fin.ext (by dsimp; omega), by simp [hmod]⟩
        · rfl
      let homM : localGadgetGraph Ggen portU portV i →g bbvGadgetM :=
        { toFun := eM
          map_rel' := fun {x y} hadj => by
            cases x with
            | inl bx =>
              cases y with
              | inl by_ => exact hadj.elim
              | inr wy =>
                have h1 : Ggen.Adj (localToGen portU portV i (.inl bx))
                    (localToGen portU portV i (.inr wy)) := hadj
                have h2 := iso.symm.map_rel_iff.mpr h1
                change (ChordalBBV ℓ m).Adj (fromGen (localToGen portU portV i (.inl bx)))
                  (fromGen (localToGen portU portV i (.inr wy))) at h2
                rw [hloc_from, hloc_from] at h2
                simpa [ChordalBBV, chordalBBVAdj] using h2
            | inr wx =>
              cases y with
              | inl by_ =>
                have h1 : Ggen.Adj (localToGen portU portV i (.inr wx))
                    (localToGen portU portV i (.inl by_)) := hadj
                have h2 := iso.symm.map_rel_iff.mpr h1
                change (ChordalBBV ℓ m).Adj (fromGen (localToGen portU portV i (.inr wx)))
                  (fromGen (localToGen portU portV i (.inl by_))) at h2
                rw [hloc_from, hloc_from] at h2
                simpa [ChordalBBV, chordalBBVAdj] using h2
              | inr wy =>
                have h1 : Ggen.Adj (localToGen portU portV i (.inr wx))
                    (localToGen portU portV i (.inr wy)) := hadj
                have h2 := iso.symm.map_rel_iff.mpr h1
                change (ChordalBBV ℓ m).Adj (fromGen (localToGen portU portV i (.inr wx)))
                  (fromGen (localToGen portU portV i (.inr wy))) at h2
                rw [hloc_from, hloc_from] at h2
                simpa [ChordalBBV, chordalBBVAdj] using h2 }
      rcases hp with ⟨p, hpH⟩
      exact bbvGadgetM_no_ham_path ⟨p.map homM, hpH.map eM.bijective⟩
  intro hH
  apply genBBV_not_isHamiltonian hgen
  intro hcard1
  have hcard1' : Fintype.card (ChordalBBVVert ℓ m) ≠ 1 := by
    rw [Fintype.card_congr eqv]; exact hcard1
  obtain ⟨a, p, hp⟩ := hH hcard1'
  exact ⟨iso a, p.map iso.toHom, hp.map iso.bijective⟩

end ChordalBBVGraph

/-! ## Necessity (`m ≥ 4*ℓ + 1`): Explicit 12-Set Laminar Dual Certificate -/

section ChordalBBVDual

/-- The 12 local subsets of `Fin 7` forming the laminar dual family on each copy `M_i`. -/
def chordalDualLocalSet : Fin 12 → Finset (Fin 7)
  | 0 => {0}
  | 1 => {1}
  | 2 => {2}
  | 3 => {3}
  | 4 => {4}
  | 5 => {5}
  | 6 => {6}
  | 7 => {2, 5}
  | 8 => {3, 6}
  | 9 => {3, 4, 6}
  | 10 => {1, 2, 3, 4, 5, 6}
  | 11 => {0, 1, 2, 3, 4, 5, 6}

/-- Dual multiplier `y_F` (scaled by `8` as `ℕ` for pure-kernel verification, then divided by `8`). -/
def chordalDualWeightNum : Fin 12 → ℕ
  | 0 => 3
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 3
  | 5 => 5
  | 6 => 4
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1

/-- Rational dual multiplier `y_F ∈ {1/8, 1/4, 3/8, 1/2, 5/8}`. -/
def chordalDualWeight (k : Fin 12) : ℚ := (chordalDualWeightNum k : ℚ) / 8

private theorem chordalDualLocalSet_nonempty (k : Fin 12) :
    (chordalDualLocalSet k).Nonempty := by
  revert k; decide

private theorem chordalDualWeightNum_sum :
    (∑ k : Fin 12, chordalDualWeightNum k) = 29 := by
  decide

private theorem chordalDual_intra_load_le_8 :
    ∀ u v : Fin 7, bbvGadgetM.Adj u v →
      (∑ k : Fin 12,
        if (decide (u ∈ chordalDualLocalSet k) != decide (v ∈ chordalDualLocalSet k)) = true
        then chordalDualWeightNum k else 0) ≤ 8 := by
  decide

private theorem chordalDual_apex_load_le_8 :
    ∀ v : Fin 7,
      (∑ k : Fin 12, if v ∈ chordalDualLocalSet k then chordalDualWeightNum k else 0) ≤ 8 := by
  decide

private theorem chordalDual_port_load_le_4 :
    ∀ v : Fin 7, (v = 0 ∨ v = 1) →
      (∑ k : Fin 12, if v ∈ chordalDualLocalSet k then chordalDualWeightNum k else 0) ≤ 4 := by
  decide

/-- Explicit 12-set-per-copy laminar dual certificate for `ChordalBBV ℓ m` (`ℓ ≥ 1, m ≥ 1`) with
zero upper-bound multipliers (`z_e = 0`). -/
def chordalBBVDualCert {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) : SEPDualCert (ChordalBBV ℓ m) where
  Idx := Fin m × Fin 12
  sets := fun p => (chordalDualLocalSet p.2).image (fun v => (.inr (p.1, v) : ChordalBBVVert ℓ m))
  weights := fun p => chordalDualWeight p.2
  nonempty := fun p => by exact (chordalDualLocalSet_nonempty p.2).image _
  ne_univ := fun p h => by
    have hmem : (.inl ⟨0, by omega⟩ : ChordalBBVVert ℓ m) ∈
        (chordalDualLocalSet p.2).image (fun v => (.inr (p.1, v) : ChordalBBVVert ℓ m)) := by
      rw [h]; exact Finset.mem_univ _
    rcases Finset.mem_image.mp hmem with ⟨_, _, hEq⟩
    cases hEq
  nonneg := fun p => by
    unfold chordalDualWeight
    positivity
  edge_load_le_one := fun e he => by
    have he_set : e ∈ (ChordalBBV ℓ m).edgeSet := SimpleGraph.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : (ChordalBBV ℓ m).Adj x y := he_set
      have hmem_iff : ∀ (i : Fin m) (k : Fin 12) (z : ChordalBBVVert ℓ m),
          z ∈ (chordalDualLocalSet k).image (fun v => (.inr (i, v) : ChordalBBVVert ℓ m)) ↔
          ∃ v : Fin 7, z = .inr (i, v) ∧ v ∈ chordalDualLocalSet k := by
        intro i k z
        simp only [Finset.mem_image]
        exact ⟨fun ⟨v, hv, hEq⟩ => ⟨v, hEq.symm, hv⟩, fun ⟨v, hEq, hv⟩ => ⟨v, hv, hEq.symm⟩⟩
      rw [Fintype.sum_prod_type]
      cases x with
      | inl kx =>
        cases y with
        | inl ky =>
          have h0 : ∀ (i : Fin m) (k : Fin 12),
              crosses ((chordalDualLocalSet k).image (fun v => (.inr (i, v) : ChordalBBVVert ℓ m)))
                s(.inl kx, .inl ky) = false := by
            intro i k
            simp [crosses_mk]
          simp [h0]
        | inr py =>
          rcases py with ⟨j, v⟩
          have hterm : ∀ i : Fin m,
              (∑ k : Fin 12,
                if crosses ((chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)))
                    s(.inl kx, .inr (j, v)) = true
                then chordalDualWeight k else 0) =
              if i = j then
                ((∑ k : Fin 12, if v ∈ chordalDualLocalSet k then chordalDualWeightNum k else 0 : ℕ) : ℚ) / 8
              else 0 := by
            intro i
            by_cases hij : i = j
            · subst hij
              simp only [↓reduceIte, Nat.cast_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hnot : (.inl kx : ChordalBBVVert ℓ m) ∉
                  (chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)) := by
                simp
              have hmemv : (.inr (i, v) : ChordalBBVVert ℓ m) ∈
                  (chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)) ↔
                  v ∈ chordalDualLocalSet k := by
                rw [hmem_iff]; simp
              simp only [crosses_mk, hnot, decide_false, hmemv]
              by_cases hv : v ∈ chordalDualLocalSet k <;> simp [hv, chordalDualWeight]
            · simp only [hij, ↓reduceIte]
              refine Finset.sum_eq_zero fun k _ => ?_
              have hnot1 : (.inl kx : ChordalBBVVert ℓ m) ∉
                  (chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)) := by
                simp
              have hnot2 : (.inr (j, v) : ChordalBBVVert ℓ m) ∉
                  (chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)) := by
                rw [hmem_iff]; rintro ⟨_, hEq, _⟩
                simp only [Sum.inr.injEq, Prod.mk.injEq] at hEq
                exact hij hEq.1.symm
              simp [crosses_mk, hnot1, hnot2]
          simp_rw [hterm]
          rw [Finset.sum_ite_eq' Finset.univ j]
          simp only [Finset.mem_univ, ↓reduceIte]
          have hle8 : (∑ k : Fin 12, if v ∈ chordalDualLocalSet k then chordalDualWeightNum k else 0) ≤ 8 :=
            chordalDual_apex_load_le_8 v
          have hq : ((∑ k : Fin 12, if v ∈ chordalDualLocalSet k then chordalDualWeightNum k else 0 : ℕ) : ℚ) ≤ 8 := by
            exact_mod_cast hle8
          linarith
      | inr px =>
        rcases px with ⟨i₀, u⟩
        cases y with
        | inl ky =>
          have hterm : ∀ i : Fin m,
              (∑ k : Fin 12,
                if crosses ((chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)))
                    s(.inr (i₀, u), .inl ky) = true
                then chordalDualWeight k else 0) =
              if i = i₀ then
                ((∑ k : Fin 12, if u ∈ chordalDualLocalSet k then chordalDualWeightNum k else 0 : ℕ) : ℚ) / 8
              else 0 := by
            intro i
            by_cases hij : i = i₀
            · subst hij
              simp only [↓reduceIte, Nat.cast_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hnot : (.inl ky : ChordalBBVVert ℓ m) ∉
                  (chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)) := by
                simp
              have hmemu : (.inr (i, u) : ChordalBBVVert ℓ m) ∈
                  (chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)) ↔
                  u ∈ chordalDualLocalSet k := by
                rw [hmem_iff]; simp
              simp only [crosses_mk, hnot, decide_false, hmemu]
              by_cases hu : u ∈ chordalDualLocalSet k <;> simp [hu, chordalDualWeight]
            · simp only [hij, ↓reduceIte]
              refine Finset.sum_eq_zero fun k _ => ?_
              have hnot1 : (.inl ky : ChordalBBVVert ℓ m) ∉
                  (chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)) := by
                simp
              have hnot2 : (.inr (i₀, u) : ChordalBBVVert ℓ m) ∉
                  (chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)) := by
                rw [hmem_iff]; rintro ⟨_, hEq, _⟩
                simp only [Sum.inr.injEq, Prod.mk.injEq] at hEq
                exact hij hEq.1.symm
              simp [crosses_mk, hnot1, hnot2]
          simp_rw [hterm]
          rw [Finset.sum_ite_eq' Finset.univ i₀]
          simp only [Finset.mem_univ, ↓reduceIte]
          have hle8 : (∑ k : Fin 12, if u ∈ chordalDualLocalSet k then chordalDualWeightNum k else 0) ≤ 8 :=
            chordalDual_apex_load_le_8 u
          have hq : ((∑ k : Fin 12, if u ∈ chordalDualLocalSet k then chordalDualWeightNum k else 0 : ℕ) : ℚ) ≤ 8 := by
            exact_mod_cast hle8
          linarith
        | inr py =>
          rcases py with ⟨j₀, v⟩
          by_cases hij₀ : i₀ = j₀
          · subst hij₀
            have hadjM : bbvGadgetM.Adj u v := by
              simpa [ChordalBBV, chordalBBVAdj] using hadj
            have hterm : ∀ i : Fin m,
                (∑ k : Fin 12,
                  if crosses ((chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)))
                      s(.inr (i₀, u), .inr (i₀, v)) = true
                  then chordalDualWeight k else 0) =
                if i = i₀ then
                  ((∑ k : Fin 12,
                    if (decide (u ∈ chordalDualLocalSet k) != decide (v ∈ chordalDualLocalSet k)) = true
                    then chordalDualWeightNum k else 0 : ℕ) : ℚ) / 8
                else 0 := by
              intro i
              by_cases hi : i = i₀
              · subst hi
                simp only [↓reduceIte, Nat.cast_sum, Finset.sum_div]
                refine Finset.sum_congr rfl fun k _ => ?_
                have hmemu : (.inr (i, u) : ChordalBBVVert ℓ m) ∈
                    (chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)) ↔
                    u ∈ chordalDualLocalSet k := by rw [hmem_iff]; simp
                have hmemv : (.inr (i, v) : ChordalBBVVert ℓ m) ∈
                    (chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)) ↔
                    v ∈ chordalDualLocalSet k := by rw [hmem_iff]; simp
                simp only [crosses_mk, hmemu, hmemv]
                split_ifs <;> simp [chordalDualWeight]
              · simp only [hi, ↓reduceIte]
                refine Finset.sum_eq_zero fun k _ => ?_
                have hnotu : (.inr (i₀, u) : ChordalBBVVert ℓ m) ∉
                    (chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)) := by
                  rw [hmem_iff]; rintro ⟨_, hEq, _⟩
                  simp only [Sum.inr.injEq, Prod.mk.injEq] at hEq
                  exact hi hEq.1.symm
                have hnotv : (.inr (i₀, v) : ChordalBBVVert ℓ m) ∉
                    (chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)) := by
                  rw [hmem_iff]; rintro ⟨_, hEq, _⟩
                  simp only [Sum.inr.injEq, Prod.mk.injEq] at hEq
                  exact hi hEq.1.symm
                simp [crosses_mk, hnotu, hnotv]
            simp_rw [hterm]
            rw [Finset.sum_ite_eq' Finset.univ i₀]
            simp only [Finset.mem_univ, ↓reduceIte]
            have hle8 := chordalDual_intra_load_le_8 u v hadjM
            have hq : ((∑ k : Fin 12,
                if (decide (u ∈ chordalDualLocalSet k) != decide (v ∈ chordalDualLocalSet k)) = true
                then chordalDualWeightNum k else 0 : ℕ) : ℚ) ≤ 8 := by exact_mod_cast hle8
            linarith
          · have hports : (u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1) := by
              simpa [ChordalBBV, chordalBBVAdj, hij₀] using hadj
            have hterm : ∀ i : Fin m,
                (∑ k : Fin 12,
                  if crosses ((chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)))
                      s(.inr (i₀, u), .inr (j₀, v)) = true
                  then chordalDualWeight k else 0) =
                (if i = i₀ then
                  ((∑ k : Fin 12, if u ∈ chordalDualLocalSet k then chordalDualWeightNum k else 0 : ℕ) : ℚ) / 8
                else 0) +
                (if i = j₀ then
                  ((∑ k : Fin 12, if v ∈ chordalDualLocalSet k then chordalDualWeightNum k else 0 : ℕ) : ℚ) / 8
                else 0) := by
              intro i
              by_cases hi1 : i = i₀
              · subst hi1
                simp only [↓reduceIte, hij₀, add_zero, Nat.cast_sum, Finset.sum_div]
                refine Finset.sum_congr rfl fun k _ => ?_
                have hmemu : (.inr (i, u) : ChordalBBVVert ℓ m) ∈
                    (chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)) ↔
                    u ∈ chordalDualLocalSet k := by rw [hmem_iff]; simp
                have hnotv : (.inr (j₀, v) : ChordalBBVVert ℓ m) ∉
                    (chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)) := by
                  rw [hmem_iff]; rintro ⟨_, hEq, _⟩
                  simp only [Sum.inr.injEq, Prod.mk.injEq] at hEq
                  exact hij₀ hEq.1.symm
                simp only [crosses_mk, hmemu, hnotv, decide_false]
                by_cases hu : u ∈ chordalDualLocalSet k <;> simp [hu, chordalDualWeight]
              · by_cases hi2 : i = j₀
                · subst hi2
                  simp only [hi1, ↓reduceIte, zero_add, Nat.cast_sum, Finset.sum_div]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  have hnotu : (.inr (i₀, u) : ChordalBBVVert ℓ m) ∉
                      (chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)) := by
                    rw [hmem_iff]; rintro ⟨_, hEq, _⟩
                    simp only [Sum.inr.injEq, Prod.mk.injEq] at hEq
                    exact hi1 hEq.1.symm
                  have hmemv : (.inr (i, v) : ChordalBBVVert ℓ m) ∈
                      (chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)) ↔
                      v ∈ chordalDualLocalSet k := by rw [hmem_iff]; simp
                  simp only [crosses_mk, hnotu, decide_false, hmemv]
                  by_cases hv : v ∈ chordalDualLocalSet k <;> simp [hv, chordalDualWeight]
                · simp only [hi1, hi2, ↓reduceIte, add_zero]
                  refine Finset.sum_eq_zero fun k _ => ?_
                  have hnotu : (.inr (i₀, u) : ChordalBBVVert ℓ m) ∉
                      (chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)) := by
                    rw [hmem_iff]; rintro ⟨_, hEq, _⟩
                    simp only [Sum.inr.injEq, Prod.mk.injEq] at hEq
                    exact hi1 hEq.1.symm
                  have hnotv : (.inr (j₀, v) : ChordalBBVVert ℓ m) ∉
                      (chordalDualLocalSet k).image (fun w => (.inr (i, w) : ChordalBBVVert ℓ m)) := by
                    rw [hmem_iff]; rintro ⟨_, hEq, _⟩
                    simp only [Sum.inr.injEq, Prod.mk.injEq] at hEq
                    exact hi2 hEq.1.symm
                  simp [crosses_mk, hnotu, hnotv]
            simp_rw [hterm]
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀,
              Finset.sum_ite_eq' Finset.univ j₀]
            simp only [Finset.mem_univ, ↓reduceIte]
            have hle4u := chordalDual_port_load_le_4 u hports.1
            have hle4v := chordalDual_port_load_le_4 v hports.2
            have hqu : ((∑ k : Fin 12, if u ∈ chordalDualLocalSet k then chordalDualWeightNum k else 0 : ℕ) : ℚ) ≤ 4 := by
              exact_mod_cast hle4u
            have hqv : ((∑ k : Fin 12, if v ∈ chordalDualLocalSet k then chordalDualWeightNum k else 0 : ℕ) : ℚ) ≤ 4 := by
              exact_mod_cast hle4v
            linarith

/-- Exact dual objective of the 12-set laminar dual on `ChordalBBV ℓ m`: `29 * m / 4`. -/
theorem chordalBBVDualCert_dualObj {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) :
    (chordalBBVDualCert (m := m) hℓ).dualObj = 29 * (m : ℚ) / 4 := by
  unfold SEPDualCert.dualObj chordalBBVDualCert
  dsimp only
  rw [Fintype.sum_prod_type]
  have hinner : ∑ k : Fin 12, chordalDualWeight k = 29 / 8 := by
    unfold chordalDualWeight
    rw [← Finset.sum_div, ← Nat.cast_sum, chordalDualWeightNum_sum]
    norm_num
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Theorem 3.1 (Dual Lower Bound on Unbounded `SEP`)**:
For EVERY `ℓ ≥ 1, m ≥ 1` and EVERY nonnegative vector `f` satisfying all proper cut constraints
`f(∂(U)) ≥ 2` on `ChordalBBV ℓ m`, `29 * m / 4 ≤ totalWeight (ChordalBBV ℓ m) f`. -/
theorem chordalBBV_sep_dual_lower_bound {ℓ m : ℕ} (hℓ : 1 ≤ ℓ)
    {f : Sym2 (ChordalBBVVert ℓ m) → ℚ} (hf : IsUnboundedSEP (ChordalBBV ℓ m) f) :
    29 * (m : ℚ) / 4 ≤ totalWeight (ChordalBBV ℓ m) f := by
  have hwd := (chordalBBVDualCert (m := m) hℓ).weak_duality hf
  rwa [chordalBBVDualCert_dualObj hℓ] at hwd

/-- **Theorem 3.1 (Necessity Direction)**:
Whenever `ℓ ≥ 1` and `m ≥ 4 * ℓ + 1`, `ChordalBBV ℓ m` has NO fractional Hamiltonian point
(`¬∃ f, IsSEPPolytope (ChordalBBV ℓ m) f`), because `29*m/4 = (ℓ + 7*m) + (m - 4*ℓ)/4 > |V|`. -/
theorem chordalBBV_not_sep_feasible {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 4 * ℓ + 1 ≤ m) :
    ¬∃ f : Sym2 (ChordalBBVVert ℓ m) → ℚ, IsSEPPolytope (ChordalBBV ℓ m) f := by
  apply (chordalBBVDualCert (m := m) hℓ).not_sep_polytope_of_card_lt
  rw [chordalBBVDualCert_dualObj hℓ, card_chordalBBVVert]
  have hm_q : (4 : ℚ) * (ℓ : ℚ) + 1 ≤ (m : ℚ) := by exact_mod_cast hm
  push_cast
  linarith

end ChordalBBVDual

/-! ## Sufficiency (`2*ℓ + 1 ≤ m ≤ 4*ℓ`): Explicit Convex-Combination Primal -/

section ChordalBBVPrimal

/-- Bit extraction for a 7-bit subset mask `mask : Fin 128`. -/
def bit7 (mask : Fin 128) (v : Fin 7) : Bool :=
  (mask.val >>> v.val) % 2 == 1

/-- Base intra-copy weight (`θ = 0`, scaled by `2` to `ℕ`) on `bbvGadgetM`. -/
def chordalW0Num (u v : Fin 7) : ℕ :=
  let a := min u.val v.val
  let b := max u.val v.val
  if (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 4) ∨ (a = 1 ∧ b = 5) ∨ (a = 2 ∧ b = 4) then 1
  else if (a = 1 ∧ b = 6) ∨ (a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 4) ∨ (a = 3 ∧ b = 6) then 2
  else 0

/-- Extremal intra-copy weight (`θ = 1`, scaled by `2` to `ℕ`) on `bbvGadgetM`. -/
def chordalW1Num (u v : Fin 7) : ℕ :=
  let a := min u.val v.val
  let b := max u.val v.val
  if (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 4) ∨ (a = 1 ∧ b = 5) ∨ (a = 1 ∧ b = 6) ∨
     (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 6) then 1
  else if (a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 6) then 2
  else 0

private theorem chordalW0Num_symm (u v : Fin 7) : chordalW0Num u v = chordalW0Num v u := by
  revert u v; decide

private theorem chordalW1Num_symm (u v : Fin 7) : chordalW1Num u v = chordalW1Num v u := by
  revert u v; decide

private theorem chordalW0Num_supp (u v : Fin 7) (h : ¬bbvGadgetM.Adj u v) :
    chordalW0Num u v = 0 := by
  revert u v h; decide

private theorem chordalW1Num_supp (u v : Fin 7) (h : ¬bbvGadgetM.Adj u v) :
    chordalW1Num u v = 0 := by
  revert u v h; decide

private theorem chordalW0Num_le_two (u v : Fin 7) : chordalW0Num u v ≤ 2 := by
  revert u v; decide

private theorem chordalW1Num_le_two (u v : Fin 7) : chordalW1Num u v ≤ 2 := by
  revert u v; decide

/-- Corner `(θ = 0, λ = 0)` local+apex cut cost scaled by `2` on `Fin 7`. -/
def chordalCorner00 (mask : Fin 128) : ℕ :=
  (∑ u : Fin 7, ∑ v : Fin 7, if bit7 mask u && !bit7 mask v then chordalW0Num u v else 0) +
  (if bit7 mask 5 then 1 else 0)

/-- Corner `(θ = 0, λ = 1)` local+apex cut cost scaled by `2` on `Fin 7`. -/
def chordalCorner01 (mask : Fin 128) : ℕ :=
  (∑ u : Fin 7, ∑ v : Fin 7, if bit7 mask u && !bit7 mask v then chordalW0Num u v else 0) +
  (if !bit7 mask 5 then 1 else 0)

/-- Corner `(θ = 1, λ = 0)` local+apex cut cost scaled by `2` on `Fin 7`. -/
def chordalCorner10 (mask : Fin 128) : ℕ :=
  (∑ u : Fin 7, ∑ v : Fin 7, if bit7 mask u && !bit7 mask v then chordalW1Num u v else 0) +
  (if bit7 mask 5 then 1 else 0) + (if bit7 mask 3 then 1 else 0)

/-- Corner `(θ = 1, λ = 1)` local+apex cut cost scaled by `2` on `Fin 7`. -/
def chordalCorner11 (mask : Fin 128) : ℕ :=
  (∑ u : Fin 7, ∑ v : Fin 7, if bit7 mask u && !bit7 mask v then chordalW1Num u v else 0) +
  (if !bit7 mask 5 then 1 else 0) + (if !bit7 mask 3 then 1 else 0)

private theorem chordalCorners_port00_base (mask : Fin 128)
    (h0 : bit7 mask 0 = false) (h1 : bit7 mask 1 = false) :
    0 ≤ chordalCorner00 mask ∧ 1 ≤ chordalCorner01 mask ∧
    0 ≤ chordalCorner10 mask ∧ 2 ≤ chordalCorner11 mask := by
  revert mask h0 h1; decide

private theorem chordalCorners_port00_nonempty (mask : Fin 128)
    (h0 : bit7 mask 0 = false) (h1 : bit7 mask 1 = false) (hne : mask.val ≠ 0) :
    4 ≤ chordalCorner00 mask ∧ 3 ≤ chordalCorner01 mask ∧
    4 ≤ chordalCorner10 mask ∧ 4 ≤ chordalCorner11 mask := by
  revert mask h0 h1 hne; decide

private theorem chordalCorners_port11_base (mask : Fin 128)
    (h0 : bit7 mask 0 = true) (h1 : bit7 mask 1 = true) :
    1 ≤ chordalCorner00 mask ∧ 0 ≤ chordalCorner01 mask ∧
    2 ≤ chordalCorner10 mask ∧ 0 ≤ chordalCorner11 mask := by
  revert mask h0 h1; decide

private theorem chordalCorners_port11_proper (mask : Fin 128)
    (h0 : bit7 mask 0 = true) (h1 : bit7 mask 1 = true) (hpr : mask.val ≠ 127) :
    3 ≤ chordalCorner00 mask ∧ 4 ≤ chordalCorner01 mask ∧
    4 ≤ chordalCorner10 mask ∧ 4 ≤ chordalCorner11 mask := by
  revert mask h0 h1 hpr; decide

private theorem chordalCorners_port01 (mask : Fin 128)
    (h0 : bit7 mask 0 = false) (h1 : bit7 mask 1 = true) :
    3 ≤ chordalCorner00 mask ∧ 2 ≤ chordalCorner01 mask ∧
    2 ≤ chordalCorner10 mask ∧ 2 ≤ chordalCorner11 mask := by
  revert mask h0 h1; decide

private theorem chordalCorners_port10 (mask : Fin 128)
    (h0 : bit7 mask 0 = true) (h1 : bit7 mask 1 = false) :
    2 ≤ chordalCorner00 mask ∧ 3 ≤ chordalCorner01 mask ∧
    2 ≤ chordalCorner10 mask ∧ 2 ≤ chordalCorner11 mask := by
  revert mask h0 h1; decide

private theorem chordal_encode_mask (P : Fin 7 → Bool) :
    ∃ mask : Fin 128, ∀ v : Fin 7, bit7 mask v = P v := by
  let val := ∑ v : Fin 7, if P v then 2 ^ v.val else 0
  have hlt : val < 128 := by
    have hle : val ≤ ∑ v : Fin 7, 2 ^ v.val :=
      Finset.sum_le_sum fun v _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
    have hsum : (∑ v : Fin 7, 2 ^ v.val) = 127 := by decide
    omega
  refine ⟨⟨val, hlt⟩, fun v => ?_⟩
  have hbit : ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool) (v : Fin 7),
      let P' : Fin 7 → Bool := fun x => match x with
        | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6
      (((∑ x : Fin 7, if P' x then 2 ^ x.val else 0) >>> v.val) % 2 == 1) = P' v := by
    decide
  let P' : Fin 7 → Bool := fun x => match x with
    | 0 => P 0 | 1 => P 1 | 2 => P 2 | 3 => P 3 | 4 => P 4 | 5 => P 5 | 6 => P 6
  have hP' : ∀ x : Fin 7, P x = P' x := fun x => by fin_cases x <;> rfl
  dsimp only [bit7, val]
  simp_rw [hP']
  exact hbit (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) v

/-- Mixing parameter `θ = 4*ℓ / m - 1 ∈ [0, 1)` for `2*ℓ + 1 ≤ m ≤ 4*ℓ`. -/
def chordalTheta (ℓ m : ℕ) : ℚ := 4 * (ℓ : ℚ) / (m : ℚ) - 1

/-- Symmetric primal edge weight `w : ChordalBBVVert ℓ m → ChordalBBVVert ℓ m → ℚ` for
`ChordalBBV ℓ m` (`2*ℓ + 1 ≤ m ≤ 4*ℓ`). -/
def chordalBBVPrimalW (ℓ m : ℕ) : ChordalBBVVert ℓ m → ChordalBBVVert ℓ m → ℚ
  | .inl _, .inl _ => 0
  | .inl _, .inr (_, v) =>
      if v = 5 then 1 / (2 * (ℓ : ℚ))
      else if v = 3 then chordalTheta ℓ m / (2 * (ℓ : ℚ))
      else 0
  | .inr (_, u), .inl _ =>
      if u = 5 then 1 / (2 * (ℓ : ℚ))
      else if u = 3 then chordalTheta ℓ m / (2 * (ℓ : ℚ))
      else 0
  | .inr (i, u), .inr (j, v) =>
      if i = j then
        ((1 - chordalTheta ℓ m) * (chordalW0Num u v : ℚ) +
          chordalTheta ℓ m * (chordalW1Num u v : ℚ)) / 2
      else if u = 0 ∧ v = 0 then (1 - chordalTheta ℓ m) / (2 * ((m : ℚ) - 1))
      else if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then (1 + chordalTheta ℓ m) / (2 * ((m : ℚ) - 1))
      else 0

theorem chordalBBVPrimalW_symm (ℓ m : ℕ) (x y : ChordalBBVVert ℓ m) :
    chordalBBVPrimalW ℓ m x y = chordalBBVPrimalW ℓ m y x := by
  cases x with
  | inl _ =>
    cases y with
    | inl _ => rfl
    | inr _ => rfl
  | inr p₁ =>
    cases y with
    | inl _ => rfl
    | inr p₂ =>
      rcases p₁ with ⟨i, u⟩; rcases p₂ with ⟨j, v⟩
      dsimp only [chordalBBVPrimalW]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, chordalW0Num_symm u v, chordalW1Num_symm u v]
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte]
        by_cases h00 : u = 0 ∧ v = 0
        · rcases h00 with ⟨rfl, rfl⟩; simp
        · by_cases h01 : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
          · rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          · have h00' : ¬(v = 0 ∧ u = 0) := fun ⟨h1, h2⟩ => h00 ⟨h2, h1⟩
            have h01' : ¬((v = 0 ∧ u = 1) ∨ (v = 1 ∧ u = 0)) := fun h =>
              h01 (h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩))
            simp [h00, h00', h01, h01']

theorem chordalBBVPrimalW_supp (ℓ m : ℕ) (x y : ChordalBBVVert ℓ m)
    (h : ¬(ChordalBBV ℓ m).Adj x y) : chordalBBVPrimalW ℓ m x y = 0 := by
  cases x with
  | inl _ =>
    cases y with
    | inl _ => rfl
    | inr _ => exact (h trivial).elim
  | inr p₁ =>
    cases y with
    | inl _ => exact (h trivial).elim
    | inr p₂ =>
      rcases p₁ with ⟨i, u⟩; rcases p₂ with ⟨j, v⟩
      dsimp only [chordalBBVPrimalW]
      by_cases hij : i = j
      · subst hij
        have hM : ¬bbvGadgetM.Adj u v := by simpa [ChordalBBV, chordalBBVAdj] using h
        simp [chordalW0Num_supp u v hM, chordalW1Num_supp u v hM]
      · have hnp : ¬((u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1)) := by
          simpa [ChordalBBV, chordalBBVAdj, hij] using h
        simp only [hij, ↓reduceIte]
        split_ifs with h1 h2
        · exact (hnp ⟨Or.inl h1.1, Or.inl h1.2⟩).elim
        · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hnp ⟨Or.inl rfl, Or.inr rfl⟩).elim
          · exact (hnp ⟨Or.inr rfl, Or.inl rfl⟩).elim
        · rfl

/-- Explicit primal `SEP` vector `f : Sym2 (ChordalBBVVert ℓ m) → ℚ` for `ChordalBBV ℓ m`. -/
def chordalBBVPrimal (ℓ m : ℕ) : Sym2 (ChordalBBVVert ℓ m) → ℚ :=
  sym2Weight (chordalBBVPrimalW ℓ m) (chordalBBVPrimalW_symm ℓ m)

private theorem chordalW0_row_sum (u : Fin 7) :
    (∑ v : Fin 7, chordalW0Num u v) =
      match u with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 4 | 4 => 4 | 5 => 3 | 6 => 4 := by
  revert u; decide

private theorem chordalW1_row_sum (u : Fin 7) :
    (∑ v : Fin 7, chordalW1Num u v) =
      match u with | 0 => 2 | 1 => 2 | 2 => 4 | 3 => 3 | 4 => 4 | 5 => 3 | 6 => 4 := by
  revert u; decide

private theorem chordalBBV_primal_bounds {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm_lo : 2 * ℓ + 1 ≤ m)
    (hm_hi : m ≤ 4 * ℓ) (x y : ChordalBBVVert ℓ m) :
    0 ≤ chordalBBVPrimalW ℓ m x y ∧ chordalBBVPrimalW ℓ m x y ≤ 1 := by
  let θ : ℚ := chordalTheta ℓ m
  have hℓ_pos : (0 : ℚ) < (ℓ : ℚ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hm_ge3 : 3 ≤ m := by omega
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hm_lo_q : 2 * (ℓ : ℚ) + 1 ≤ (m : ℚ) := by exact_mod_cast hm_lo
  have hm_hi_q : (m : ℚ) ≤ 4 * (ℓ : ℚ) := by exact_mod_cast hm_hi
  have hθ_nonneg : 0 ≤ θ := by
    dsimp only [θ, chordalTheta]; rw [sub_nonneg, le_div_iff₀ hm_pos]; linarith
  have hθ_lt_one : θ < 1 := by
    dsimp only [θ, chordalTheta]
    have : 4 * (ℓ : ℚ) / (m : ℚ) < 2 := by rw [div_lt_iff₀ hm_pos]; linarith
    linarith
  have hm3_q : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_ge3
  cases x with
  | inl _ =>
    cases y with
    | inl _ => simp [chordalBBVPrimalW]
    | inr py =>
      rcases py with ⟨_, v⟩
      dsimp only [chordalBBVPrimalW]
      split_ifs
      · constructor
        · positivity
        · rw [div_le_one (by linarith)]; linarith [show (1 : ℚ) ≤ (ℓ : ℚ) by exact_mod_cast hℓ]
      · constructor
        · exact div_nonneg hθ_nonneg (by linarith)
        · rw [div_le_one (by linarith)]
          linarith [show (1 : ℚ) ≤ (ℓ : ℚ) by exact_mod_cast hℓ]
      · exact ⟨le_rfl, by norm_num⟩
  | inr px =>
    rcases px with ⟨i, u⟩
    cases y with
    | inl _ =>
      dsimp only [chordalBBVPrimalW]
      split_ifs
      · constructor
        · positivity
        · rw [div_le_one (by linarith)]; linarith [show (1 : ℚ) ≤ (ℓ : ℚ) by exact_mod_cast hℓ]
      · constructor
        · exact div_nonneg hθ_nonneg (by linarith)
        · rw [div_le_one (by linarith)]
          linarith [show (1 : ℚ) ≤ (ℓ : ℚ) by exact_mod_cast hℓ]
      · exact ⟨le_rfl, by norm_num⟩
    | inr py =>
      rcases py with ⟨j, v⟩
      dsimp only [chordalBBVPrimalW]
      split_ifs with hij h00 h01
      · have hw0 : (chordalW0Num u v : ℚ) ≤ 2 := by exact_mod_cast chordalW0Num_le_two u v
        have hw1 : (chordalW1Num u v : ℚ) ≤ 2 := by exact_mod_cast chordalW1Num_le_two u v
        have hw0_nn : (0 : ℚ) ≤ (chordalW0Num u v : ℚ) := Nat.cast_nonneg _
        have hw1_nn : (0 : ℚ) ≤ (chordalW1Num u v : ℚ) := Nat.cast_nonneg _
        constructor <;> nlinarith
      · constructor
        · exact div_nonneg (by linarith) (by linarith)
        · rw [div_le_one (by linarith)]; linarith
      · constructor
        · exact div_nonneg (by linarith) (by linarith)
        · rw [div_le_one (by linarith)]; linarith
      · exact ⟨le_rfl, by norm_num⟩

private theorem chordalBBV_primal_deg2 {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm_lo : 2 * ℓ + 1 ≤ m)
    (z : ChordalBBVVert ℓ m) :
    fracDeg (ChordalBBV ℓ m) (chordalBBVPrimal ℓ m) z = 2 := by
  let θ : ℚ := chordalTheta ℓ m
  have hℓ_pos : (0 : ℚ) < (ℓ : ℚ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hm_ge3 : 3 ≤ m := by omega
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℚ) < (m : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_ge3
    linarith
  have hℓ_ne : (ℓ : ℚ) ≠ 0 := ne_of_gt hℓ_pos
  have hm_ne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
  have hm1_ne : (m : ℚ) - 1 ≠ 0 := ne_of_gt hm1_pos
  have h1θ_eq : 1 + θ = 4 * (ℓ : ℚ) / (m : ℚ) := by dsimp only [θ, chordalTheta]; ring
  rw [chordalBBVPrimal, fracDeg_sym2Weight _ _ (chordalBBVPrimalW_supp ℓ m)]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  cases z with
  | inl k =>
    have h1 : (∑ k' : Fin ℓ, chordalBBVPrimalW ℓ m (.inl k) (.inl k')) = 0 := by
      simp [chordalBBVPrimalW]
    rw [h1, zero_add]
    have hcopy : ∀ i : Fin m, (∑ v : Fin 7, chordalBBVPrimalW ℓ m (.inl k) (.inr (i, v))) =
        (1 + θ) / (2 * (ℓ : ℚ)) := by
      intro i
      rw [Fin.sum_univ_seven]
      dsimp only [chordalBBVPrimalW, θ]
      simp only [Fin.reduceEq, ↓reduceIte, zero_add, add_zero]
      ring
    simp_rw [hcopy]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h1θ_eq]
    field_simp
    ring
  | inr p =>
    rcases p with ⟨i, u⟩
    have hapex : (∑ k : Fin ℓ, chordalBBVPrimalW ℓ m (.inr (i, u)) (.inl k)) =
        if u = 5 then 1 / 2 else if u = 3 then θ / 2 else 0 := by
      dsimp only [chordalBBVPrimalW, θ]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      split_ifs
      · field_simp
      · field_simp
      · ring
    have hsame : (∑ v : Fin 7, chordalBBVPrimalW ℓ m (.inr (i, u)) (.inr (i, v))) =
        ((1 - θ) * ((∑ v : Fin 7, chordalW0Num u v : ℕ) : ℚ) +
          θ * ((∑ v : Fin 7, chordalW1Num u v : ℕ) : ℚ)) / 2 := by
      dsimp only [chordalBBVPrimalW, θ]
      simp only [↓reduceIte, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_sum]
    have hother : ∀ j : Fin m, j ≠ i →
        (∑ v : Fin 7, chordalBBVPrimalW ℓ m (.inr (i, u)) (.inr (j, v))) =
        if u = 0 then 1 / ((m : ℚ) - 1)
        else if u = 1 then (1 + θ) / (2 * ((m : ℚ) - 1))
        else 0 := by
      intro j hji
      have hij : i ≠ j := Ne.symm hji
      rw [Fin.sum_univ_seven]
      dsimp only [chordalBBVPrimalW, θ]
      simp only [hij, ↓reduceIte]
      fin_cases u <;> (simp; try (field_simp; ring))
    have hsplit : (∑ j : Fin m, ∑ v : Fin 7, chordalBBVPrimalW ℓ m (.inr (i, u)) (.inr (j, v))) =
        (∑ v : Fin 7, chordalBBVPrimalW ℓ m (.inr (i, u)) (.inr (i, v))) +
        ((m : ℚ) - 1) * (if u = 0 then 1 / ((m : ℚ) - 1)
          else if u = 1 then (1 + θ) / (2 * ((m : ℚ) - 1)) else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      have hcongr : (∑ j ∈ Finset.univ.erase i,
          ∑ v : Fin 7, chordalBBVPrimalW ℓ m (.inr (i, u)) (.inr (j, v))) =
          ∑ _j ∈ Finset.univ.erase i,
            (if u = 0 then 1 / ((m : ℚ) - 1)
             else if u = 1 then (1 + θ) / (2 * ((m : ℚ) - 1)) else 0) :=
        Finset.sum_congr rfl fun j hj => hother j (Finset.ne_of_mem_erase hj)
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm1_cast : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hm1_cast]
    rw [hapex, hsplit, hsame, chordalW0_row_sum u, chordalW1_row_sum u]
    fin_cases u <;> (simp; field_simp; ring)

private theorem chordalBBV_primal_cut_decomp {ℓ m : ℕ} (hℓ : 1 ≤ ℓ)
    (U : Finset (ChordalBBVVert ℓ m)) :
    let θ : ℚ := chordalTheta ℓ m
    let sK : ℕ := (Finset.univ.filter (fun k : Fin ℓ => (.inl k : ChordalBBVVert ℓ m) ∈ U)).card
    let lam : ℚ := (sK : ℚ) / (ℓ : ℚ)
    let c00 : ℚ := (1 - θ) / (2 * ((m : ℚ) - 1))
    let c01 : ℚ := (1 + θ) / (2 * ((m : ℚ) - 1))
    (∑ x : ChordalBBVVert ℓ m, ∑ y : ChordalBBVVert ℓ m,
      if x ∈ U ∧ y ∉ U then chordalBBVPrimalW ℓ m x y else 0) =
    (∑ i : Fin m,
      ((∑ u : Fin 7, ∑ v : Fin 7,
        if (.inr (i, u) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (i, v) : ChordalBBVVert ℓ m) ∉ U then
          ((1 - θ) * (chordalW0Num u v : ℚ) + θ * (chordalW1Num u v : ℚ)) / 2
        else 0) +
       lam * ((if (.inr (i, 5) : ChordalBBVVert ℓ m) ∉ U then (1 : ℚ) / 2 else 0) +
              (if (.inr (i, 3) : ChordalBBVVert ℓ m) ∉ U then θ / 2 else 0)) +
       (1 - lam) * ((if (.inr (i, 5) : ChordalBBVVert ℓ m) ∈ U then (1 : ℚ) / 2 else 0) +
                    (if (.inr (i, 3) : ChordalBBVVert ℓ m) ∈ U then θ / 2 else 0)))) +
    ∑ i : Fin m, ∑ j : Fin m,
      if i = j then 0
      else
        (if (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (j, 0) : ChordalBBVVert ℓ m) ∉ U then c00 else 0) +
        (if (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (j, 1) : ChordalBBVVert ℓ m) ∉ U then c01 else 0) +
        (if (.inr (i, 1) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (j, 0) : ChordalBBVVert ℓ m) ∉ U then c01 else 0) := by
  classical
  dsimp only
  let θ : ℚ := chordalTheta ℓ m
  let sK : ℕ := (Finset.univ.filter (fun k : Fin ℓ => (.inl k : ChordalBBVVert ℓ m) ∈ U)).card
  have hsK_le : sK ≤ ℓ := by
    simpa [sK] using Finset.card_filter_le (Finset.univ : Finset (Fin ℓ)) _
  let lam : ℚ := (sK : ℚ) / (ℓ : ℚ)
  let c00 : ℚ := (1 - θ) / (2 * ((m : ℚ) - 1))
  let c01 : ℚ := (1 + θ) / (2 * ((m : ℚ) - 1))
  have hℓ_ne : (ℓ : ℚ) ≠ 0 := by
    have : (0 : ℚ) < (ℓ : ℚ) := by exact_mod_cast (by omega : 0 < ℓ)
    exact ne_of_gt this
  simp_rw [Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib]
  have h0_aa : (∑ k₁ : Fin ℓ, ∑ k₂ : Fin ℓ,
      if (.inl k₁ : ChordalBBVVert ℓ m) ∈ U ∧ (.inl k₂ : ChordalBBVVert ℓ m) ∉ U
      then chordalBBVPrimalW ℓ m (.inl k₁) (.inl k₂) else 0) = 0 := by
    simp [chordalBBVPrimalW]
  rw [h0_aa, zero_add]
  have hapex_out : (∑ k : Fin ℓ, ∑ p : Fin m × Fin 7,
      if (.inl k : ChordalBBVVert ℓ m) ∈ U ∧ (.inr p : ChordalBBVVert ℓ m) ∉ U
      then chordalBBVPrimalW ℓ m (.inl k) (.inr p) else 0) =
      ∑ i : Fin m, lam * ((if (.inr (i, 5) : ChordalBBVVert ℓ m) ∉ U then (1 : ℚ) / 2 else 0) +
        (if (.inr (i, 3) : ChordalBBVVert ℓ m) ∉ U then θ / 2 else 0)) := by
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ k : Fin ℓ,
        (∑ v : Fin 7,
          if (.inl k : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (i, v) : ChordalBBVVert ℓ m) ∉ U
          then chordalBBVPrimalW ℓ m (.inl k) (.inr (i, v)) else 0) =
        if (.inl k : ChordalBBVVert ℓ m) ∈ U then
          ((if (.inr (i, 5) : ChordalBBVVert ℓ m) ∉ U then (1 : ℚ) / 2 else 0) +
           (if (.inr (i, 3) : ChordalBBVVert ℓ m) ∉ U then θ / 2 else 0)) / (ℓ : ℚ)
        else 0 := by
      intro k
      rw [Fin.sum_univ_seven]
      dsimp only [chordalBBVPrimalW, θ]
      by_cases hk : (.inl k : ChordalBBVVert ℓ m) ∈ U
      · simp only [hk, true_and, ↓reduceIte, Fin.reduceEq, ite_self, zero_add, add_zero]
        split_ifs <;> ring
      · simp [hk]
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    dsimp only [lam, sK]; ring
  have hapex_in : (∑ p : Fin m × Fin 7, ∑ k : Fin ℓ,
      if (.inr p : ChordalBBVVert ℓ m) ∈ U ∧ (.inl k : ChordalBBVVert ℓ m) ∉ U
      then chordalBBVPrimalW ℓ m (.inr p) (.inl k) else 0) =
      ∑ i : Fin m, (1 - lam) * ((if (.inr (i, 5) : ChordalBBVVert ℓ m) ∈ U then (1 : ℚ) / 2 else 0) +
        (if (.inr (i, 3) : ChordalBBVVert ℓ m) ∈ U then θ / 2 else 0)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ k : Fin ℓ,
        (∑ v : Fin 7,
          if (.inr (i, v) : ChordalBBVVert ℓ m) ∈ U ∧ (.inl k : ChordalBBVVert ℓ m) ∉ U
          then chordalBBVPrimalW ℓ m (.inr (i, v)) (.inl k) else 0) =
        if (.inl k : ChordalBBVVert ℓ m) ∉ U then
          ((if (.inr (i, 5) : ChordalBBVVert ℓ m) ∈ U then (1 : ℚ) / 2 else 0) +
           (if (.inr (i, 3) : ChordalBBVVert ℓ m) ∈ U then θ / 2 else 0)) / (ℓ : ℚ)
        else 0 := by
      intro k
      rw [Fin.sum_univ_seven]
      dsimp only [chordalBBVPrimalW, θ]
      by_cases hk : (.inl k : ChordalBBVVert ℓ m) ∈ U
      · simp [hk]
      · simp only [hk, not_false_eq_true, and_true, ↓reduceIte, Fin.reduceEq, ite_self, zero_add, add_zero]
        split_ifs <;> ring
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcompl_card : (Finset.univ.filter (fun k : Fin ℓ => (.inl k : ChordalBBVVert ℓ m) ∉ U)).card =
        ℓ - sK := by
      have heq : (Finset.univ.filter (fun k : Fin ℓ => (.inl k : ChordalBBVVert ℓ m) ∉ U)) =
          (Finset.univ.filter (fun k : Fin ℓ => (.inl k : ChordalBBVVert ℓ m) ∈ U))ᶜ := by
        ext k; simp
      rw [heq, Finset.card_compl, Fintype.card_fin]
    rw [hcompl_card, Nat.cast_sub hsK_le]
    dsimp only [lam]
    field_simp
  have hcopies : (∑ p₁ : Fin m × Fin 7, ∑ p₂ : Fin m × Fin 7,
      if (.inr p₁ : ChordalBBVVert ℓ m) ∈ U ∧ (.inr p₂ : ChordalBBVVert ℓ m) ∉ U
      then chordalBBVPrimalW ℓ m (.inr p₁) (.inr p₂) else 0) =
      (∑ i : Fin m, ∑ u : Fin 7, ∑ v : Fin 7,
        if (.inr (i, u) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (i, v) : ChordalBBVVert ℓ m) ∉ U then
          ((1 - θ) * (chordalW0Num u v : ℚ) + θ * (chordalW1Num u v : ℚ)) / 2
        else 0) +
      ∑ i : Fin m, ∑ j : Fin m,
        if i = j then 0
        else
          (if (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (j, 0) : ChordalBBVVert ℓ m) ∉ U then c00 else 0) +
          (if (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (j, 1) : ChordalBBVVert ℓ m) ∉ U then c01 else 0) +
          (if (.inr (i, 1) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (j, 0) : ChordalBBVVert ℓ m) ∉ U then c01 else 0) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hswap : ∀ i : Fin m,
        (∑ u : Fin 7, ∑ j : Fin m, ∑ v : Fin 7,
          if (.inr (i, u) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (j, v) : ChordalBBVVert ℓ m) ∉ U
          then chordalBBVPrimalW ℓ m (.inr (i, u)) (.inr (j, v)) else 0) =
        (∑ u : Fin 7, ∑ v : Fin 7,
          if (.inr (i, u) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (i, v) : ChordalBBVVert ℓ m) ∉ U then
            ((1 - θ) * (chordalW0Num u v : ℚ) + θ * (chordalW1Num u v : ℚ)) / 2
          else 0) +
        ∑ j : Fin m,
          if i = j then 0
          else
            (if (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (j, 0) : ChordalBBVVert ℓ m) ∉ U then c00 else 0) +
            (if (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (j, 1) : ChordalBBVVert ℓ m) ∉ U then c01 else 0) +
            (if (.inr (i, 1) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (j, 0) : ChordalBBVVert ℓ m) ∉ U then c01 else 0) := by
      intro i
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin m,
          (∑ u : Fin 7, ∑ v : Fin 7,
            if (.inr (i, u) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (j, v) : ChordalBBVVert ℓ m) ∉ U
            then chordalBBVPrimalW ℓ m (.inr (i, u)) (.inr (j, v)) else 0) =
          (if j = i then
            ∑ u : Fin 7, ∑ v : Fin 7,
              if (.inr (i, u) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (i, v) : ChordalBBVVert ℓ m) ∉ U then
                ((1 - θ) * (chordalW0Num u v : ℚ) + θ * (chordalW1Num u v : ℚ)) / 2
              else 0
          else 0) +
          (if i = j then 0
           else
            (if (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (j, 0) : ChordalBBVVert ℓ m) ∉ U then c00 else 0) +
            (if (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (j, 1) : ChordalBBVVert ℓ m) ∉ U then c01 else 0) +
            (if (.inr (i, 1) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (j, 0) : ChordalBBVVert ℓ m) ∉ U then c01 else 0)) := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [chordalBBVPrimalW, θ]
        · have hij : i ≠ j := Ne.symm hji
          simp only [hji, hij, ↓reduceIte, zero_add]
          have hrow_u : ∀ u : Fin 7,
              (∑ v : Fin 7,
                if (.inr (i, u) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (j, v) : ChordalBBVVert ℓ m) ∉ U
                then chordalBBVPrimalW ℓ m (.inr (i, u)) (.inr (j, v)) else 0) =
              if u = 0 then
                (if (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (j, 0) : ChordalBBVVert ℓ m) ∉ U then c00 else 0) +
                (if (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (j, 1) : ChordalBBVVert ℓ m) ∉ U then c01 else 0)
              else if u = 1 then
                if (.inr (i, 1) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (j, 0) : ChordalBBVVert ℓ m) ∉ U then c01 else 0
              else 0 := by
            intro u
            rw [Fin.sum_univ_seven]
            dsimp only [chordalBBVPrimalW, c00, c01, θ]
            fin_cases u <;> simp [hij]
          simp_rw [hrow_u]
          rw [Fin.sum_univ_seven]
          simp only [Fin.reduceEq, ↓reduceIte, add_zero]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]
      simp
    simp_rw [hswap]
    rw [Finset.sum_add_distrib]
  rw [hapex_out, Finset.sum_add_distrib, hapex_in, hcopies]
  simp only [Finset.sum_add_distrib]
  ring

private theorem chordalBBV_phi_eq_corners {ℓ m : ℕ}
    (U : Finset (ChordalBBVVert ℓ m)) (θ lam : ℚ) (i : Fin m) :
    ∃ mask : Fin 128,
      (∀ v : Fin 7, bit7 mask v = decide ((.inr (i, v) : ChordalBBVVert ℓ m) ∈ U)) ∧
      ((∑ u : Fin 7, ∑ v : Fin 7,
        if (.inr (i, u) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (i, v) : ChordalBBVVert ℓ m) ∉ U then
          ((1 - θ) * (chordalW0Num u v : ℚ) + θ * (chordalW1Num u v : ℚ)) / 2
        else 0) +
       lam * ((if (.inr (i, 5) : ChordalBBVVert ℓ m) ∉ U then (1 : ℚ) / 2 else 0) +
              (if (.inr (i, 3) : ChordalBBVVert ℓ m) ∉ U then θ / 2 else 0)) +
       (1 - lam) * ((if (.inr (i, 5) : ChordalBBVVert ℓ m) ∈ U then (1 : ℚ) / 2 else 0) +
                    (if (.inr (i, 3) : ChordalBBVVert ℓ m) ∈ U then θ / 2 else 0))) =
      ((1 - θ) * (1 - lam) * (chordalCorner00 mask : ℚ) +
       (1 - θ) * lam * (chordalCorner01 mask : ℚ) +
       θ * (1 - lam) * (chordalCorner10 mask : ℚ) +
       θ * lam * (chordalCorner11 mask : ℚ)) / 2 := by
  classical
  obtain ⟨mask, hmask⟩ := chordal_encode_mask (fun v : Fin 7 => decide ((.inr (i, v) : ChordalBBVVert ℓ m) ∈ U))
  refine ⟨mask, hmask, ?_⟩
  have hcond : ∀ u v : Fin 7,
      (bit7 mask u && !bit7 mask v) = true ↔
      (.inr (i, u) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (i, v) : ChordalBBVVert ℓ m) ∉ U := by
    intro u v
    rw [hmask u, hmask v]
    by_cases hu : (.inr (i, u) : ChordalBBVVert ℓ m) ∈ U <;>
      by_cases hv : (.inr (i, v) : ChordalBBVVert ℓ m) ∈ U <;> simp [hu, hv]
  have hL0 : (∑ u : Fin 7, ∑ v : Fin 7,
      if (.inr (i, u) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (i, v) : ChordalBBVVert ℓ m) ∉ U
      then (chordalW0Num u v : ℚ) else 0) =
      ((∑ u : Fin 7, ∑ v : Fin 7, if bit7 mask u && !bit7 mask v then chordalW0Num u v else 0 : ℕ) : ℚ) := by
    push_cast
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h : (.inr (i, u) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (i, v) : ChordalBBVVert ℓ m) ∉ U
    · simp [h, (hcond u v).mpr h]
    · have hf : (bit7 mask u && !bit7 mask v) = false := by
        cases hb : (bit7 mask u && !bit7 mask v)
        · rfl
        · exact (h ((hcond u v).mp hb)).elim
      simp [h, hf]
  have hL1 : (∑ u : Fin 7, ∑ v : Fin 7,
      if (.inr (i, u) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (i, v) : ChordalBBVVert ℓ m) ∉ U
      then (chordalW1Num u v : ℚ) else 0) =
      ((∑ u : Fin 7, ∑ v : Fin 7, if bit7 mask u && !bit7 mask v then chordalW1Num u v else 0 : ℕ) : ℚ) := by
    push_cast
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h : (.inr (i, u) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (i, v) : ChordalBBVVert ℓ m) ∉ U
    · simp [h, (hcond u v).mpr h]
    · have hf : (bit7 mask u && !bit7 mask v) = false := by
        cases hb : (bit7 mask u && !bit7 mask v)
        · rfl
        · exact (h ((hcond u v).mp hb)).elim
      simp [h, hf]
  have hsum_lin : (∑ u : Fin 7, ∑ v : Fin 7,
      if (.inr (i, u) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (i, v) : ChordalBBVVert ℓ m) ∉ U then
        ((1 - θ) * (chordalW0Num u v : ℚ) + θ * (chordalW1Num u v : ℚ)) / 2
      else 0) =
      ((1 - θ) * ((∑ u : Fin 7, ∑ v : Fin 7, if bit7 mask u && !bit7 mask v then chordalW0Num u v else 0 : ℕ) : ℚ) +
        θ * ((∑ u : Fin 7, ∑ v : Fin 7, if bit7 mask u && !bit7 mask v then chordalW1Num u v else 0 : ℕ) : ℚ)) / 2 := by
    rw [← hL0, ← hL1]
    have hstep : ∀ u v : Fin 7,
        (if (.inr (i, u) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (i, v) : ChordalBBVVert ℓ m) ∉ U then
          ((1 - θ) * (chordalW0Num u v : ℚ) + θ * (chordalW1Num u v : ℚ)) / 2
        else 0) =
        ((1 - θ) * (if (.inr (i, u) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (i, v) : ChordalBBVVert ℓ m) ∉ U then (chordalW0Num u v : ℚ) else 0) +
          θ * (if (.inr (i, u) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (i, v) : ChordalBBVVert ℓ m) ∉ U then (chordalW1Num u v : ℚ) else 0)) / 2 := by
      intro u v; split_ifs <;> ring
    simp_rw [hstep, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  dsimp only [chordalCorner00, chordalCorner01, chordalCorner10, chordalCorner11]
  rw [hsum_lin]
  have h5 := hmask 5
  have h3 := hmask 3
  push_cast
  by_cases hu5 : (.inr (i, 5) : ChordalBBVVert ℓ m) ∈ U <;>
    by_cases hu3 : (.inr (i, 3) : ChordalBBVVert ℓ m) ∈ U <;>
    simp [hu5, hu3] at h5 h3 ⊢ <;> simp [h5, h3] <;> ring

private theorem corner_combo_ge {θ lam a00 a01 a10 a11 b00 b01 b10 b11 : ℚ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (h00 : b00 ≤ a00) (h01 : b01 ≤ a01) (h10 : b10 ≤ a10) (h11 : b11 ≤ a11) :
    ((1 - θ) * (1 - lam) * b00 + (1 - θ) * lam * b01 +
     θ * (1 - lam) * b10 + θ * lam * b11) / 2 ≤
    ((1 - θ) * (1 - lam) * a00 + (1 - θ) * lam * a01 +
     θ * (1 - lam) * a10 + θ * lam * a11) / 2 := by
  have h1 : 0 ≤ (1 - θ) * (1 - lam) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (1 - θ) * lam := mul_nonneg (by linarith) hl0
  have h3 : 0 ≤ θ * (1 - lam) := mul_nonneg hθ0 (by linarith)
  have h4 : 0 ≤ θ * lam := mul_nonneg hθ0 hl0
  nlinarith

private theorem chordalBBV_cut_case_no_split {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm_ge3 : 3 ≤ m)
    (U : Finset (ChordalBBVVert ℓ m)) (hUne : U.Nonempty) (hUnu : U ≠ Finset.univ)
    (θ lam c00 c01 : ℚ) (hθ_nonneg : 0 ≤ θ) (_hθ_le_one : θ ≤ 1)
    (h1θ_eq : 1 + θ = 4 * (ℓ : ℚ) / (m : ℚ))
    (hc00_nn : 0 ≤ c00) (hc01_pos : 0 < c01)
    (hc00_2c01 : ((m : ℚ) - 1) * (c00 + 2 * c01) = (3 + θ) / 2)
    (hlam_eq : lam = ((Finset.univ.filter (fun k : Fin ℓ => (.inl k : ChordalBBVVert ℓ m) ∈ U)).card : ℚ) / (ℓ : ℚ))
    (hlam_nn : 0 ≤ lam) (hlam_le1 : lam ≤ 1)
    (phi : Fin m → ℚ) (connPair : Fin m → Fin m → ℚ)
    (hphi_00_base : ∀ i : Fin m, (.inr (i, 0) : ChordalBBVVert ℓ m) ∉ U →
      (.inr (i, 1) : ChordalBBVVert ℓ m) ∉ U → lam * (1 + θ) / 2 ≤ phi i)
    (hphi_00_ne : ∀ i : Fin m, (.inr (i, 0) : ChordalBBVVert ℓ m) ∉ U →
      (.inr (i, 1) : ChordalBBVVert ℓ m) ∉ U →
      (∃ v : Fin 7, (.inr (i, v) : ChordalBBVVert ℓ m) ∈ U) → 2 - lam * (1 - θ) / 2 ≤ phi i)
    (hphi_11_base : ∀ i : Fin m, (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U →
      (.inr (i, 1) : ChordalBBVVert ℓ m) ∈ U → (1 - lam) * (1 + θ) / 2 ≤ phi i)
    (hphi_11_pr : ∀ i : Fin m, (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U →
      (.inr (i, 1) : ChordalBBVVert ℓ m) ∈ U →
      (∃ v : Fin 7, (.inr (i, v) : ChordalBBVVert ℓ m) ∉ U) → 2 - (1 - lam) * (1 - θ) / 2 ≤ phi i)
    (hconn_nn : ∀ i j : Fin m, 0 ≤ connPair i j)
    (hconn_sum_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, connPair i j)
    (hconn_11_00_pt : ∀ a b : Fin m,
      (.inr (a, 0) : ChordalBBVVert ℓ m) ∈ U → (.inr (a, 1) : ChordalBBVVert ℓ m) ∈ U →
      (.inr (b, 0) : ChordalBBVVert ℓ m) ∉ U → (.inr (b, 1) : ChordalBBVVert ℓ m) ∉ U →
      connPair a b = c00 + 2 * c01)
    (hno_split : ∀ i : Fin m,
      ((.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U) = ((.inr (i, 1) : ChordalBBVVert ℓ m) ∈ U)) :
    2 ≤ (∑ i : Fin m, phi i) + ∑ i : Fin m, ∑ j : Fin m, connPair i j := by
  classical
  have hℓ_pos : (0 : ℚ) < (ℓ : ℚ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  let sK : ℕ := (Finset.univ.filter (fun k : Fin ℓ => (.inl k : ChordalBBVVert ℓ m) ∈ U)).card
  let S00 := Finset.univ.filter (fun i : Fin m =>
    (.inr (i, 0) : ChordalBBVVert ℓ m) ∉ U ∧ (.inr (i, 1) : ChordalBBVVert ℓ m) ∉ U)
  let S11 := Finset.univ.filter (fun i : Fin m =>
    (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (i, 1) : ChordalBBVVert ℓ m) ∈ U)
  have hd01 : Disjoint S00 S11 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hun01 : S00 ∪ S11 = Finset.univ := by
    ext i
    simp only [S00, S11, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h0 : (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U
    · right; exact ⟨h0, (hno_split i) ▸ h0⟩
    · left; exact ⟨h0, fun h1 => h0 ((hno_split i).symm ▸ h1)⟩
  have hcard_01 : S00.card + S11.card = m := by
    have := congrArg Finset.card hun01
    rw [Finset.card_union_of_disjoint hd01, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hphi_S00 : (S00.card : ℚ) * (lam * (1 + θ) / 2) ≤ ∑ j ∈ S00, phi j := by
    calc (S00.card : ℚ) * (lam * (1 + θ) / 2)
        = ∑ _j ∈ S00, (lam * (1 + θ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S00, phi j := Finset.sum_le_sum fun j hj => by
          have h := (Finset.mem_filter.mp hj).2; exact hphi_00_base j h.1 h.2
  have hphi_S11 : (S11.card : ℚ) * ((1 - lam) * (1 + θ) / 2) ≤ ∑ j ∈ S11, phi j := by
    calc (S11.card : ℚ) * ((1 - lam) * (1 + θ) / 2)
        = ∑ _j ∈ S11, ((1 - lam) * (1 + θ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S11, phi j := Finset.sum_le_sum fun j hj => by
          have h := (Finset.mem_filter.mp hj).2; exact hphi_11_base j h.1 h.2
  have hphi_tot : ∑ i : Fin m, phi i = (∑ j ∈ S00, phi j) + (∑ j ∈ S11, phi j) := by
    rw [← hun01, Finset.sum_union hd01]
  by_cases hboth : 1 ≤ S00.card ∧ 1 ≤ S11.card
  · have hS00_q : (1 : ℚ) ≤ (S00.card : ℚ) := by exact_mod_cast hboth.1
    have hS11_q : (1 : ℚ) ≤ (S11.card : ℚ) := by exact_mod_cast hboth.2
    have hsum_q : (S00.card : ℚ) + (S11.card : ℚ) = (m : ℚ) := by exact_mod_cast hcard_01
    have hprod_ge : (m : ℚ) - 1 ≤ (S11.card : ℚ) * (S00.card : ℚ) := by
      nlinarith only [hS00_q, hS11_q, hsum_q]
    have hconn_11_00 : (S11.card : ℚ) * (S00.card : ℚ) * (c00 + 2 * c01) ≤
        ∑ i : Fin m, ∑ j : Fin m, connPair i j := by
      have hsub1 : S11 ⊆ Finset.univ := Finset.subset_univ _
      have hle1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => ∑ b : Fin m, connPair a b) hsub1
        (fun a _ _ => Finset.sum_nonneg fun b _ => hconn_nn a b)
      have hle2 : (S11.card : ℚ) * (S00.card : ℚ) * (c00 + 2 * c01) =
          ∑ a ∈ S11, ∑ b ∈ S00, connPair a b := by
        have heq : ∑ a ∈ S11, ∑ b ∈ S00, connPair a b =
            ∑ _a ∈ S11, ∑ _b ∈ S00, (c00 + 2 * c01) :=
          Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            exact hconn_11_00_pt a b ha'.1 ha'.2 hb'.1 hb'.2
        rw [heq]; simp only [Finset.sum_const, nsmul_eq_mul]; ring
      have hle3 : ∑ a ∈ S11, ∑ b ∈ S00, connPair a b ≤ ∑ a ∈ S11, ∑ b : Fin m, connPair a b :=
        Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => hconn_nn a b)
      linarith
    have hconn_ge : (3 + θ) / 2 ≤ (S11.card : ℚ) * (S00.card : ℚ) * (c00 + 2 * c01) := by
      have hpos_c : 0 ≤ c00 + 2 * c01 := by linarith
      have := mul_le_mul_of_nonneg_right hprod_ge hpos_c
      rwa [hc00_2c01] at this
    have hphi_ge : (1 + θ) / 2 ≤
        (S00.card : ℚ) * (lam * (1 + θ) / 2) + (S11.card : ℚ) * ((1 - lam) * (1 + θ) / 2) := by
      have hnn1 : 0 ≤ lam * (1 + θ) / 2 := div_nonneg (mul_nonneg hlam_nn (by linarith)) (by norm_num)
      have hnn2 : 0 ≤ (1 - lam) * (1 + θ) / 2 := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      have h1 : lam * (1 + θ) / 2 ≤ (S00.card : ℚ) * (lam * (1 + θ) / 2) := by
        simpa using mul_le_mul_of_nonneg_right hS00_q hnn1
      have h2 : (1 - lam) * (1 + θ) / 2 ≤ (S11.card : ℚ) * ((1 - lam) * (1 + θ) / 2) := by
        simpa using mul_le_mul_of_nonneg_right hS11_q hnn2
      linarith
    rw [hphi_tot]
    linarith
  · by_cases hS11_0 : S11.card = 0
    · have hS00_all : ∀ i : Fin m, (.inr (i, 0) : ChordalBBVVert ℓ m) ∉ U ∧
          (.inr (i, 1) : ChordalBBVVert ℓ m) ∉ U := by
        intro i
        have hi : i ∈ S00 := by
          have := Finset.mem_univ i
          rw [← hun01, Finset.mem_union] at this
          rcases this with h | h
          · exact h
          · exfalso; rw [Finset.card_eq_zero.mp hS11_0] at h; exact Finset.notMem_empty i h
        exact (Finset.mem_filter.mp hi).2
      by_cases hex_v : ∃ (i : Fin m) (v : Fin 7), (.inr (i, v) : ChordalBBVVert ℓ m) ∈ U
      · obtain ⟨i₁, v₁, hv₁⟩ := hex_v
        have hphi_i1 := hphi_00_ne i₁ (hS00_all i₁).1 (hS00_all i₁).2 ⟨v₁, hv₁⟩
        have hrest : ((m : ℚ) - 1) * (lam * (1 + θ) / 2) ≤ ∑ i ∈ Finset.univ.erase i₁, phi i := by
          calc ((m : ℚ) - 1) * (lam * (1 + θ) / 2)
              = ∑ _i ∈ Finset.univ.erase i₁, (lam * (1 + θ) / 2) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₁),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
                simp
            _ ≤ ∑ i ∈ Finset.univ.erase i₁, phi i :=
                Finset.sum_le_sum fun i _ => hphi_00_base i (hS00_all i).1 (hS00_all i).2
        have hsum_split : ∑ i : Fin m, phi i = phi i₁ + ∑ i ∈ Finset.univ.erase i₁, phi i :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i₁)).symm
        have hm1_ge2 : (2 : ℚ) ≤ (m : ℚ) - 1 := by
          have : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_ge3
          linarith
        have hrest2 : 2 * (lam * (1 + θ) / 2) ≤ ((m : ℚ) - 1) * (lam * (1 + θ) / 2) := by
          have hnn : 0 ≤ lam * (1 + θ) / 2 := div_nonneg (mul_nonneg hlam_nn (by linarith)) (by norm_num)
          exact mul_le_mul_of_nonneg_right hm1_ge2 hnn
        have hnn_lθ : 0 ≤ lam * θ := mul_nonneg hlam_nn hθ_nonneg
        have hexp : (2 - lam * (1 - θ) / 2) + 2 * (lam * (1 + θ) / 2) =
            2 + lam / 2 + 3 * (lam * θ) / 2 := by ring
        rw [hsum_split]
        linarith
      · push Not at hex_v
        have hsK_ge1 : 1 ≤ sK := by
          obtain ⟨z, hzU⟩ := hUne
          cases z with
          | inl k =>
            exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hzU⟩⟩
          | inr p => exact (hex_v p.1 p.2 hzU).elim
        have hS00_card : S00.card = m := by omega
        have hphi_ge : (m : ℚ) * (lam * (1 + θ) / 2) ≤ ∑ i : Fin m, phi i := by
          rw [hphi_tot, Finset.card_eq_zero.mp hS11_0, Finset.sum_empty, add_zero]
          have := hphi_S00; rwa [hS00_card] at this
        have hval : (m : ℚ) * (lam * (1 + θ) / 2) = 2 * (sK : ℚ) := by
          rw [hlam_eq, h1θ_eq]
          calc (m : ℚ) * ((sK : ℚ) / (ℓ : ℚ) * (4 * (ℓ : ℚ) / (m : ℚ)) / 2)
              = 2 * (sK : ℚ) * ((ℓ : ℚ) / (ℓ : ℚ)) * ((m : ℚ) / (m : ℚ)) := by ring
            _ = 2 * (sK : ℚ) := by rw [div_self (ne_of_gt hℓ_pos), div_self (ne_of_gt hm_pos)]; ring
        have hsK_q : (1 : ℚ) ≤ (sK : ℚ) := by exact_mod_cast hsK_ge1
        linarith
    · have hS00_0 : S00.card = 0 := by omega
      have hS11_all : ∀ i : Fin m, (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U ∧
          (.inr (i, 1) : ChordalBBVVert ℓ m) ∈ U := by
        intro i
        have hi : i ∈ S11 := by
          have := Finset.mem_univ i
          rw [← hun01, Finset.mem_union] at this
          rcases this with h | h
          · exfalso; rw [Finset.card_eq_zero.mp hS00_0] at h; exact Finset.notMem_empty i h
          · exact h
        exact (Finset.mem_filter.mp hi).2
      by_cases hex_v : ∃ (i : Fin m) (v : Fin 7), (.inr (i, v) : ChordalBBVVert ℓ m) ∉ U
      · obtain ⟨i₁, v₁, hv₁⟩ := hex_v
        have hphi_i1 := hphi_11_pr i₁ (hS11_all i₁).1 (hS11_all i₁).2 ⟨v₁, hv₁⟩
        have hrest : ((m : ℚ) - 1) * ((1 - lam) * (1 + θ) / 2) ≤ ∑ i ∈ Finset.univ.erase i₁, phi i := by
          calc ((m : ℚ) - 1) * ((1 - lam) * (1 + θ) / 2)
              = ∑ _i ∈ Finset.univ.erase i₁, ((1 - lam) * (1 + θ) / 2) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₁),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
                simp
            _ ≤ ∑ i ∈ Finset.univ.erase i₁, phi i :=
                Finset.sum_le_sum fun i _ => hphi_11_base i (hS11_all i).1 (hS11_all i).2
        have hsum_split : ∑ i : Fin m, phi i = phi i₁ + ∑ i ∈ Finset.univ.erase i₁, phi i :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i₁)).symm
        have hm1_ge2 : (2 : ℚ) ≤ (m : ℚ) - 1 := by
          have : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_ge3
          linarith
        have hrest2 : 2 * ((1 - lam) * (1 + θ) / 2) ≤ ((m : ℚ) - 1) * ((1 - lam) * (1 + θ) / 2) := by
          have hnn : 0 ≤ (1 - lam) * (1 + θ) / 2 := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
          exact mul_le_mul_of_nonneg_right hm1_ge2 hnn
        have hnn_lθ : 0 ≤ (1 - lam) * θ := mul_nonneg (by linarith) hθ_nonneg
        have hexp : (2 - (1 - lam) * (1 - θ) / 2) + 2 * ((1 - lam) * (1 + θ) / 2) =
            2 + (1 - lam) / 2 + 3 * ((1 - lam) * θ) / 2 := by ring
        rw [hsum_split]
        linarith
      · push Not at hex_v
        have hsK_lt : sK < ℓ := by
          have hex_out : ∃ z : ChordalBBVVert ℓ m, z ∉ U := by
            by_contra hall
            push Not at hall
            exact hUnu (Finset.eq_univ_iff_forall.mpr hall)
          obtain ⟨z, hzU⟩ := hex_out
          cases z with
          | inl k =>
            have hlt : (Finset.univ.filter (fun k' : Fin ℓ => (.inl k' : ChordalBBVVert ℓ m) ∈ U)).card <
                (Finset.univ : Finset (Fin ℓ)).card := by
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩)
              intro heq
              have hk : k ∈ Finset.univ.filter (fun k' : Fin ℓ => (.inl k' : ChordalBBVVert ℓ m) ∈ U) := by
                rw [heq]; exact Finset.mem_univ k
              exact hzU (Finset.mem_filter.mp hk).2
            simpa [sK] using hlt
          | inr p => exact (hzU (hex_v p.1 p.2)).elim
        have hS11_card : S11.card = m := by omega
        have hphi_ge : (m : ℚ) * ((1 - lam) * (1 + θ) / 2) ≤ ∑ i : Fin m, phi i := by
          rw [hphi_tot, Finset.card_eq_zero.mp hS00_0, Finset.sum_empty, zero_add]
          have := hphi_S11; rwa [hS11_card] at this
        have hval : (m : ℚ) * ((1 - lam) * (1 + θ) / 2) = 2 * ((ℓ : ℚ) - (sK : ℚ)) := by
          rw [hlam_eq, h1θ_eq]
          calc (m : ℚ) * ((1 - (sK : ℚ) / (ℓ : ℚ)) * (4 * (ℓ : ℚ) / (m : ℚ)) / 2)
              = 2 * ((ℓ : ℚ) - (sK : ℚ) * ((ℓ : ℚ) / (ℓ : ℚ))) * ((m : ℚ) / (m : ℚ)) := by ring
            _ = 2 * ((ℓ : ℚ) - (sK : ℚ)) := by
                rw [div_self (ne_of_gt hℓ_pos), div_self (ne_of_gt hm_pos)]; ring
        have hdiff_q : (1 : ℚ) ≤ (ℓ : ℚ) - (sK : ℚ) := by
          have : sK + 1 ≤ ℓ := by omega
          have hq : (sK : ℚ) + 1 ≤ (ℓ : ℚ) := by exact_mod_cast this
          linarith
        linarith

/-- **Theorem 3.1 (Sufficiency Direction)**:
For every `ℓ ≥ 1` and `2*ℓ + 1 ≤ m ≤ 4*ℓ`, the explicit edge weighting `chordalBBVPrimal ℓ m`
lies in the Subtour Elimination Polytope `SEP(ChordalBBV ℓ m)` (`0 ≤ f ≤ 1`, `deg_f ≡ 2`,
and `f(∂(U)) ≥ 2` for every proper nonempty `U ⊂ V`). -/
theorem chordalBBV_sep_feasible {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm_lo : 2 * ℓ + 1 ≤ m) (hm_hi : m ≤ 4 * ℓ) :
    IsSEPPolytope (ChordalBBV ℓ m) (chordalBBVPrimal ℓ m) := by
  let θ : ℚ := chordalTheta ℓ m
  have hℓ_pos : (0 : ℚ) < (ℓ : ℚ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hm_ge3 : 3 ≤ m := by omega
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℚ) < (m : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_ge3
    linarith
  have hm_lo_q : 2 * (ℓ : ℚ) + 1 ≤ (m : ℚ) := by exact_mod_cast hm_lo
  have hm_hi_q : (m : ℚ) ≤ 4 * (ℓ : ℚ) := by exact_mod_cast hm_hi
  have hθ_nonneg : 0 ≤ θ := by
    dsimp only [θ, chordalTheta]
    rw [sub_nonneg, le_div_iff₀ hm_pos]; linarith
  have hθ_lt_one : θ < 1 := by
    dsimp only [θ, chordalTheta]
    have : 4 * (ℓ : ℚ) / (m : ℚ) < 2 := by rw [div_lt_iff₀ hm_pos]; linarith
    linarith
  have hθ_le_one : θ ≤ 1 := le_of_lt hθ_lt_one
  have h1θ_eq : 1 + θ = 4 * (ℓ : ℚ) / (m : ℚ) := by dsimp only [θ, chordalTheta]; ring
  have hbounds := chordalBBV_primal_bounds hℓ hm_lo hm_hi
  have hdeg2 := chordalBBV_primal_deg2 hℓ hm_lo
  refine ⟨⟨⟨fun e _ => ?_, fun U hUne hUnu => ?_⟩, fun e _ => ?_⟩, hdeg2⟩
  · induction e using Sym2.ind with | _ x y => exact (hbounds x y).1
  · -- Cut inequality `2 ≤ cutWeight (ChordalBBV ℓ m) (chordalBBVPrimal ℓ m) U`
    classical
    rw [chordalBBVPrimal, cutWeight_sym2Weight _ _ (chordalBBVPrimalW_supp ℓ m)]
    let sK : ℕ := (Finset.univ.filter (fun k : Fin ℓ => (.inl k : ChordalBBVVert ℓ m) ∈ U)).card
    have hsK_le : sK ≤ ℓ := by
      simpa [sK] using Finset.card_filter_le (Finset.univ : Finset (Fin ℓ)) _
    let lam : ℚ := (sK : ℚ) / (ℓ : ℚ)
    have hlam_nn : 0 ≤ lam := div_nonneg (Nat.cast_nonneg _) (le_of_lt hℓ_pos)
    have hlam_le1 : lam ≤ 1 := by
      dsimp only [lam]; rw [div_le_one hℓ_pos]; exact_mod_cast hsK_le
    let c00 : ℚ := (1 - θ) / (2 * ((m : ℚ) - 1))
    let c01 : ℚ := (1 + θ) / (2 * ((m : ℚ) - 1))
    have hc00_nn : 0 ≤ c00 := div_nonneg (by linarith) (by linarith)
    have hc01_pos : 0 < c01 := div_pos (by linarith) (by linarith)
    have hc00_add_c01 : ((m : ℚ) - 1) * (c00 + c01) = 1 := by
      dsimp only [c00, c01]; field_simp [ne_of_gt hm1_pos]; ring
    have hc01_mul : ((m : ℚ) - 1) * c01 = (1 + θ) / 2 := by
      dsimp only [c01]; field_simp [ne_of_gt hm1_pos]
    have hc00_2c01 : ((m : ℚ) - 1) * (c00 + 2 * c01) = (3 + θ) / 2 := by
      dsimp only [c00, c01]; field_simp [ne_of_gt hm1_pos]; ring
    -- Decompose the cut sum into local+apex per copy + inter-copy connector sum
    let phi (i : Fin m) : ℚ :=
      (∑ u : Fin 7, ∑ v : Fin 7,
        if (.inr (i, u) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (i, v) : ChordalBBVVert ℓ m) ∉ U then
          ((1 - θ) * (chordalW0Num u v : ℚ) + θ * (chordalW1Num u v : ℚ)) / 2
        else 0) +
      lam * ((if (.inr (i, 5) : ChordalBBVVert ℓ m) ∉ U then (1 : ℚ) / 2 else 0) +
             (if (.inr (i, 3) : ChordalBBVVert ℓ m) ∉ U then θ / 2 else 0)) +
      (1 - lam) * ((if (.inr (i, 5) : ChordalBBVVert ℓ m) ∈ U then (1 : ℚ) / 2 else 0) +
                   (if (.inr (i, 3) : ChordalBBVVert ℓ m) ∈ U then θ / 2 else 0))
    let connPair (i j : Fin m) : ℚ :=
      if i = j then 0
      else
        (if (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (j, 0) : ChordalBBVVert ℓ m) ∉ U then c00 else 0) +
        (if (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (j, 1) : ChordalBBVVert ℓ m) ∉ U then c01 else 0) +
        (if (.inr (i, 1) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (j, 0) : ChordalBBVVert ℓ m) ∉ U then c01 else 0)
    have hcut_decomp :
        (∑ x : ChordalBBVVert ℓ m, ∑ y : ChordalBBVVert ℓ m,
          if x ∈ U ∧ y ∉ U then chordalBBVPrimalW ℓ m x y else 0) =
        (∑ i : Fin m, phi i) + ∑ i : Fin m, ∑ j : Fin m, connPair i j :=
      chordalBBV_primal_cut_decomp hℓ U
    rw [hcut_decomp]
    -- Multiaffine corner bridge for each copy `i : Fin m`
    have hphi_eq_corners : ∀ i : Fin m, ∃ mask : Fin 128,
        (∀ v : Fin 7, bit7 mask v = decide ((.inr (i, v) : ChordalBBVVert ℓ m) ∈ U)) ∧
        phi i = ((1 - θ) * (1 - lam) * (chordalCorner00 mask : ℚ) +
                 (1 - θ) * lam * (chordalCorner01 mask : ℚ) +
                 θ * (1 - lam) * (chordalCorner10 mask : ℚ) +
                 θ * lam * (chordalCorner11 mask : ℚ)) / 2 :=
      fun i => chordalBBV_phi_eq_corners U θ lam i
    -- Derive the 6 local+apex bounds from the 4 integer corners
    have hphi_00_base : ∀ i : Fin m,
        (.inr (i, 0) : ChordalBBVVert ℓ m) ∉ U → (.inr (i, 1) : ChordalBBVVert ℓ m) ∉ U →
        lam * (1 + θ) / 2 ≤ phi i := by
      intro i h0 h1
      obtain ⟨mask, hmask, hphi⟩ := hphi_eq_corners i
      have hm0 : bit7 mask 0 = false := by simp [hmask 0, h0]
      have hm1 : bit7 mask 1 = false := by simp [hmask 1, h1]
      have ⟨c00', c01', c10', c11'⟩ := chordalCorners_port00_base mask hm0 hm1
      have q00 : (0 : ℚ) ≤ (chordalCorner00 mask : ℚ) := by exact_mod_cast c00'
      have q01 : (1 : ℚ) ≤ (chordalCorner01 mask : ℚ) := by exact_mod_cast c01'
      have q10 : (0 : ℚ) ≤ (chordalCorner10 mask : ℚ) := by exact_mod_cast c10'
      have q11 : (2 : ℚ) ≤ (chordalCorner11 mask : ℚ) := by exact_mod_cast c11'
      rw [hphi]
      calc lam * (1 + θ) / 2
          = ((1 - θ) * (1 - lam) * 0 + (1 - θ) * lam * 1 +
             θ * (1 - lam) * 0 + θ * lam * 2) / 2 := by ring
        _ ≤ _ := corner_combo_ge hθ_nonneg hθ_le_one hlam_nn hlam_le1 q00 q01 q10 q11
    have hphi_00_ne : ∀ i : Fin m,
        (.inr (i, 0) : ChordalBBVVert ℓ m) ∉ U → (.inr (i, 1) : ChordalBBVVert ℓ m) ∉ U →
        (∃ v : Fin 7, (.inr (i, v) : ChordalBBVVert ℓ m) ∈ U) →
        2 - lam * (1 - θ) / 2 ≤ phi i := by
      intro i h0 h1 ⟨v, hv⟩
      obtain ⟨mask, hmask, hphi⟩ := hphi_eq_corners i
      have hm0 : bit7 mask 0 = false := by simp [hmask 0, h0]
      have hm1 : bit7 mask 1 = false := by simp [hmask 1, h1]
      have hne : mask.val ≠ 0 := by
        intro hz
        have hbv := hmask v
        simp only [bit7, hz, Nat.zero_shiftRight, Nat.zero_mod, hv, decide_true] at hbv
        cases hbv
      have ⟨c00', c01', c10', c11'⟩ := chordalCorners_port00_nonempty mask hm0 hm1 hne
      have q00 : (4 : ℚ) ≤ (chordalCorner00 mask : ℚ) := by exact_mod_cast c00'
      have q01 : (3 : ℚ) ≤ (chordalCorner01 mask : ℚ) := by exact_mod_cast c01'
      have q10 : (4 : ℚ) ≤ (chordalCorner10 mask : ℚ) := by exact_mod_cast c10'
      have q11 : (4 : ℚ) ≤ (chordalCorner11 mask : ℚ) := by exact_mod_cast c11'
      rw [hphi]
      calc 2 - lam * (1 - θ) / 2
          = ((1 - θ) * (1 - lam) * 4 + (1 - θ) * lam * 3 +
             θ * (1 - lam) * 4 + θ * lam * 4) / 2 := by ring
        _ ≤ _ := corner_combo_ge hθ_nonneg hθ_le_one hlam_nn hlam_le1 q00 q01 q10 q11
    have hphi_11_base : ∀ i : Fin m,
        (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U → (.inr (i, 1) : ChordalBBVVert ℓ m) ∈ U →
        (1 - lam) * (1 + θ) / 2 ≤ phi i := by
      intro i h0 h1
      obtain ⟨mask, hmask, hphi⟩ := hphi_eq_corners i
      have hm0 : bit7 mask 0 = true := by simp [hmask 0, h0]
      have hm1 : bit7 mask 1 = true := by simp [hmask 1, h1]
      have ⟨c00', c01', c10', c11'⟩ := chordalCorners_port11_base mask hm0 hm1
      have q00 : (1 : ℚ) ≤ (chordalCorner00 mask : ℚ) := by exact_mod_cast c00'
      have q01 : (0 : ℚ) ≤ (chordalCorner01 mask : ℚ) := by exact_mod_cast c01'
      have q10 : (2 : ℚ) ≤ (chordalCorner10 mask : ℚ) := by exact_mod_cast c10'
      have q11 : (0 : ℚ) ≤ (chordalCorner11 mask : ℚ) := by exact_mod_cast c11'
      rw [hphi]
      calc (1 - lam) * (1 + θ) / 2
          = ((1 - θ) * (1 - lam) * 1 + (1 - θ) * lam * 0 +
             θ * (1 - lam) * 2 + θ * lam * 0) / 2 := by ring
        _ ≤ _ := corner_combo_ge hθ_nonneg hθ_le_one hlam_nn hlam_le1 q00 q01 q10 q11
    have hphi_11_pr : ∀ i : Fin m,
        (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U → (.inr (i, 1) : ChordalBBVVert ℓ m) ∈ U →
        (∃ v : Fin 7, (.inr (i, v) : ChordalBBVVert ℓ m) ∉ U) →
        2 - (1 - lam) * (1 - θ) / 2 ≤ phi i := by
      intro i h0 h1 ⟨v, hv⟩
      obtain ⟨mask, hmask, hphi⟩ := hphi_eq_corners i
      have hm0 : bit7 mask 0 = true := by simp [hmask 0, h0]
      have hm1 : bit7 mask 1 = true := by simp [hmask 1, h1]
      have hpr : mask.val ≠ 127 := by
        intro h127
        have hbv := hmask v
        have hbit127 : ∀ x : Fin 7, ((127 >>> x.val) % 2 == 1) = true := by decide
        have htrue : bit7 mask v = true := by dsimp only [bit7]; rw [h127]; exact hbit127 v
        rw [htrue] at hbv
        simp [hv] at hbv
      have ⟨c00', c01', c10', c11'⟩ := chordalCorners_port11_proper mask hm0 hm1 hpr
      have q00 : (3 : ℚ) ≤ (chordalCorner00 mask : ℚ) := by exact_mod_cast c00'
      have q01 : (4 : ℚ) ≤ (chordalCorner01 mask : ℚ) := by exact_mod_cast c01'
      have q10 : (4 : ℚ) ≤ (chordalCorner10 mask : ℚ) := by exact_mod_cast c10'
      have q11 : (4 : ℚ) ≤ (chordalCorner11 mask : ℚ) := by exact_mod_cast c11'
      rw [hphi]
      calc 2 - (1 - lam) * (1 - θ) / 2
          = ((1 - θ) * (1 - lam) * 3 + (1 - θ) * lam * 4 +
             θ * (1 - lam) * 4 + θ * lam * 4) / 2 := by ring
        _ ≤ _ := corner_combo_ge hθ_nonneg hθ_le_one hlam_nn hlam_le1 q00 q01 q10 q11
    have hphi_01 : ∀ i : Fin m,
        (.inr (i, 0) : ChordalBBVVert ℓ m) ∉ U → (.inr (i, 1) : ChordalBBVVert ℓ m) ∈ U →
        1 + (1 - lam) * (1 - θ) / 2 ≤ phi i := by
      intro i h0 h1
      obtain ⟨mask, hmask, hphi⟩ := hphi_eq_corners i
      have hm0 : bit7 mask 0 = false := by simp [hmask 0, h0]
      have hm1 : bit7 mask 1 = true := by simp [hmask 1, h1]
      have ⟨c00', c01', c10', c11'⟩ := chordalCorners_port01 mask hm0 hm1
      have q00 : (3 : ℚ) ≤ (chordalCorner00 mask : ℚ) := by exact_mod_cast c00'
      have q01 : (2 : ℚ) ≤ (chordalCorner01 mask : ℚ) := by exact_mod_cast c01'
      have q10 : (2 : ℚ) ≤ (chordalCorner10 mask : ℚ) := by exact_mod_cast c10'
      have q11 : (2 : ℚ) ≤ (chordalCorner11 mask : ℚ) := by exact_mod_cast c11'
      rw [hphi]
      calc 1 + (1 - lam) * (1 - θ) / 2
          = ((1 - θ) * (1 - lam) * 3 + (1 - θ) * lam * 2 +
             θ * (1 - lam) * 2 + θ * lam * 2) / 2 := by ring
        _ ≤ _ := corner_combo_ge hθ_nonneg hθ_le_one hlam_nn hlam_le1 q00 q01 q10 q11
    have hphi_10 : ∀ i : Fin m,
        (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U → (.inr (i, 1) : ChordalBBVVert ℓ m) ∉ U →
        1 + lam * (1 - θ) / 2 ≤ phi i := by
      intro i h0 h1
      obtain ⟨mask, hmask, hphi⟩ := hphi_eq_corners i
      have hm0 : bit7 mask 0 = true := by simp [hmask 0, h0]
      have hm1 : bit7 mask 1 = false := by simp [hmask 1, h1]
      have ⟨c00', c01', c10', c11'⟩ := chordalCorners_port10 mask hm0 hm1
      have q00 : (2 : ℚ) ≤ (chordalCorner00 mask : ℚ) := by exact_mod_cast c00'
      have q01 : (3 : ℚ) ≤ (chordalCorner01 mask : ℚ) := by exact_mod_cast c01'
      have q10 : (2 : ℚ) ≤ (chordalCorner10 mask : ℚ) := by exact_mod_cast c10'
      have q11 : (2 : ℚ) ≤ (chordalCorner11 mask : ℚ) := by exact_mod_cast c11'
      rw [hphi]
      calc 1 + lam * (1 - θ) / 2
          = ((1 - θ) * (1 - lam) * 2 + (1 - θ) * lam * 3 +
             θ * (1 - lam) * 2 + θ * lam * 2) / 2 := by ring
        _ ≤ _ := corner_combo_ge hθ_nonneg hθ_le_one hlam_nn hlam_le1 q00 q01 q10 q11
    have hphi_nn : ∀ i : Fin m, 0 ≤ phi i := by
      intro i
      have h1 : 0 ≤ (1 - lam) * (1 + θ) / 2 := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      have h2 : 0 ≤ lam * (1 + θ) / 2 := div_nonneg (mul_nonneg hlam_nn (by linarith)) (by norm_num)
      have h3 : 0 ≤ lam * (1 - θ) / 2 := div_nonneg (mul_nonneg hlam_nn (by linarith)) (by norm_num)
      have h4 : 0 ≤ (1 - lam) * (1 - θ) / 2 := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      by_cases h0 : (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U <;>
        by_cases h1' : (.inr (i, 1) : ChordalBBVVert ℓ m) ∈ U
      · linarith [hphi_11_base i h0 h1']
      · linarith [hphi_10 i h0 h1']
      · linarith [hphi_01 i h0 h1']
      · linarith [hphi_00_base i h0 h1']
    have hconn_nn : ∀ i j : Fin m, 0 ≤ connPair i j := by
      intro i j; dsimp only [connPair]; split_ifs <;> linarith
    have hconn_sum_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, connPair i j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hconn_nn i j
    -- Classify copies by port membership
    let S00 := Finset.univ.filter (fun i : Fin m =>
      (.inr (i, 0) : ChordalBBVVert ℓ m) ∉ U ∧ (.inr (i, 1) : ChordalBBVVert ℓ m) ∉ U)
    let S11 := Finset.univ.filter (fun i : Fin m =>
      (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U ∧ (.inr (i, 1) : ChordalBBVVert ℓ m) ∈ U)
    let Ssp := Finset.univ.filter (fun i : Fin m =>
      ((.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U) ≠ ((.inr (i, 1) : ChordalBBVVert ℓ m) ∈ U))
    have hpart_card : S00.card + S11.card + Ssp.card = m := by
      have hdisj1 : Disjoint S00 S11 := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [S00, S11, Finset.mem_filter] at hi1 hi2; exact hi1.2.1 hi2.2.1
      have hdisj2 : Disjoint (S00 ∪ S11) Ssp := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [S00, S11, Ssp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        rcases hi1 with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · exact hi2 (propext ⟨fun h => (h0 h).elim, fun h => (h1 h).elim⟩)
        · exact hi2 (propext ⟨fun _ => h1, fun _ => h0⟩)
      have hunion : (S00 ∪ S11) ∪ Ssp = Finset.univ := by
        ext i
        simp only [S00, S11, Ssp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases h0 : (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U <;>
          by_cases h1 : (.inr (i, 1) : ChordalBBVVert ℓ m) ∈ U
        · left; right; exact ⟨h0, h1⟩
        · right; intro heq; exact h1 (heq.mp h0)
        · right; intro heq; exact h0 (heq.mpr h1)
        · left; left; exact ⟨h0, h1⟩
      have hcard := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard
    -- Case 1: at least 2 split copies
    by_cases hsp2 : 2 ≤ Ssp.card
    · obtain ⟨i₁, hi₁, i₂, hi₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < Ssp.card)
      have hphi_ge1 : ∀ i ∈ Ssp, 1 ≤ phi i := by
        intro i hi
        simp only [Ssp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_cases h0 : (.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U
        · have h1 : (.inr (i, 1) : ChordalBBVVert ℓ m) ∉ U := fun h =>
            hi (propext ⟨fun _ => h, fun _ => h0⟩)
          have hnn : 0 ≤ lam * (1 - θ) / 2 := div_nonneg (mul_nonneg hlam_nn (by linarith)) (by norm_num)
          linarith [hphi_10 i h0 h1]
        · have h1 : (.inr (i, 1) : ChordalBBVVert ℓ m) ∈ U := by
            by_contra h1'; exact hi (propext ⟨fun h => (h0 h).elim, fun h => (h1' h).elim⟩)
          have hnn : 0 ≤ (1 - lam) * (1 - θ) / 2 := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
          linarith [hphi_01 i h0 h1]
      have hsum_phi : 2 ≤ ∑ i : Fin m, phi i := by
        have hsub : ({i₁, i₂} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hphi_nn i)
        rw [Finset.sum_pair hne12] at hle
        linarith [hphi_ge1 i₁ hi₁, hphi_ge1 i₂ hi₂]
      linarith
    -- Case 2: exactly 1 split copy
    · by_cases hsp1 : Ssp.card = 1
      · obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hsp1
        have hi₀_mem : i₀ ∈ Ssp := by rw [hi₀_eq]; simp
        have hother_class : ∀ j : Fin m, j ≠ i₀ → j ∈ S00 ∨ j ∈ S11 := by
          intro j hji
          by_cases h0 : (.inr (j, 0) : ChordalBBVVert ℓ m) ∈ U <;>
            by_cases h1 : (.inr (j, 1) : ChordalBBVVert ℓ m) ∈ U
          · right; simp [S11, h0, h1]
          · exfalso
            have hj : j ∈ Ssp := by simp only [Ssp, Finset.mem_filter, Finset.mem_univ, true_and]; intro heq; exact h1 (heq.mp h0)
            rw [hi₀_eq, Finset.mem_singleton] at hj; exact hji hj
          · exfalso
            have hj : j ∈ Ssp := by simp only [Ssp, Finset.mem_filter, Finset.mem_univ, true_and]; intro heq; exact h0 (heq.mpr h1)
            rw [hi₀_eq, Finset.mem_singleton] at hj; exact hji hj
          · left; simp [S00, h0, h1]
        have hi₀_sp : ((.inr (i₀, 0) : ChordalBBVVert ℓ m) ∈ U) ≠
            ((.inr (i₀, 1) : ChordalBBVVert ℓ m) ∈ U) := (Finset.mem_filter.mp hi₀_mem).2
        have hphi_S00 : (S00.card : ℚ) * (lam * (1 + θ) / 2) ≤ ∑ j ∈ S00, phi j := by
          calc (S00.card : ℚ) * (lam * (1 + θ) / 2)
              = ∑ _j ∈ S00, (lam * (1 + θ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ j ∈ S00, phi j := Finset.sum_le_sum fun j hj => by
                have h := (Finset.mem_filter.mp hj).2; exact hphi_00_base j h.1 h.2
        have hphi_S11 : (S11.card : ℚ) * ((1 - lam) * (1 + θ) / 2) ≤ ∑ j ∈ S11, phi j := by
          calc (S11.card : ℚ) * ((1 - lam) * (1 + θ) / 2)
              = ∑ _j ∈ S11, ((1 - lam) * (1 + θ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ j ∈ S11, phi j := Finset.sum_le_sum fun j hj => by
                have h := (Finset.mem_filter.mp hj).2; exact hphi_11_base j h.1 h.2
        have hphi_all_split : ∑ i : Fin m, phi i =
            phi i₀ + (∑ j ∈ S00, phi j) + (∑ j ∈ S11, phi j) := by
          have hd1 : Disjoint S00 S11 := by
            rw [Finset.disjoint_left]; intro j h1 h2
            exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
          have hd2 : i₀ ∉ S00 ∪ S11 := by
            intro hmem
            rcases Finset.mem_union.mp hmem with h | h
            · have := (Finset.mem_filter.mp h).2
              exact hi₀_sp (propext ⟨fun x => (this.1 x).elim, fun x => (this.2 x).elim⟩)
            · have := (Finset.mem_filter.mp h).2
              exact hi₀_sp (propext ⟨fun _ => this.2, fun _ => this.1⟩)
          have hun : insert i₀ (S00 ∪ S11) = Finset.univ := by
            ext j; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
            by_cases hji : j = i₀
            · left; exact hji
            · right; exact hother_class j hji
          rw [← hun, Finset.sum_insert hd2, Finset.sum_union hd1, ← add_assoc]
        -- Helper: connector contribution from `S11 × S00`
        have hconn_11_00 : ∀ a ∈ S11, ∀ b ∈ S00, connPair a b = c00 + 2 * c01 := by
          intro a ha b hb
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hab : a ≠ b := fun h => hb'.1 (h ▸ ha'.1)
          simp [connPair, hab, ha'.1, ha'.2, hb'.1, hb'.2]; ring
        have hcard_sum : (S00.card : ℚ) + (S11.card : ℚ) = (m : ℚ) - 1 := by
          have : S00.card + S11.card = m - 1 := by omega
          have hcast : ((S00.card + S11.card : ℕ) : ℚ) = ((m - 1 : ℕ) : ℚ) := by exact_mod_cast this
          rw [Nat.cast_add, Nat.cast_sub (by omega)] at hcast
          simpa using hcast
        by_cases h0_in : (.inr (i₀, 0) : ChordalBBVVert ℓ m) ∈ U
        · -- Subcase `(1, 0)` at `i₀`
          have h1_out : (.inr (i₀, 1) : ChordalBBVVert ℓ m) ∉ U := fun h =>
            hi₀_sp (propext ⟨fun _ => h, fun _ => h0_in⟩)
          have hphi0 := hphi_10 i₀ h0_in h1_out
          have hconn_0_00 : ∀ b ∈ S00, connPair i₀ b = c00 + c01 := by
            intro b hb
            have hb' := (Finset.mem_filter.mp hb).2
            have hne : i₀ ≠ b := fun h => hb'.1 (h ▸ h0_in)
            simp [connPair, hne, h0_in, h1_out, hb'.1, hb'.2]
          have hconn_11_0 : ∀ a ∈ S11, connPair a i₀ = c01 := by
            intro a ha
            have ha' := (Finset.mem_filter.mp ha).2
            have hne : a ≠ i₀ := fun h => h1_out (h ▸ ha'.2)
            simp [connPair, hne, h0_in, h1_out, ha'.1, ha'.2]
          have hconn_lb : (S00.card : ℚ) * (c00 + c01) + (S11.card : ℚ) * c01 +
              (S11.card : ℚ) * (S00.card : ℚ) * (c00 + 2 * c01) ≤
              ∑ i : Fin m, ∑ j : Fin m, connPair i j := by
            have hsum_i0 : (S00.card : ℚ) * (c00 + c01) ≤ ∑ j : Fin m, connPair i₀ j := by
              calc (S00.card : ℚ) * (c00 + c01)
                  = ∑ j ∈ S00, connPair i₀ j := by
                    rw [Finset.sum_congr rfl fun j hj => hconn_0_00 j hj, Finset.sum_const, nsmul_eq_mul]
                _ ≤ ∑ j : Fin m, connPair i₀ j :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hconn_nn i₀ j)
            have hsum_S11 : (S11.card : ℚ) * c01 + (S11.card : ℚ) * (S00.card : ℚ) * (c00 + 2 * c01) ≤
                ∑ a ∈ S11, ∑ j : Fin m, connPair a j := by
              have hrow : ∀ a ∈ S11, c01 + (S00.card : ℚ) * (c00 + 2 * c01) ≤ ∑ j : Fin m, connPair a j := by
                intro a ha
                have hi0_not : i₀ ∉ S00 := fun h => (Finset.mem_filter.mp h).2.1 h0_in
                have hsub : insert i₀ S00 ⊆ Finset.univ := Finset.subset_univ _
                have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hconn_nn a j)
                rw [Finset.sum_insert hi0_not, hconn_11_0 a ha,
                  Finset.sum_congr rfl fun b hb => hconn_11_00 a ha b hb,
                  Finset.sum_const, nsmul_eq_mul] at hle
                exact hle
              calc (S11.card : ℚ) * c01 + (S11.card : ℚ) * (S00.card : ℚ) * (c00 + 2 * c01)
                  = ∑ _a ∈ S11, (c01 + (S00.card : ℚ) * (c00 + 2 * c01)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]; ring
                _ ≤ ∑ a ∈ S11, ∑ j : Fin m, connPair a j := Finset.sum_le_sum hrow
            have hi0_not11 : i₀ ∉ S11 := fun h => h1_out (Finset.mem_filter.mp h).2.2
            have hsub : insert i₀ S11 ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => ∑ j : Fin m, connPair a j) hsub
              (fun a _ _ => Finset.sum_nonneg fun j _ => hconn_nn a j)
            rw [Finset.sum_insert hi0_not11] at hle
            linarith
          by_cases hS00_0 : S00.card = 0
          · -- All `m - 1` other copies in `S11`
            have hS11_q : (S11.card : ℚ) = (m : ℚ) - 1 := by simp [hS00_0] at hcard_sum; exact hcard_sum
            have hm1_ge2 : (2 : ℚ) ≤ (m : ℚ) - 1 := by
              have : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_ge3
              linarith
            rw [hphi_all_split]
            have h11_ge : 2 * ((1 - lam) * (1 + θ) / 2) ≤ (S11.card : ℚ) * ((1 - lam) * (1 + θ) / 2) := by
              have hnn : 0 ≤ (1 - lam) * (1 + θ) / 2 := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
              exact mul_le_mul_of_nonneg_right (by linarith) hnn
            have hconn_val : (1 + θ) / 2 ≤ (S11.card : ℚ) * c01 := by rw [hS11_q, hc01_mul]
            have hnn0 : 0 ≤ ∑ j ∈ S00, phi j := Finset.sum_nonneg fun j _ => hphi_nn j
            have hnn1 : 0 ≤ (S00.card : ℚ) * (c00 + c01) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
            have hnn2 : 0 ≤ (S11.card : ℚ) * (S00.card : ℚ) * (c00 + 2 * c01) :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith)
            have hnn_θ : 0 ≤ (1 - lam) * θ := mul_nonneg (by linarith) hθ_nonneg
            have hexp : (1 + lam * (1 - θ) / 2) + 2 * ((1 - lam) * (1 + θ) / 2) + (1 + θ) / 2 =
                2 + (1 - lam) / 2 + 3 * ((1 - lam) * θ) / 2 := by ring
            linarith
          · by_cases hS11_0 : S11.card = 0
            · -- All `m - 1` other copies in `S00`
              have hS00_q : (S00.card : ℚ) = (m : ℚ) - 1 := by simp [hS11_0] at hcard_sum; exact hcard_sum
              have hconn_val : (S00.card : ℚ) * (c00 + c01) = 1 := by rw [hS00_q, hc00_add_c01]
              rw [hphi_all_split]
              have hnn0 : 0 ≤ ∑ j ∈ S00, phi j := Finset.sum_nonneg fun j _ => hphi_nn j
              have hnn1 : 0 ≤ ∑ j ∈ S11, phi j := Finset.sum_nonneg fun j _ => hphi_nn j
              have hnn2 : 0 ≤ lam * (1 - θ) / 2 := div_nonneg (mul_nonneg hlam_nn (by linarith)) (by norm_num)
              have hnn3 : 0 ≤ (S11.card : ℚ) * c01 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hc01_pos)
              have hnn4 : 0 ≤ (S11.card : ℚ) * (S00.card : ℚ) * (c00 + 2 * c01) :=
                mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith)
              linarith
            · -- Both `S00.card ≥ 1` and `S11.card ≥ 1`
              have hS00_ge1 : (1 : ℚ) ≤ (S00.card : ℚ) := by exact_mod_cast (by omega : 1 ≤ S00.card)
              have hS11_ge1 : (1 : ℚ) ≤ (S11.card : ℚ) := by exact_mod_cast (by omega : 1 ≤ S11.card)
              have hprod_ge : ((m : ℚ) - 1) - 1 ≤ (S11.card : ℚ) * (S00.card : ℚ) := by
                nlinarith only [hS00_ge1, hS11_ge1, hcard_sum]
              have h1_c : (1 + θ) / 2 ≤ (S00.card : ℚ) * (c00 + c01) + (S11.card : ℚ) * c01 := by
                have : (S00.card : ℚ) * (c00 + c01) + (S11.card : ℚ) * c01 =
                    (S00.card : ℚ) * c00 + ((m : ℚ) - 1) * c01 := by rw [← hcard_sum]; ring
                rw [this, hc01_mul]
                have : 0 ≤ (S00.card : ℚ) * c00 := mul_nonneg (Nat.cast_nonneg _) hc00_nn
                linarith
              have h2_c : (3 + θ) / 4 ≤ (S11.card : ℚ) * (S00.card : ℚ) * (c00 + 2 * c01) := by
                have hm1_ge2 : (2 : ℚ) ≤ (m : ℚ) - 1 := by
                  have : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_ge3
                  linarith
                have h2prod : ((m : ℚ) - 1) ≤ 2 * ((S11.card : ℚ) * (S00.card : ℚ)) := by
                  nlinarith only [hm1_ge2, hprod_ge]
                have hpos_c : 0 ≤ c00 + 2 * c01 := by linarith
                have hmul := mul_le_mul_of_nonneg_right h2prod hpos_c
                rw [hc00_2c01] at hmul
                linarith
              rw [hphi_all_split]
              have hnn0 : 0 ≤ ∑ j ∈ S00, phi j := Finset.sum_nonneg fun j _ => hphi_nn j
              have hnn1 : 0 ≤ ∑ j ∈ S11, phi j := Finset.sum_nonneg fun j _ => hphi_nn j
              have hnn2 : 0 ≤ lam * (1 - θ) / 2 := div_nonneg (mul_nonneg hlam_nn (by linarith)) (by norm_num)
              linarith
        · -- Subcase `(0, 1)` at `i₀`
          have h1_in : (.inr (i₀, 1) : ChordalBBVVert ℓ m) ∈ U := by
            by_contra h1'; exact hi₀_sp (propext ⟨fun h => (h0_in h).elim, fun h => (h1' h).elim⟩)
          have hphi0 := hphi_01 i₀ h0_in h1_in
          have hconn_0_00 : ∀ b ∈ S00, connPair i₀ b = c01 := by
            intro b hb
            have hb' := (Finset.mem_filter.mp hb).2
            have hne : i₀ ≠ b := fun h => hb'.2 (h ▸ h1_in)
            simp [connPair, hne, h0_in, h1_in, hb'.1, hb'.2]
          have hconn_11_0 : ∀ a ∈ S11, connPair a i₀ = c00 + c01 := by
            intro a ha
            have ha' := (Finset.mem_filter.mp ha).2
            have hne : a ≠ i₀ := fun h => h0_in (h ▸ ha'.1)
            simp [connPair, hne, h0_in, h1_in, ha'.1, ha'.2]
          have hconn_lb : (S00.card : ℚ) * c01 + (S11.card : ℚ) * (c00 + c01) +
              (S11.card : ℚ) * (S00.card : ℚ) * (c00 + 2 * c01) ≤
              ∑ i : Fin m, ∑ j : Fin m, connPair i j := by
            have hsum_i0 : (S00.card : ℚ) * c01 ≤ ∑ j : Fin m, connPair i₀ j := by
              calc (S00.card : ℚ) * c01
                  = ∑ j ∈ S00, connPair i₀ j := by
                    rw [Finset.sum_congr rfl fun j hj => hconn_0_00 j hj, Finset.sum_const, nsmul_eq_mul]
                _ ≤ ∑ j : Fin m, connPair i₀ j :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hconn_nn i₀ j)
            have hsum_S11 : (S11.card : ℚ) * (c00 + c01) + (S11.card : ℚ) * (S00.card : ℚ) * (c00 + 2 * c01) ≤
                ∑ a ∈ S11, ∑ j : Fin m, connPair a j := by
              have hrow : ∀ a ∈ S11, (c00 + c01) + (S00.card : ℚ) * (c00 + 2 * c01) ≤ ∑ j : Fin m, connPair a j := by
                intro a ha
                have hi0_not : i₀ ∉ S00 := fun h => (Finset.mem_filter.mp h).2.2 h1_in
                have hsub : insert i₀ S00 ⊆ Finset.univ := Finset.subset_univ _
                have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hconn_nn a j)
                rw [Finset.sum_insert hi0_not, hconn_11_0 a ha,
                  Finset.sum_congr rfl fun b hb => hconn_11_00 a ha b hb,
                  Finset.sum_const, nsmul_eq_mul] at hle
                exact hle
              calc (S11.card : ℚ) * (c00 + c01) + (S11.card : ℚ) * (S00.card : ℚ) * (c00 + 2 * c01)
                  = ∑ _a ∈ S11, ((c00 + c01) + (S00.card : ℚ) * (c00 + 2 * c01)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]; ring
                _ ≤ ∑ a ∈ S11, ∑ j : Fin m, connPair a j := Finset.sum_le_sum hrow
            have hi0_not11 : i₀ ∉ S11 := fun h => h0_in (Finset.mem_filter.mp h).2.1
            have hsub : insert i₀ S11 ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => ∑ j : Fin m, connPair a j) hsub
              (fun a _ _ => Finset.sum_nonneg fun j _ => hconn_nn a j)
            rw [Finset.sum_insert hi0_not11] at hle
            linarith
          by_cases hS11_0 : S11.card = 0
          · -- All `m - 1` other copies in `S00`
            have hS00_q : (S00.card : ℚ) = (m : ℚ) - 1 := by simp [hS11_0] at hcard_sum; exact hcard_sum
            have hm1_ge2 : (2 : ℚ) ≤ (m : ℚ) - 1 := by
              have : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_ge3
              linarith
            rw [hphi_all_split]
            have h00_ge : 2 * (lam * (1 + θ) / 2) ≤ (S00.card : ℚ) * (lam * (1 + θ) / 2) := by
              have hnn : 0 ≤ lam * (1 + θ) / 2 := div_nonneg (mul_nonneg hlam_nn (by linarith)) (by norm_num)
              exact mul_le_mul_of_nonneg_right (by linarith) hnn
            have hconn_val : (1 + θ) / 2 ≤ (S00.card : ℚ) * c01 := by rw [hS00_q, hc01_mul]
            have hnn1 : 0 ≤ ∑ j ∈ S11, phi j := Finset.sum_nonneg fun j _ => hphi_nn j
            have hnn2 : 0 ≤ (S11.card : ℚ) * (c00 + c01) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
            have hnn3 : 0 ≤ (S11.card : ℚ) * (S00.card : ℚ) * (c00 + 2 * c01) :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith)
            have hnn_θ : 0 ≤ lam * θ := mul_nonneg hlam_nn hθ_nonneg
            have hexp : (1 + (1 - lam) * (1 - θ) / 2) + 2 * (lam * (1 + θ) / 2) + (1 + θ) / 2 =
                2 + lam / 2 + 3 * (lam * θ) / 2 := by ring
            linarith
          · by_cases hS00_0 : S00.card = 0
            · -- All `m - 1` other copies in `S11`
              have hS11_q : (S11.card : ℚ) = (m : ℚ) - 1 := by simp [hS00_0] at hcard_sum; exact hcard_sum
              have hconn_val : (S11.card : ℚ) * (c00 + c01) = 1 := by rw [hS11_q, hc00_add_c01]
              rw [hphi_all_split]
              have hnn0 : 0 ≤ ∑ j ∈ S00, phi j := Finset.sum_nonneg fun j _ => hphi_nn j
              have hnn1 : 0 ≤ ∑ j ∈ S11, phi j := Finset.sum_nonneg fun j _ => hphi_nn j
              have hnn2 : 0 ≤ (1 - lam) * (1 - θ) / 2 := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
              have hnn3 : 0 ≤ (S00.card : ℚ) * c01 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hc01_pos)
              have hnn4 : 0 ≤ (S11.card : ℚ) * (S00.card : ℚ) * (c00 + 2 * c01) :=
                mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith)
              linarith
            · -- Both `S00.card ≥ 1` and `S11.card ≥ 1`
              have hS00_ge1 : (1 : ℚ) ≤ (S00.card : ℚ) := by exact_mod_cast (by omega : 1 ≤ S00.card)
              have hS11_ge1 : (1 : ℚ) ≤ (S11.card : ℚ) := by exact_mod_cast (by omega : 1 ≤ S11.card)
              have hprod_ge : ((m : ℚ) - 1) - 1 ≤ (S11.card : ℚ) * (S00.card : ℚ) := by
                nlinarith only [hS00_ge1, hS11_ge1, hcard_sum]
              have h1_c : (1 + θ) / 2 ≤ (S00.card : ℚ) * c01 + (S11.card : ℚ) * (c00 + c01) := by
                have : (S00.card : ℚ) * c01 + (S11.card : ℚ) * (c00 + c01) =
                    (S11.card : ℚ) * c00 + ((m : ℚ) - 1) * c01 := by rw [← hcard_sum]; ring
                rw [this, hc01_mul]
                have : 0 ≤ (S11.card : ℚ) * c00 := mul_nonneg (Nat.cast_nonneg _) hc00_nn
                linarith
              have h2_c : (3 + θ) / 4 ≤ (S11.card : ℚ) * (S00.card : ℚ) * (c00 + 2 * c01) := by
                have hm1_ge2 : (2 : ℚ) ≤ (m : ℚ) - 1 := by
                  have : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_ge3
                  linarith
                have h2prod : ((m : ℚ) - 1) ≤ 2 * ((S11.card : ℚ) * (S00.card : ℚ)) := by
                  nlinarith only [hm1_ge2, hprod_ge]
                have hpos_c : 0 ≤ c00 + 2 * c01 := by linarith
                have hmul := mul_le_mul_of_nonneg_right h2prod hpos_c
                rw [hc00_2c01] at hmul
                linarith
              rw [hphi_all_split]
              have hnn0 : 0 ≤ ∑ j ∈ S00, phi j := Finset.sum_nonneg fun j _ => hphi_nn j
              have hnn1 : 0 ≤ ∑ j ∈ S11, phi j := Finset.sum_nonneg fun j _ => hphi_nn j
              have hnn2 : 0 ≤ (1 - lam) * (1 - θ) / 2 := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
              linarith
      -- Case 3: `0` split copies (`Ssp.card = 0`, so `S00 ∪ S11 = univ`)
      · have hsp0 : Ssp.card = 0 := by omega
        have hno_split : ∀ i : Fin m,
            ((.inr (i, 0) : ChordalBBVVert ℓ m) ∈ U) = ((.inr (i, 1) : ChordalBBVVert ℓ m) ∈ U) := by
          intro i
          by_contra hne
          have hi : i ∈ Ssp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
          rw [Finset.card_eq_zero.mp hsp0] at hi
          exact Finset.notMem_empty i hi
        exact chordalBBV_cut_case_no_split hℓ hm_ge3 U hUne hUnu θ lam c00 c01
          hθ_nonneg hθ_le_one h1θ_eq hc00_nn hc01_pos hc00_2c01 rfl hlam_nn hlam_le1
          phi connPair hphi_00_base hphi_00_ne hphi_11_base hphi_11_pr
          hconn_nn hconn_sum_nn
          (fun a b ha0 ha1 hb0 hb1 => by
            have hab : a ≠ b := fun h => hb0 (h ▸ ha0)
            simp [connPair, hab, ha0, ha1, hb0, hb1]; ring)
          hno_split
  · induction e using Sym2.ind with | _ x y => exact (hbounds x y).2

/-- **Theorem 3.1 (Exact `iff` Chordal BBV Fractional-Hamiltonicity Phase Transition)**:
For EVERY `ℓ ≥ 1` and `m ≥ 2 * ℓ + 1`, the non-Hamiltonian chordal BBV graph `ChordalBBV ℓ m`
is fractionally Hamiltonian (`∃ f, IsSEPPolytope (ChordalBBV ℓ m) f`) IF AND ONLY IF `m ≤ 4 * ℓ`. -/
theorem theorem3_1_chordal_bbv_sep_iff {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 2 * ℓ + 1 ≤ m) :
    (∃ f : Sym2 (ChordalBBVVert ℓ m) → ℚ, IsSEPPolytope (ChordalBBV ℓ m) f) ↔ m ≤ 4 * ℓ := by
  constructor
  · intro hsep
    by_contra hgt
    exact chordalBBV_not_sep_feasible hℓ (by omega) hsep
  · intro hle
    exact ⟨chordalBBVPrimal ℓ m, chordalBBV_sep_feasible hℓ hm hle⟩

/-- Concrete benchmark instances from `m1-report.md` §3.1:
- `ChordalBBV 2 5` (`n = 37, m = 5 ≤ 8`): non-Hamiltonian yet fractionally Hamiltonian;
- `ChordalBBV 1 5` (`n = 36, m = 5 > 4`): NOT fractionally Hamiltonian (`OPT_SEP ≥ 145/4 > 36`);
- `ChordalBBV 2 9` (`n = 65, m = 9 > 8`): NOT fractionally Hamiltonian (`OPT_SEP ≥ 261/4 > 65`). -/
theorem chordalBBV_benchmark_instances :
    (Fintype.card (ChordalBBVVert 2 5) = 37 ∧ ¬(ChordalBBV 2 5).IsHamiltonian ∧
      ∃ f, IsSEPPolytope (ChordalBBV 2 5) f) ∧
    (Fintype.card (ChordalBBVVert 1 5) = 36 ∧ ¬(ChordalBBV 1 5).IsHamiltonian ∧
      (¬∃ f, IsSEPPolytope (ChordalBBV 1 5) f) ∧
      ∀ f, IsUnboundedSEP (ChordalBBV 1 5) f → (145 : ℚ) / 4 ≤ totalWeight (ChordalBBV 1 5) f) ∧
    (Fintype.card (ChordalBBVVert 2 9) = 65 ∧ ¬(ChordalBBV 2 9).IsHamiltonian ∧
      (¬∃ f, IsSEPPolytope (ChordalBBV 2 9) f) ∧
      ∀ f, IsUnboundedSEP (ChordalBBV 2 9) f → (261 : ℚ) / 4 ≤ totalWeight (ChordalBBV 2 9) f) := by
  refine ⟨⟨by rw [card_chordalBBVVert], chordalBBV_not_isHamiltonian (by decide) (by decide),
            (theorem3_1_chordal_bbv_sep_iff (by decide) (by decide)).mpr (by decide)⟩,
          ⟨by rw [card_chordalBBVVert], chordalBBV_not_isHamiltonian (by decide) (by decide),
            chordalBBV_not_sep_feasible (by decide) (by decide), fun f hf => by
              have h := chordalBBV_sep_dual_lower_bound (ℓ := 1) (m := 5) (by decide) hf
              norm_num at h; exact h⟩,
          ⟨by rw [card_chordalBBVVert], chordalBBV_not_isHamiltonian (by decide) (by decide),
            chordalBBV_not_sep_feasible (by decide) (by decide), fun f hf => by
              have h := chordalBBV_sep_dual_lower_bound (ℓ := 2) (m := 9) (by decide) hf
              norm_num at h; exact h⟩⟩

end ChordalBBVPrimal

/-! ## General BBV Family `bbvLGraph ℓ m`: Universal Fractional Hamiltonicity -/

section BBVLFractionalHamiltonicity

/-- Bit extraction for an 8-bit subset mask `mask : Fin 256`. -/
def bit8 (mask : Fin 256) (v : Fin 8) : Bool :=
  (mask.val >>> v.val) % 2 == 1

/-- Intra-copy primal edge weight on `bbvGadgetL` scaled by `2` to `ℕ`. -/
def bbvLWLocNum (u v : Fin 8) : ℕ :=
  let a := min u.val v.val
  let b := max u.val v.val
  if (a = 2 ∧ b = 7) ∨ (a = 3 ∧ b = 7) ∨ (a = 4 ∧ b = 6) ∨ (a = 5 ∧ b = 6) then 2
  else if (a = 0 ∧ b = 3) ∨ (a = 0 ∧ b = 4) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 5) ∨
          (a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 4) then 1
  else 0

private theorem bbvLWLocNum_symm (u v : Fin 8) : bbvLWLocNum u v = bbvLWLocNum v u := by
  revert u v; decide

private theorem bbvLWLocNum_supp (u v : Fin 8) (h : ¬bbvGadgetL.Adj u v) :
    bbvLWLocNum u v = 0 := by
  revert u v h; decide

private theorem bbvLWLocNum_le_two (u v : Fin 8) : bbvLWLocNum u v ≤ 2 := by
  revert u v; decide

private theorem bbvLWLocNum_row_sum (u : Fin 8) :
    (∑ v : Fin 8, bbvLWLocNum u v) = if u = 0 ∨ u = 1 then 2 else 4 := by
  revert u; decide

/-- Local intra-copy cut weight scaled by `2` on `bbvGadgetL`. -/
def bbvLLocalCut2 (mask : Fin 256) : ℕ :=
  ∑ u : Fin 8, ∑ v : Fin 8, if bit8 mask u && !bit8 mask v then bbvLWLocNum u v else 0

private def bbvLLocalCut2Bits (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : ℕ :=
  let f : Fin 8 → Bool := fun x => match x with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7
  ∑ u : Fin 8, ∑ v : Fin 8, if f u && !f v then bbvLWLocNum u v else 0

private theorem bbvLLocalCut2_eq_bits (mask : Fin 256) :
    bbvLLocalCut2 mask = bbvLLocalCut2Bits (bit8 mask 0) (bit8 mask 1) (bit8 mask 2)
      (bit8 mask 3) (bit8 mask 4) (bit8 mask 5) (bit8 mask 6) (bit8 mask 7) := by
  dsimp only [bbvLLocalCut2, bbvLLocalCut2Bits]
  let f : Fin 8 → Bool := fun x => match x with
    | 0 => bit8 mask 0 | 1 => bit8 mask 1 | 2 => bit8 mask 2 | 3 => bit8 mask 3
    | 4 => bit8 mask 4 | 5 => bit8 mask 5 | 6 => bit8 mask 6 | 7 => bit8 mask 7
  have hf : ∀ x : Fin 8, bit8 mask x = f x := fun x => by fin_cases x <;> rfl
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [hf u, hf v]

private theorem bbvLLocalCut2Bits_same_nonconst :
    ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool),
      b0 = b1 →
      (b0 || b1 || b2 || b3 || b4 || b5 || b6 || b7) = true →
      (b0 && b1 && b2 && b3 && b4 && b5 && b6 && b7) = false →
      4 ≤ bbvLLocalCut2Bits b0 b1 b2 b3 b4 b5 b6 b7 := by
  decide

private theorem bbvLLocalCut2Bits_diff :
    ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool),
      b0 ≠ b1 → 2 ≤ bbvLLocalCut2Bits b0 b1 b2 b3 b4 b5 b6 b7 := by
  decide

private def getBit8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Fin 8 → Bool
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7

private theorem bool8_or_of_mem :
    ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (u : Fin 8),
      getBit8 b0 b1 b2 b3 b4 b5 b6 b7 u = true →
      (b0 || b1 || b2 || b3 || b4 || b5 || b6 || b7) = true := by
  decide

private theorem bool8_and_of_mem :
    ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (v : Fin 8),
      getBit8 b0 b1 b2 b3 b4 b5 b6 b7 v = false →
      (b0 && b1 && b2 && b3 && b4 && b5 && b6 && b7) = false := by
  decide

private theorem bbvLLocalCut2_same_nonconst (mask : Fin 256)
    (hsame : bit8 mask 0 = bit8 mask 1)
    (hexT : ∃ u : Fin 8, bit8 mask u = true) (hexF : ∃ v : Fin 8, bit8 mask v = false) :
    4 ≤ bbvLLocalCut2 mask := by
  rw [bbvLLocalCut2_eq_bits]
  apply bbvLLocalCut2Bits_same_nonconst _ _ _ _ _ _ _ _ hsame
  · obtain ⟨u, hu⟩ := hexT
    apply bool8_or_of_mem _ _ _ _ _ _ _ _ u
    have hEq : getBit8 (bit8 mask 0) (bit8 mask 1) (bit8 mask 2) (bit8 mask 3)
        (bit8 mask 4) (bit8 mask 5) (bit8 mask 6) (bit8 mask 7) u = bit8 mask u := by
      fin_cases u <;> rfl
    rw [hEq]; exact hu
  · obtain ⟨v, hv⟩ := hexF
    apply bool8_and_of_mem _ _ _ _ _ _ _ _ v
    have hEq : getBit8 (bit8 mask 0) (bit8 mask 1) (bit8 mask 2) (bit8 mask 3)
        (bit8 mask 4) (bit8 mask 5) (bit8 mask 6) (bit8 mask 7) v = bit8 mask v := by
      fin_cases v <;> rfl
    rw [hEq]; exact hv

private theorem bbvLLocalCut2_diff (mask : Fin 256) (hdiff : bit8 mask 0 ≠ bit8 mask 1) :
    2 ≤ bbvLLocalCut2 mask := by
  rw [bbvLLocalCut2_eq_bits]
  exact bbvLLocalCut2Bits_diff _ _ _ _ _ _ _ _ hdiff

private theorem bbvL_encode_mask (P : Fin 8 → Bool) :
    ∃ mask : Fin 256, ∀ v : Fin 8, bit8 mask v = P v := by
  let val := ∑ v : Fin 8, if P v then 2 ^ v.val else 0
  have hlt : val < 256 := by
    have hle : val ≤ ∑ v : Fin 8, 2 ^ v.val :=
      Finset.sum_le_sum fun v _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
    have hsum : (∑ v : Fin 8, 2 ^ v.val) = 255 := by decide
    omega
  refine ⟨⟨val, hlt⟩, fun v => ?_⟩
  have hbit : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (v : Fin 8),
      let P' : Fin 8 → Bool := fun x => match x with
        | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7
      (((∑ x : Fin 8, if P' x then 2 ^ x.val else 0) >>> v.val) % 2 == 1) = P' v := by
    decide
  let P' : Fin 8 → Bool := fun x => match x with
    | 0 => P 0 | 1 => P 1 | 2 => P 2 | 3 => P 3
    | 4 => P 4 | 5 => P 5 | 6 => P 6 | 7 => P 7
  have hP' : ∀ x : Fin 8, P x = P' x := fun x => by fin_cases x <;> rfl
  dsimp only [bit8, val]
  simp_rw [hP']
  exact hbit (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) (P 7) v

/-- Symmetric primal edge weighting on `bbvLGraph ℓ m` (`ℓ ≥ 1, m ≥ 2*ℓ + 1`).
Note that same-copy port edges `(0_i, 1_i)` receive weight `0` to avoid leaking cut weight
on `∂(V(L_i))`. -/
def bbvLPrimalW (ℓ m : ℕ) : BBVLVert ℓ m → BBVLVert ℓ m → ℚ
  | .inl _, .inl _ => 0
  | .inl _, .inr (_, v) => if v = 0 ∨ v = 1 then 1 / (m : ℚ) else 0
  | .inr (_, u), .inl _ => if u = 0 ∨ u = 1 then 1 / (m : ℚ) else 0
  | .inr (i, u), .inr (j, v) =>
      if i = j then (bbvLWLocNum u v : ℚ) / 2
      else if (u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1) then
        ((m : ℚ) - (ℓ : ℚ)) / (2 * (m : ℚ) * ((m : ℚ) - 1))
      else 0

theorem bbvLPrimalW_symm (ℓ m : ℕ) (x y : BBVLVert ℓ m) :
    bbvLPrimalW ℓ m x y = bbvLPrimalW ℓ m y x := by
  cases x with
  | inl _ => cases y <;> rfl
  | inr p₁ =>
    cases y with
    | inl _ => rfl
    | inr p₂ =>
      rcases p₁ with ⟨i, u⟩; rcases p₂ with ⟨j, v⟩
      dsimp only [bbvLPrimalW]
      by_cases hij : i = j
      · subst hij; simp [bbvLWLocNum_symm u v]
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte, and_comm]

theorem bbvLPrimalW_supp (ℓ m : ℕ) (x y : BBVLVert ℓ m)
    (h : ¬(bbvLGraph ℓ m).Adj x y) : bbvLPrimalW ℓ m x y = 0 := by
  cases x with
  | inl _ =>
    cases y with
    | inl _ => rfl
    | inr _ => exact (h trivial).elim
  | inr p₁ =>
    cases y with
    | inl _ => exact (h trivial).elim
    | inr p₂ =>
      rcases p₁ with ⟨i, u⟩; rcases p₂ with ⟨j, v⟩
      dsimp only [bbvLPrimalW]
      by_cases hij : i = j
      · subst hij
        have hL : ¬bbvGadgetL.Adj u v := fun hadj => by
          apply h; change bbvLAdj ℓ m (.inr (i, u)) (.inr (i, v))
          simp [bbvLAdj, hadj]
        simp [bbvLWLocNum_supp u v hL]
      · have hnp : ¬((u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1)) := by
          simpa [bbvLGraph, bbvLAdj, hij] using h
        simp [hij, hnp]

/-- Explicit primal `SEP` vector `f : Sym2 (BBVLVert ℓ m) → ℚ` for `bbvLGraph ℓ m`. -/
def bbvLPrimal (ℓ m : ℕ) : Sym2 (BBVLVert ℓ m) → ℚ :=
  sym2Weight (bbvLPrimalW ℓ m) (bbvLPrimalW_symm ℓ m)

/-- **Theorem 3.1 (General BBV Fractional Hamiltonicity)**:
For EVERY `ℓ ≥ 1` and `m ≥ 2 * ℓ + 1` (with NO upper threshold on `m`), BBV's general
non-Hamiltonian graph `bbvLGraph ℓ m` is fractionally Hamiltonian (`IsSEPPolytope`). -/
theorem theorem3_1_bbvLGraph_sep_feasible {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 2 * ℓ + 1 ≤ m) :
    IsSEPPolytope (bbvLGraph ℓ m) (bbvLPrimal ℓ m) := by
  have hm_ge3 : 3 ≤ m := by omega
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℚ) < (m : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_ge3
    linarith
  have hℓ_lt_m : (ℓ : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : ℓ < m)
  let wConn : ℚ := ((m : ℚ) - (ℓ : ℚ)) / (2 * (m : ℚ) * ((m : ℚ) - 1))
  have hwConn_pos : 0 < wConn := by
    dsimp only [wConn]; exact div_pos (by linarith) (by positivity)
  have hbounds : ∀ x y : BBVLVert ℓ m, 0 ≤ bbvLPrimalW ℓ m x y ∧ bbvLPrimalW ℓ m x y ≤ 1 := by
    intro x y
    cases x with
    | inl _ =>
      cases y with
      | inl _ => simp [bbvLPrimalW]
      | inr py =>
        dsimp only [bbvLPrimalW]
        split_ifs
        · exact ⟨by positivity, by rw [div_le_one hm_pos]; linarith [show (3 : ℚ) ≤ (m : ℚ) by exact_mod_cast hm_ge3]⟩
        · exact ⟨le_rfl, by norm_num⟩
    | inr px =>
      rcases px with ⟨i, u⟩
      cases y with
      | inl _ =>
        dsimp only [bbvLPrimalW]
        split_ifs
        · exact ⟨by positivity, by rw [div_le_one hm_pos]; linarith [show (3 : ℚ) ≤ (m : ℚ) by exact_mod_cast hm_ge3]⟩
        · exact ⟨le_rfl, by norm_num⟩
      | inr py =>
        rcases py with ⟨j, v⟩
        dsimp only [bbvLPrimalW]
        split_ifs with hij hp
        · have h2 : (bbvLWLocNum u v : ℚ) ≤ 2 := by exact_mod_cast bbvLWLocNum_le_two u v
          exact ⟨by positivity, by linarith⟩
        · refine ⟨le_of_lt hwConn_pos, ?_⟩
          rw [div_le_one (by positivity)]
          have : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_ge3
          have : (0 : ℚ) ≤ (ℓ : ℚ) := Nat.cast_nonneg _
          nlinarith
        · exact ⟨le_rfl, by norm_num⟩
  have hdeg2 : ∀ z : BBVLVert ℓ m, fracDeg (bbvLGraph ℓ m) (bbvLPrimal ℓ m) z = 2 := by
    intro z
    rw [bbvLPrimal, fracDeg_sym2Weight _ _ (bbvLPrimalW_supp ℓ m)]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    cases z with
    | inl k =>
      have h0 : (∑ k' : Fin ℓ, bbvLPrimalW ℓ m (.inl k) (.inl k')) = 0 := by simp [bbvLPrimalW]
      rw [h0, zero_add]
      have hcopy : ∀ i : Fin m, (∑ v : Fin 8, bbvLPrimalW ℓ m (.inl k) (.inr (i, v))) = 2 / (m : ℚ) := by
        intro i; rw [Fin.sum_univ_eight]; dsimp only [bbvLPrimalW]
        simp only [Fin.reduceEq, or_false, or_true, ↓reduceIte, add_zero]
        ring
      simp_rw [hcopy]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm_ne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
      field_simp
    | inr p =>
      rcases p with ⟨i, u⟩
      have hapex : (∑ k : Fin ℓ, bbvLPrimalW ℓ m (.inr (i, u)) (.inl k)) =
          if u = 0 ∨ u = 1 then (ℓ : ℚ) / (m : ℚ) else 0 := by
        dsimp only [bbvLPrimalW]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        split_ifs <;> ring
      have hsame : (∑ v : Fin 8, bbvLPrimalW ℓ m (.inr (i, u)) (.inr (i, v))) =
          if u = 0 ∨ u = 1 then 1 else 2 := by
        dsimp only [bbvLPrimalW]
        simp only [↓reduceIte, ← Finset.sum_div, ← Nat.cast_sum, bbvLWLocNum_row_sum u]
        split_ifs <;> norm_num
      have hother : ∀ j : Fin m, j ≠ i →
          (∑ v : Fin 8, bbvLPrimalW ℓ m (.inr (i, u)) (.inr (j, v))) =
          if u = 0 ∨ u = 1 then 2 * wConn else 0 := by
        intro j hji
        have hij : i ≠ j := Ne.symm hji
        rw [Fin.sum_univ_eight]; dsimp only [bbvLPrimalW, wConn]
        simp only [hij, ↓reduceIte]
        by_cases hu : u = 0 ∨ u = 1
        · simp only [hu, true_and, Fin.reduceEq, or_false, or_true, ↓reduceIte, add_zero]
          ring
        · simp [hu]
      rw [hapex, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hsame]
      have herase : (∑ j ∈ Finset.univ.erase i,
          ∑ v : Fin 8, bbvLPrimalW ℓ m (.inr (i, u)) (.inr (j, v))) =
          ((m : ℚ) - 1) * (if u = 0 ∨ u = 1 then 2 * wConn else 0) := by
        rw [Finset.sum_congr rfl fun j hj => hother j (Finset.ne_of_mem_erase hj),
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
        simp
      rw [herase]
      split_ifs
      · dsimp only [wConn]
        have hm_ne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
        have hm1_ne : (m : ℚ) - 1 ≠ 0 := ne_of_gt hm1_pos
        field_simp; ring
      · ring
  refine ⟨⟨⟨fun e _ => ?_, fun U hUne hUnu => ?_⟩, fun e _ => ?_⟩, hdeg2⟩
  · induction e using Sym2.ind with | _ x y => exact (hbounds x y).1
  · classical
    rw [bbvLPrimal, cutWeight_sym2Weight _ _ (bbvLPrimalW_supp ℓ m)]
    have hnn : ∀ x y : BBVLVert ℓ m,
        0 ≤ (if x ∈ U ∧ y ∉ U then bbvLPrimalW ℓ m x y else 0) := fun x y => by
      split_ifs; exact (hbounds x y).1; exact le_rfl
    let locCut (i : Fin m) : ℚ :=
      ∑ u : Fin 8, ∑ v : Fin 8,
        if (.inr (i, u) : BBVLVert ℓ m) ∈ U ∧ (.inr (i, v) : BBVLVert ℓ m) ∉ U
        then (bbvLWLocNum u v : ℚ) / 2 else 0
    have hlocCut_ge : ∀ i : Fin m, ∃ mask : Fin 256,
        (∀ v : Fin 8, bit8 mask v = decide ((.inr (i, v) : BBVLVert ℓ m) ∈ U)) ∧
        locCut i = (bbvLLocalCut2 mask : ℚ) / 2 := by
      intro i
      obtain ⟨mask, hmask⟩ := bbvL_encode_mask (fun v : Fin 8 => decide ((.inr (i, v) : BBVLVert ℓ m) ∈ U))
      refine ⟨mask, hmask, ?_⟩
      dsimp only [locCut, bbvLLocalCut2]
      have hdiv : ∀ u v : Fin 8,
          (if (.inr (i, u) : BBVLVert ℓ m) ∈ U ∧ (.inr (i, v) : BBVLVert ℓ m) ∉ U
           then (bbvLWLocNum u v : ℚ) / 2 else 0) =
          (if (.inr (i, u) : BBVLVert ℓ m) ∈ U ∧ (.inr (i, v) : BBVLVert ℓ m) ∉ U
           then (bbvLWLocNum u v : ℚ) else 0) / 2 := fun u v => by
        split_ifs <;> ring
      simp_rw [hdiv, ← Finset.sum_div]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hcond : (bit8 mask u && !bit8 mask v) = true ↔
          (.inr (i, u) : BBVLVert ℓ m) ∈ U ∧ (.inr (i, v) : BBVLVert ℓ m) ∉ U := by
        rw [hmask u, hmask v]
        by_cases hu : (.inr (i, u) : BBVLVert ℓ m) ∈ U <;>
          by_cases hv : (.inr (i, v) : BBVLVert ℓ m) ∈ U <;> simp [hu, hv]
      by_cases h : (.inr (i, u) : BBVLVert ℓ m) ∈ U ∧ (.inr (i, v) : BBVLVert ℓ m) ∉ U
      · simp [h, (hcond).mpr h]
      · have hf : (bit8 mask u && !bit8 mask v) = false := by
          cases hb : (bit8 mask u && !bit8 mask v)
          · rfl
          · exact (h (hcond.mp hb)).elim
        simp [h, hf]
    have hlocCut_nn : ∀ i : Fin m, 0 ≤ locCut i := fun i => by
      obtain ⟨mask, _, hEq⟩ := hlocCut_ge i; rw [hEq]; positivity
    -- Decompose total cut weight into `∑ i, locCut i + extCut`
    let extW (x y : BBVLVert ℓ m) : ℚ :=
      match x, y with
      | .inr (i, _), .inr (j, _) => if i = j then 0 else bbvLPrimalW ℓ m x y
      | _, _ => bbvLPrimalW ℓ m x y
    have hcut_split :
        (∑ x : BBVLVert ℓ m, ∑ y : BBVLVert ℓ m,
          if x ∈ U ∧ y ∉ U then bbvLPrimalW ℓ m x y else 0) =
        (∑ i : Fin m, locCut i) +
        (∑ x : BBVLVert ℓ m, ∑ y : BBVLVert ℓ m,
          if x ∈ U ∧ y ∉ U then extW x y else 0) := by
      have hpoint : ∀ x y : BBVLVert ℓ m,
          (if x ∈ U ∧ y ∉ U then bbvLPrimalW ℓ m x y else 0) =
          (match x, y with
           | .inr (i, u), .inr (j, v) =>
             if i = j then (if x ∈ U ∧ y ∉ U then (bbvLWLocNum u v : ℚ) / 2 else 0) else 0
           | _, _ => 0) +
          (if x ∈ U ∧ y ∉ U then extW x y else 0) := by
        intro x y
        cases x with
        | inl _ => simp [extW]
        | inr p₁ =>
          rcases p₁ with ⟨i, u⟩
          cases y with
          | inl _ => simp [extW]
          | inr p₂ =>
            rcases p₂ with ⟨j, v⟩
            by_cases hij : i = j
            · subst hij; simp [extW, bbvLPrimalW]
            · simp [extW, hij]
      simp_rw [hpoint, Finset.sum_add_distrib]
      congr 1
      rw [Fintype.sum_sum_type]
      simp only [Finset.sum_const_zero, zero_add]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Fintype.sum_sum_type, Finset.sum_const_zero, zero_add, Fintype.sum_prod_type]
      dsimp only [locCut]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hite : ∀ j : Fin m,
          (∑ v : Fin 8,
            if i = j then
              if (.inr (i, u) : BBVLVert ℓ m) ∈ U ∧ (.inr (j, v) : BBVLVert ℓ m) ∉ U
              then (bbvLWLocNum u v : ℚ) / 2 else 0
            else 0) =
          if j = i then
            ∑ v : Fin 8,
              if (.inr (i, u) : BBVLVert ℓ m) ∈ U ∧ (.inr (i, v) : BBVLVert ℓ m) ∉ U
              then (bbvLWLocNum u v : ℚ) / 2 else 0
          else 0 := by
        intro j; by_cases hji : j = i
        · subst hji; simp
        · have hij : i ≠ j := Ne.symm hji; simp [hji, hij]
      simp_rw [hite]
      rw [Finset.sum_ite_eq' Finset.univ i]; simp
    rw [hcut_split]
    have hext_nn : ∀ x y : BBVLVert ℓ m, 0 ≤ if x ∈ U ∧ y ∉ U then extW x y else 0 := by
      intro x y
      split_ifs
      · cases x with
        | inl _ => exact (hbounds _ _).1
        | inr p₁ =>
          cases y with
          | inl _ => exact (hbounds _ _).1
          | inr p₂ => dsimp only [extW]; split_ifs; exact le_rfl; exact (hbounds _ _).1
      · exact le_rfl
    have hext_sum_nn : 0 ≤ ∑ x : BBVLVert ℓ m, ∑ y : BBVLVert ℓ m,
        if x ∈ U ∧ y ∉ U then extW x y else 0 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hext_nn x y
    -- Case A: some copy splits `0_i` and `1_i`
    by_cases hsp : ∃ i : Fin m,
        ((.inr (i, 0) : BBVLVert ℓ m) ∈ U) ≠ ((.inr (i, 1) : BBVLVert ℓ m) ∈ U)
    · obtain ⟨i₀, hi₀⟩ := hsp
      have hloc_i0 : 1 ≤ locCut i₀ := by
        obtain ⟨mask, hmask, hEq⟩ := hlocCut_ge i₀
        have hdiff : bit8 mask 0 ≠ bit8 mask 1 := by
          rw [hmask 0, hmask 1]
          intro h; apply hi₀; exact propext (decide_eq_decide.mp h)
        have h2 := bbvLLocalCut2_diff mask hdiff
        have hq : (2 : ℚ) ≤ (bbvLLocalCut2 mask : ℚ) := by exact_mod_cast h2
        rw [hEq]; linarith
      have hloc_sum : 1 ≤ ∑ i : Fin m, locCut i :=
        le_trans hloc_i0 (Finset.single_le_sum (fun i _ => hlocCut_nn i) (Finset.mem_univ i₀))
      -- One of `pIn = (i₀, 0/1) ∈ U` and `pOut = (i₀, 1/0) ∉ U` crosses EVERY external port/apex!
      have hex_ports : ∃ a b : Fin 8, (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧
          (.inr (i₀, a) : BBVLVert ℓ m) ∈ U ∧ (.inr (i₀, b) : BBVLVert ℓ m) ∉ U := by
        by_cases h0 : (.inr (i₀, 0) : BBVLVert ℓ m) ∈ U
        · refine ⟨0, 1, Or.inl rfl, Or.inr rfl, h0, fun h1 => hi₀ (propext ⟨fun _ => h1, fun _ => h0⟩)⟩
        · have h1 : (.inr (i₀, 1) : BBVLVert ℓ m) ∈ U := by
            by_contra h1'; exact hi₀ (propext ⟨fun h => (h0 h).elim, fun h => (h1' h).elim⟩)
          exact ⟨1, 0, Or.inr rfl, Or.inl rfl, h1, h0⟩
      obtain ⟨a, b, ha, hb, haU, hbU⟩ := hex_ports
      let pIn : BBVLVert ℓ m := .inr (i₀, a)
      let pOut : BBVLVert ℓ m := .inr (i₀, b)
      let extVerts : Finset (BBVLVert ℓ m) :=
        (Finset.univ.image (Sum.inl : Fin ℓ → BBVLVert ℓ m)) ∪
        ((Finset.univ.erase i₀).biUnion (fun j : Fin m =>
          {(.inr (j, 0) : BBVLVert ℓ m), (.inr (j, 1) : BBVLVert ℓ m)}))
      have hpIn_not : pIn ∉ extVerts := by
        simp only [extVerts, pIn, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
          Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨(by rintro ⟨_, _, h⟩; cases h), ?_⟩
        rintro ⟨j, ⟨hji, _⟩, h | h⟩ <;>
          (simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact hji h.1.symm)
      -- Split external cut into rows `pIn` (targeting `extVerts \ U`) and cols `pOut` (from `extVerts ∩ U`)
      have hext_ge : (∑ z ∈ extVerts,
          ((if pIn ∈ U ∧ z ∉ U then extW pIn z else 0) +
           (if z ∈ U ∧ pOut ∉ U then extW z pOut else 0))) ≤
          ∑ x : BBVLVert ℓ m, ∑ y : BBVLVert ℓ m, if x ∈ U ∧ y ∉ U then extW x y else 0 := by
        rw [Finset.sum_add_distrib]
        have hrow_le : ∑ z ∈ extVerts, (if pIn ∈ U ∧ z ∉ U then extW pIn z else 0) ≤
            ∑ y : BBVLVert ℓ m, if pIn ∈ U ∧ y ∉ U then extW pIn y else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => hext_nn pIn y)
        have hcol_le : ∑ z ∈ extVerts, (if z ∈ U ∧ pOut ∉ U then extW z pOut else 0) ≤
            ∑ z ∈ extVerts, ∑ y : BBVLVert ℓ m, if z ∈ U ∧ y ∉ U then extW z y else 0 :=
          Finset.sum_le_sum fun z _ =>
            Finset.single_le_sum (fun y _ => hext_nn z y) (Finset.mem_univ pOut)
        let rowSum : BBVLVert ℓ m → ℚ := fun x =>
          ∑ y : BBVLVert ℓ m, if x ∈ U ∧ y ∉ U then extW x y else 0
        have houter : rowSum pIn + ∑ z ∈ extVerts, rowSum z ≤ ∑ x : BBVLVert ℓ m, rowSum x := by
          rw [← Finset.sum_insert hpIn_not]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun x _ _ => Finset.sum_nonneg fun y _ => hext_nn x y)
        dsimp only [rowSum] at houter
        linarith
      have hterm_ext : ∑ z ∈ extVerts,
          ((if pIn ∈ U ∧ z ∉ U then extW pIn z else 0) +
           (if z ∈ U ∧ pOut ∉ U then extW z pOut else 0)) = 1 := by
        have hdisj : Disjoint (Finset.univ.image (Sum.inl : Fin ℓ → BBVLVert ℓ m))
            ((Finset.univ.erase i₀).biUnion (fun j : Fin m =>
              {(.inr (j, 0) : BBVLVert ℓ m), (.inr (j, 1) : BBVLVert ℓ m)})) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
          rcases Finset.mem_biUnion.mp hz2 with ⟨_, _, h⟩
          simp at h
        rw [Finset.sum_union hdisj]
        have h1 : ∑ z ∈ Finset.univ.image (Sum.inl : Fin ℓ → BBVLVert ℓ m),
            ((if pIn ∈ U ∧ z ∉ U then extW pIn z else 0) +
             (if z ∈ U ∧ pOut ∉ U then extW z pOut else 0)) = (ℓ : ℚ) / (m : ℚ) := by
          rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl_injective h)]
          have hk : ∀ k : Fin ℓ,
              (if pIn ∈ U ∧ (.inl k : BBVLVert ℓ m) ∉ U then extW pIn (.inl k) else 0) +
              (if (.inl k : BBVLVert ℓ m) ∈ U ∧ pOut ∉ U then extW (.inl k) pOut else 0) = 1 / (m : ℚ) := by
            intro k
            by_cases hku : (.inl k : BBVLVert ℓ m) ∈ U
            · simp [pIn, pOut, extW, bbvLPrimalW, haU, hbU, hb, hku]
            · simp [pIn, pOut, extW, bbvLPrimalW, haU, hbU, ha, hku]
          simp_rw [hk]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        have h2 : ∑ z ∈ (Finset.univ.erase i₀).biUnion (fun j : Fin m =>
              {(.inr (j, 0) : BBVLVert ℓ m), (.inr (j, 1) : BBVLVert ℓ m)}),
            ((if pIn ∈ U ∧ z ∉ U then extW pIn z else 0) +
             (if z ∈ U ∧ pOut ∉ U then extW z pOut else 0)) = ((m : ℚ) - (ℓ : ℚ)) / (m : ℚ) := by
          rw [Finset.sum_biUnion]
          · have hj : ∀ j ∈ Finset.univ.erase i₀,
                ∑ z ∈ ({(.inr (j, 0) : BBVLVert ℓ m), (.inr (j, 1) : BBVLVert ℓ m)} : Finset (BBVLVert ℓ m)),
                  ((if pIn ∈ U ∧ z ∉ U then extW pIn z else 0) +
                   (if z ∈ U ∧ pOut ∉ U then extW z pOut else 0)) = 2 * wConn := by
              intro j hj
              have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
              have hij : i₀ ≠ j := Ne.symm hji
              rw [Finset.sum_pair (by intro h; simp at h)]
              have hq : ∀ q : Fin 8, (q = 0 ∨ q = 1) →
                  (if pIn ∈ U ∧ (.inr (j, q) : BBVLVert ℓ m) ∉ U then extW pIn (.inr (j, q)) else 0) +
                  (if (.inr (j, q) : BBVLVert ℓ m) ∈ U ∧ pOut ∉ U then extW (.inr (j, q)) pOut else 0) =
                  wConn := by
                intro q hq
                by_cases hqu : (.inr (j, q) : BBVLVert ℓ m) ∈ U
                · simp [pIn, pOut, extW, bbvLPrimalW, haU, hbU, hb, hq, hqu, hji, wConn]
                · simp [pIn, pOut, extW, bbvLPrimalW, haU, hbU, ha, hq, hqu, hij, wConn]
              rw [hq 0 (Or.inl rfl), hq 1 (Or.inr rfl)]; ring
            rw [Finset.sum_congr rfl hj, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_sub (by omega)]
            dsimp only [wConn]; push_cast
            have hm_ne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
            have hm1_ne : (m : ℚ) - 1 ≠ 0 := ne_of_gt hm1_pos
            field_simp
          · intro j₁ _ j₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro z hz1 hz2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;>
              (simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact hne h.1)
        rw [h1, h2]
        have hm_ne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
        field_simp; ring
      linarith
    -- Case B: no copy splits `0_i` and `1_i`
    · push Not at hsp
      -- Subcase B1: some copy is NOT monochromatic (has both ∈ U and ∉ U)
      by_cases hnonmono : ∃ (i : Fin m) (u v : Fin 8),
          (.inr (i, u) : BBVLVert ℓ m) ∈ U ∧ (.inr (i, v) : BBVLVert ℓ m) ∉ U
      · obtain ⟨i₀, u₀, v₀, hu₀, hv₀⟩ := hnonmono
        obtain ⟨mask, hmask, hEq⟩ := hlocCut_ge i₀
        have hsame : bit8 mask 0 = bit8 mask 1 := by
          rw [hmask 0, hmask 1]
          by_cases h0 : (.inr (i₀, 0) : BBVLVert ℓ m) ∈ U
          · have h1 : (.inr (i₀, 1) : BBVLVert ℓ m) ∈ U := (hsp i₀) ▸ h0
            simp [h0, h1]
          · have h1 : (.inr (i₀, 1) : BBVLVert ℓ m) ∉ U := fun h => h0 ((hsp i₀).symm ▸ h)
            simp [h0, h1]
        have hexT : ∃ u : Fin 8, bit8 mask u = true := ⟨u₀, by rw [hmask u₀]; simp [hu₀]⟩
        have hexF : ∃ v : Fin 8, bit8 mask v = false := ⟨v₀, by rw [hmask v₀]; simp [hv₀]⟩
        have h4 := bbvLLocalCut2_same_nonconst mask hsame hexT hexF
        have hq : (4 : ℚ) ≤ (bbvLLocalCut2 mask : ℚ) := by exact_mod_cast h4
        have hloc_i0 : 2 ≤ locCut i₀ := by rw [hEq]; linarith
        have hloc_sum : 2 ≤ ∑ i : Fin m, locCut i :=
          le_trans hloc_i0 (Finset.single_le_sum (fun i _ => hlocCut_nn i) (Finset.mem_univ i₀))
        linarith
      -- Subcase B2: every copy is monochromatic
      · push Not at hnonmono
        let A : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => (.inr (i, 0) : BBVLVert ℓ m) ∈ U)
        let K_in : Finset (Fin ℓ) := Finset.univ.filter (fun k : Fin ℓ => (.inl k : BBVLVert ℓ m) ∈ U)
        have hA_port : ∀ i : Fin m, ∀ v : Fin 8,
            (.inr (i, v) : BBVLVert ℓ m) ∈ U ↔ i ∈ A := by
          intro i v
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hv; exact hnonmono i v 0 hv
          · intro h0; exact hnonmono i 0 v h0
        have hext_eq :
            (∑ x : BBVLVert ℓ m, ∑ y : BBVLVert ℓ m, if x ∈ U ∧ y ∉ U then extW x y else 0) =
            (2 / (m : ℚ)) * ((K_in.card : ℚ) * ((m : ℚ) - (A.card : ℚ)) +
              ((ℓ : ℚ) - (K_in.card : ℚ)) * (A.card : ℚ)) +
            4 * (A.card : ℚ) * ((m : ℚ) - (A.card : ℚ)) * wConn := by
          have hA_compl : (Finset.univ.filter (fun i : Fin m => i ∉ A)).card = m - A.card := by
            have heq : (Finset.univ.filter (fun i : Fin m => i ∉ A)) = Aᶜ := by ext i; simp
            rw [heq, Finset.card_compl, Fintype.card_fin]
          have hK_compl : (Finset.univ.filter (fun k : Fin ℓ => k ∉ K_in)).card = ℓ - K_in.card := by
            have heq : (Finset.univ.filter (fun k : Fin ℓ => k ∉ K_in)) = K_inᶜ := by ext k; simp
            rw [heq, Finset.card_compl, Fintype.card_fin]
          have hA_le : A.card ≤ m := by simpa using Finset.card_le_univ A
          have hK_le : K_in.card ≤ ℓ := by simpa using Finset.card_le_univ K_in
          simp_rw [Fintype.sum_sum_type]
          rw [Finset.sum_add_distrib]
          have h0 : (∑ k₁ : Fin ℓ, ∑ k₂ : Fin ℓ,
              if (.inl k₁ : BBVLVert ℓ m) ∈ U ∧ (.inl k₂ : BBVLVert ℓ m) ∉ U
              then extW (.inl k₁) (.inl k₂) else 0) = 0 := by simp [extW, bbvLPrimalW]
          rw [h0, zero_add]
          have h1 : (∑ k : Fin ℓ, ∑ p : Fin m × Fin 8,
              if (.inl k : BBVLVert ℓ m) ∈ U ∧ (.inr p : BBVLVert ℓ m) ∉ U
              then extW (.inl k) (.inr p) else 0) =
              (2 / (m : ℚ)) * ((K_in.card : ℚ) * ((m : ℚ) - (A.card : ℚ))) := by
            have hrow : ∀ k : Fin ℓ,
                (∑ p : Fin m × Fin 8,
                  if (.inl k : BBVLVert ℓ m) ∈ U ∧ (.inr p : BBVLVert ℓ m) ∉ U
                  then extW (.inl k) (.inr p) else 0) =
                if k ∈ K_in then (2 / (m : ℚ)) * ((m : ℚ) - (A.card : ℚ)) else 0 := by
              intro k
              rw [Fintype.sum_prod_type]
              by_cases hk : k ∈ K_in
              · have hkU : (.inl k : BBVLVert ℓ m) ∈ U := (Finset.mem_filter.mp hk).2
                simp only [hk, ↓reduceIte]
                have hi : ∀ i : Fin m,
                    (∑ v : Fin 8,
                      if (.inl k : BBVLVert ℓ m) ∈ U ∧ (.inr (i, v) : BBVLVert ℓ m) ∉ U
                      then extW (.inl k) (.inr (i, v)) else 0) =
                    if i ∉ A then 2 / (m : ℚ) else 0 := by
                  intro i
                  rw [Fin.sum_univ_eight]
                  by_cases hiA : i ∈ A
                  · simp [hiA, (hA_port i _).mpr hiA]
                  · simp only [hiA, not_false_eq_true, ↓reduceIte, hkU, true_and,
                      (hA_port i _).not, extW, bbvLPrimalW, Fin.reduceEq, or_false,
                      or_true, add_zero]
                    ring
                simp_rw [hi]
                rw [← Finset.sum_filter, Finset.sum_const, hA_compl, nsmul_eq_mul, Nat.cast_sub hA_le]
                ring
              · have hkU : (.inl k : BBVLVert ℓ m) ∉ U := fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
                simp [hk, hkU]
            simp_rw [hrow]
            rw [← Finset.sum_filter]
            have hf : Finset.univ.filter (fun k : Fin ℓ => k ∈ K_in) = K_in := by ext k; simp
            rw [hf, Finset.sum_const, nsmul_eq_mul]; ring
          have h2 : (∑ p : Fin m × Fin 8, ∑ k : Fin ℓ,
              if (.inr p : BBVLVert ℓ m) ∈ U ∧ (.inl k : BBVLVert ℓ m) ∉ U
              then extW (.inr p) (.inl k) else 0) =
              (2 / (m : ℚ)) * (((ℓ : ℚ) - (K_in.card : ℚ)) * (A.card : ℚ)) := by
            rw [Fintype.sum_prod_type]
            have hrow : ∀ i : Fin m,
                (∑ v : Fin 8, ∑ k : Fin ℓ,
                  if (.inr (i, v) : BBVLVert ℓ m) ∈ U ∧ (.inl k : BBVLVert ℓ m) ∉ U
                  then extW (.inr (i, v)) (.inl k) else 0) =
                if i ∈ A then (2 / (m : ℚ)) * ((ℓ : ℚ) - (K_in.card : ℚ)) else 0 := by
              intro i
              by_cases hiA : i ∈ A
              · simp only [hiA, ↓reduceIte]
                rw [Finset.sum_comm]
                have hk : ∀ k : Fin ℓ,
                    (∑ v : Fin 8,
                      if (.inr (i, v) : BBVLVert ℓ m) ∈ U ∧ (.inl k : BBVLVert ℓ m) ∉ U
                      then extW (.inr (i, v)) (.inl k) else 0) =
                    if k ∉ K_in then 2 / (m : ℚ) else 0 := by
                  intro k
                  rw [Fin.sum_univ_eight]
                  by_cases hk' : k ∈ K_in
                  · have hkU : (.inl k : BBVLVert ℓ m) ∈ U := (Finset.mem_filter.mp hk').2
                    simp [hk', hkU]
                  · have hkU : (.inl k : BBVLVert ℓ m) ∉ U := fun h => hk' (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
                    simp only [hk', not_false_eq_true, ↓reduceIte, hkU, and_true,
                      (hA_port i _).mpr hiA, extW, bbvLPrimalW, Fin.reduceEq, or_false,
                      or_true, add_zero]
                    ring
                simp_rw [hk]
                rw [← Finset.sum_filter, Finset.sum_const, hK_compl, nsmul_eq_mul, Nat.cast_sub hK_le]
                ring
              · simp only [hiA, ↓reduceIte]
                refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun k _ => ?_
                have hv : (.inr (i, v) : BBVLVert ℓ m) ∉ U := (hA_port i v).not.mpr hiA
                simp [hv]
            simp_rw [hrow]
            rw [← Finset.sum_filter]
            have hf : Finset.univ.filter (fun i : Fin m => i ∈ A) = A := by ext i; simp
            rw [hf, Finset.sum_const, nsmul_eq_mul]; ring
          have h3 : (∑ p₁ : Fin m × Fin 8, ∑ p₂ : Fin m × Fin 8,
              if (.inr p₁ : BBVLVert ℓ m) ∈ U ∧ (.inr p₂ : BBVLVert ℓ m) ∉ U
              then extW (.inr p₁) (.inr p₂) else 0) =
              4 * (A.card : ℚ) * ((m : ℚ) - (A.card : ℚ)) * wConn := by
            rw [Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type]
            have hrow : ∀ i : Fin m,
                (∑ u : Fin 8, ∑ j : Fin m, ∑ v : Fin 8,
                  if (.inr (i, u) : BBVLVert ℓ m) ∈ U ∧ (.inr (j, v) : BBVLVert ℓ m) ∉ U
                  then extW (.inr (i, u)) (.inr (j, v)) else 0) =
                if i ∈ A then 4 * ((m : ℚ) - (A.card : ℚ)) * wConn else 0 := by
              intro i
              by_cases hiA : i ∈ A
              · simp only [hiA, ↓reduceIte]
                rw [Finset.sum_comm]
                have hj : ∀ j : Fin m,
                    (∑ u : Fin 8, ∑ v : Fin 8,
                      if (.inr (i, u) : BBVLVert ℓ m) ∈ U ∧ (.inr (j, v) : BBVLVert ℓ m) ∉ U
                      then extW (.inr (i, u)) (.inr (j, v)) else 0) =
                    if j ∉ A then 4 * wConn else 0 := by
                  intro j
                  by_cases hjA : j ∈ A
                  · simp only [hjA, not_true_eq_false, ↓reduceIte]
                    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
                    simp [(hA_port j v).mpr hjA]
                  · have hij : i ≠ j := fun h => hjA (h ▸ hiA)
                    simp only [hjA, not_false_eq_true, ↓reduceIte]
                    rw [Fin.sum_univ_eight]
                    simp_rw [Fin.sum_univ_eight]
                    simp only [(hA_port i _).mpr hiA, (hA_port j _).not.mpr hjA, not_false_eq_true,
                      and_self, ↓reduceIte, extW, bbvLPrimalW, hij, Fin.reduceEq, or_false,
                      or_true, and_false, false_and, add_zero]
                    dsimp only [wConn]; ring
                simp_rw [hj]
                rw [← Finset.sum_filter, Finset.sum_const, hA_compl, nsmul_eq_mul, Nat.cast_sub hA_le]
                ring
              · simp only [hiA, ↓reduceIte]
                refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun j _ =>
                  Finset.sum_eq_zero fun v _ => ?_
                simp [(hA_port i u).not.mpr hiA]
            simp_rw [hrow]
            rw [← Finset.sum_filter]
            have hf : Finset.univ.filter (fun i : Fin m => i ∈ A) = A := by ext i; simp
            rw [hf, Finset.sum_const, nsmul_eq_mul]; ring
          rw [h1, Finset.sum_add_distrib, h2, h3]
          ring
        have hloc_tot_nn : 0 ≤ ∑ i : Fin m, locCut i := Finset.sum_nonneg fun i _ => hlocCut_nn i
        rw [hext_eq]
        by_cases hA0 : A.card = 0
        · -- `A = ∅`, so `U ⊆ K_ℓ`, `K_in.card ≥ 1`
          have hK_pos : 1 ≤ K_in.card := by
            obtain ⟨z, hzU⟩ := hUne
            cases z with
            | inl k => exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hzU⟩⟩
            | inr p =>
              have hi : p.1 ∈ A := (hA_port p.1 p.2).mp hzU
              rw [Finset.card_eq_zero.mp hA0] at hi; exact (Finset.notMem_empty _ hi).elim
          have hK_q : (1 : ℚ) ≤ (K_in.card : ℚ) := by exact_mod_cast hK_pos
          simp only [hA0, Nat.cast_zero, sub_zero, mul_zero, add_zero, zero_mul]
          have : (2 / (m : ℚ)) * ((K_in.card : ℚ) * (m : ℚ)) = 2 * (K_in.card : ℚ) := by
            rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (ne_of_gt hm_pos)]
          linarith
        · by_cases hAm : A.card = m
          · -- `A = univ`, so all copy vertices in `U`, hence `K_in.card ≤ ℓ - 1`
            have hK_lt : K_in.card < ℓ := by
              have hex_out : ∃ z : BBVLVert ℓ m, z ∉ U := by
                by_contra hall; push Not at hall; exact hUnu (Finset.eq_univ_iff_forall.mpr hall)
              obtain ⟨z, hzU⟩ := hex_out
              cases z with
              | inl k =>
                have hlt : K_in.card < (Finset.univ : Finset (Fin ℓ)).card := by
                  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩)
                  intro heq
                  have hk : k ∈ K_in := by rw [heq]; exact Finset.mem_univ k
                  exact hzU (Finset.mem_filter.mp hk).2
                simpa using hlt
              | inr p =>
                have hAuniv : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hAm)
                have hi : p.1 ∈ A := by rw [hAuniv]; exact Finset.mem_univ _
                exact (hzU ((hA_port p.1 p.2).mpr hi)).elim
            have hdiff_q : (1 : ℚ) ≤ (ℓ : ℚ) - (K_in.card : ℚ) := by
              have : K_in.card + 1 ≤ ℓ := by omega
              have hq : (K_in.card : ℚ) + 1 ≤ (ℓ : ℚ) := by exact_mod_cast this
              linarith
            simp only [hAm, sub_self, mul_zero, zero_add, zero_mul, add_zero]
            have : (2 / (m : ℚ)) * (((ℓ : ℚ) - (K_in.card : ℚ)) * (m : ℚ)) =
                2 * ((ℓ : ℚ) - (K_in.card : ℚ)) := by
              rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (ne_of_gt hm_pos)]
            linarith
          · -- `1 ≤ A.card ≤ m - 1`
            have hA_le : A.card ≤ m := by simpa using Finset.card_le_univ A
            have hA_lo : (1 : ℚ) ≤ (A.card : ℚ) := by exact_mod_cast (by omega : 1 ≤ A.card)
            have hA_hi : (1 : ℚ) ≤ (m : ℚ) - (A.card : ℚ) := by
              have : A.card + 1 ≤ m := by omega
              have hq : (A.card : ℚ) + 1 ≤ (m : ℚ) := by exact_mod_cast this
              linarith
            have hK_nn : (0 : ℚ) ≤ (K_in.card : ℚ) := Nat.cast_nonneg _
            have hK_le : (K_in.card : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast (show K_in.card ≤ ℓ by simpa using Finset.card_le_univ K_in)
            have h1 : (ℓ : ℚ) ≤ (K_in.card : ℚ) * ((m : ℚ) - (A.card : ℚ)) +
                ((ℓ : ℚ) - (K_in.card : ℚ)) * (A.card : ℚ) := by nlinarith
            have hprod : (m : ℚ) - 1 ≤ (A.card : ℚ) * ((m : ℚ) - (A.card : ℚ)) := by nlinarith
            have hterm1 : 2 * (ℓ : ℚ) / (m : ℚ) ≤
                (2 / (m : ℚ)) * ((K_in.card : ℚ) * ((m : ℚ) - (A.card : ℚ)) +
                  ((ℓ : ℚ) - (K_in.card : ℚ)) * (A.card : ℚ)) := by
              calc 2 * (ℓ : ℚ) / (m : ℚ) = (2 / (m : ℚ)) * (ℓ : ℚ) := by ring
                _ ≤ (2 / (m : ℚ)) * ((K_in.card : ℚ) * ((m : ℚ) - (A.card : ℚ)) +
                    ((ℓ : ℚ) - (K_in.card : ℚ)) * (A.card : ℚ)) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
            have hterm2 : 2 * ((m : ℚ) - (ℓ : ℚ)) / (m : ℚ) ≤
                4 * (A.card : ℚ) * ((m : ℚ) - (A.card : ℚ)) * wConn := by
              have hmul := mul_le_mul_of_nonneg_right hprod (by positivity : (0 : ℚ) ≤ 4 * wConn)
              have hm_ne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
              have hm1_ne : (m : ℚ) - 1 ≠ 0 := ne_of_gt hm1_pos
              have heq : ((m : ℚ) - 1) * (4 * wConn) = 2 * ((m : ℚ) - (ℓ : ℚ)) / (m : ℚ) := by
                dsimp only [wConn]; field_simp; ring
              linarith
            have hsum_eq : 2 * (ℓ : ℚ) / (m : ℚ) + 2 * ((m : ℚ) - (ℓ : ℚ)) / (m : ℚ) = 2 := by
              have hm_ne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
              field_simp; ring
            linarith
  · induction e using Sym2.ind with | _ x y => exact (hbounds x y).2

end BBVLFractionalHamiltonicity

/-! ## Adjacency of the hybrid graphs `H(ℓ, a, b)` (`prop:hybrid`)

Placed at the end of this module so that its compiled auxiliary terms carry the same
names as in `Challenge.lean`, which the Comparator checks constant by constant. -/

section HybridAdjacency

/-- Vertex type of `H(ℓ, a, b)`: apex clique `K` (`Fin ℓ`), `a` copies of `bbvGadgetM` (`Fin a × Fin 7`),
and `b` copies of the port-leaf edge `{p, i}` (`Fin b × Fin 2`, where `0 = port p`, `1 = leaf i`). -/
abbrev HybridVert (ℓ a b : ℕ) := Fin ℓ ⊕ (Fin a × Fin 7) ⊕ (Fin b × Fin 2)

/-- Adjacency predicate of `HybridGraph ℓ a b`:
- `K` is a clique joined to all other vertices;
- all ports across all copies are pairwise adjacent;
- each `M`-copy carries `bbvGadgetM`, each edge-copy carries the edge `(0, 1)`. -/
def hybridAdj {ℓ a b : ℕ} : HybridVert ℓ a b → HybridVert ℓ a b → Prop
  | .inl k₁, .inl k₂ => k₁ ≠ k₂
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr (.inl (i, u)), .inr (.inl (j, v)) =>
      if i = j then bbvGadgetM.Adj u v else (u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1)
  | .inr (.inl (_, u)), .inr (.inr (_, p)) => (u = 0 ∨ u = 1) ∧ p = 0
  | .inr (.inr (_, p)), .inr (.inl (_, u)) => p = 0 ∧ (u = 0 ∨ u = 1)
  | .inr (.inr (i, p)), .inr (.inr (j, q)) =>
      if i = j then p ≠ q else p = 0 ∧ q = 0

end HybridAdjacency

end ChvatalToughness
