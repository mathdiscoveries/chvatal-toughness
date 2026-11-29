/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import ChvatalToughness.Basic
public import ChvatalToughness.BBVRigidity
public import ChvatalToughness.SEPPhaseTransition

import Mathlib.Tactic

/-!
# Prong 3.2: Exact `SEP` Optimum of Chvátal's Split Family `G_ℓ` & Extremal Witnesses

This module formalizes **Theorem 3.2** and the Stage `S0`/`S1` extremal benchmark witnesses of
Pod 25 (`chvatal-toughness`):

1. **Chvátal's Split Family `ChvatalSplit ℓ` ($G_\ell$, $\ell \ge 1$):**
   Explicit Mathlib `SimpleGraph` on `Fin ℓ ⊕ Fin (2*ℓ + 1) ⊕ Fin (2*ℓ + 1)` (`n = 5*ℓ + 2`):
   - `chvatalSplit_not_isHamiltonian`: unconditional non-Hamiltonicity via pigeonhole on `A`-incidences;
   - `chvatalSplit_toughness_le` & `chvatalSplit_isTough`: exact toughness `τ(G_ℓ) = 3*ℓ / (2*ℓ + 1)`;
   - `chvatalSplitDualCert` & `chvatalSplit_sep_lower_bound`: 3-set-per-copy laminar dual with
     `z_e = 0` certifying `(10*ℓ + 5)/2 ≤ totalWeight G_ℓ f` for every unbounded `SEP` vector `f`;
   - `chvatalSplitPrimal` & `chvatalSplit_sep_primal`: matching bounded `[0, 1]^E` primal attaining
     `totalWeight G_ℓ f = (10*ℓ + 5)/2`;
   - `theorem3_2_chvatalSplit_sep_opt`: unified zero-duality-gap theorem simultaneously for both
     bounded `[0, 1]^E` and unbounded `x_e ≥ 0` `SEP` LPs, plus concrete `G_1, G_2` corollaries.
2. **Petersen Fractional Hamiltonicity (`petersen_sep_feasible`):**
   Pure-kernel proof that `f ≡ 2/3` lies in `SEP(Petersen)` (via 3-edge-connectivity proved
   structurally from 3-regularity and triangle-freeness).
3. **Planar Herschel Quadrangulation Witness (`herschelGraph` on `Fin 11`):**
   - `herschel_not_isHamiltonian`: non-Hamiltonicity via `(5, 6)` bipartiteness and odd order `11`;
   - `herschel_toughness_le_5_6` & `herschel_isTough_5_6`: exact toughness `τ(Herschel) = 5/6`.
-/

@[expose] public section

namespace ChvatalToughness

/-! ## Theorem 3.2: Chvátal's Split Family `ChvatalSplit ℓ` (`G_ℓ`) -/

section ChvatalSplitFamily

/-- Vertex type of Chvátal's split graph `G_ℓ`:
- `.inl a` (`a : Fin ℓ`): universal apex clique `A`,
- `.inr (.inl r)` (`r : Fin (2*ℓ + 1)`): base clique `B`,
- `.inr (.inr r)` (`r : Fin (2*ℓ + 1)`): independent set `I`, with `i_r` adjacent to `A ∪ {b_r}`. -/
abbrev ChvatalSplitVert (ℓ : ℕ) : Type :=
  Fin ℓ ⊕ Fin (2 * ℓ + 1) ⊕ Fin (2 * ℓ + 1)

theorem card_chvatalSplitVert (ℓ : ℕ) :
    Fintype.card (ChvatalSplitVert ℓ) = 5 * ℓ + 2 := by
  simp only [ChvatalSplitVert, Fintype.card_sum, Fintype.card_fin]
  omega

/-- Adjacency predicate of Chvátal's split graph `G_ℓ`. -/
def chvatalSplitAdj (ℓ : ℕ) : ChvatalSplitVert ℓ → ChvatalSplitVert ℓ → Prop
  | .inl a₁, .inl a₂ => a₁ ≠ a₂
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr (.inl r₁), .inr (.inl r₂) => r₁ ≠ r₂
  | .inr (.inl r₁), .inr (.inr r₂) => r₁ = r₂
  | .inr (.inr r₁), .inr (.inl r₂) => r₁ = r₂
  | .inr (.inr _), .inr (.inr _) => False

theorem ChvatalSplit_symm (ℓ : ℕ) : Symmetric (chvatalSplitAdj ℓ) := by
  intro x y h
  rcases x with a₁ | (b₁ | i₁) <;> rcases y with a₂ | (b₂ | i₂)
  · exact Ne.symm h
  · trivial
  · trivial
  · trivial
  · exact Ne.symm h
  · exact h.symm
  · trivial
  · exact h.symm
  · exact h

theorem ChvatalSplit_loopless (ℓ : ℕ) : Std.Irrefl (chvatalSplitAdj ℓ) :=
  ⟨fun x h => by
    rcases x with a | (b | i)
    · exact h rfl
    · exact h rfl
    · exact h⟩

/-- Chvátal's split graph `G_ℓ` (`n = 5*ℓ + 2`) as a Mathlib `SimpleGraph`. -/
def ChvatalSplit (ℓ : ℕ) : SimpleGraph (ChvatalSplitVert ℓ) where
  Adj := chvatalSplitAdj ℓ
  symm := ⟨ChvatalSplit_symm ℓ⟩
  loopless := ChvatalSplit_loopless ℓ

instance instDecidableRelChvatalSplit (ℓ : ℕ) : DecidableRel (ChvatalSplit ℓ).Adj := fun x y =>
  Sum.casesOn x
    (fun a₁ => Sum.casesOn y (fun a₂ => inferInstanceAs (Decidable (a₁ ≠ a₂))) (fun _ => isTrue trivial))
    (fun r₁ => Sum.casesOn r₁
      (fun b₁ => Sum.casesOn y (fun _ => isTrue trivial)
        (fun r₂ => Sum.casesOn r₂ (fun b₂ => inferInstanceAs (Decidable (b₁ ≠ b₂))) (fun i₂ => inferInstanceAs (Decidable (b₁ = i₂)))))
      (fun i₁ => Sum.casesOn y (fun _ => isTrue trivial)
        (fun r₂ => Sum.casesOn r₂ (fun b₂ => inferInstanceAs (Decidable (i₁ = b₂))) (fun _ => isFalse id))))

private theorem cycNext_ne_cycPrev {n : ℕ} (hn : 3 ≤ n) (t : Fin n) : cycNext t ≠ cycPrev t := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [cycNext, cycPrev] at hv
  have ht := t.isLt
  have h1 : (t.val + 1) % n = if t.val + 1 < n then t.val + 1 else 0 := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have : t.val + 1 = n := by omega
      rw [this, Nat.mod_self]
  have h2 : (t.val + n - 1) % n = if t.val = 0 then n - 1 else t.val - 1 := by
    split_ifs with h0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  rw [h1, h2] at hv
  split_ifs at hv <;> omega

/-- Every Chvátal split graph `ChvatalSplit ℓ` (`ℓ ≥ 1`) is non-Hamiltonian:
each of the `2*ℓ + 1` vertices in `I` has only one neighbor outside `A`, so it must send at least
one cycle incidence into `A`, impossible because `|A| = ℓ` has only `2*ℓ` cycle incidences. -/
theorem chvatalSplit_not_isHamiltonian {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ¬(ChvatalSplit ℓ).IsHamiltonian := by
  intro hH
  have hcard : Fintype.card (ChvatalSplitVert ℓ) = 5 * ℓ + 2 := card_chvatalSplitVert ℓ
  obtain ⟨e, he⟩ := isHamiltonian_exists_cyclic_equiv (by omega : 3 ≤ Fintype.card (ChvatalSplitVert ℓ)) hH
  have hcyc_ne : ∀ t : Fin (Fintype.card (ChvatalSplitVert ℓ)), cycNext t ≠ cycPrev t :=
    cycNext_ne_cycPrev (by omega)
  have hhitA : ∀ r : Fin (2 * ℓ + 1),
      ∃ p : Fin ℓ × Bool,
        (p.2 = false ∧ e (cycPrev (e.symm (.inl p.1))) = .inr (.inr r)) ∨
        (p.2 = true ∧ e (cycNext (e.symm (.inl p.1))) = .inr (.inr r)) := by
    intro r
    let t := e.symm (.inr (.inr r))
    have hnext_adj : (ChvatalSplit ℓ).Adj (.inr (.inr r)) (e (cycNext t)) := by
      have h := he t
      rwa [e.apply_symm_apply] at h
    have hprev_adj : (ChvatalSplit ℓ).Adj (.inr (.inr r)) (e (cycPrev t)) := by
      have h := he (cycPrev t)
      rw [cycNext_cycPrev, e.apply_symm_apply] at h
      exact h.symm
    cases hvn : e (cycNext t) with
    | inl a =>
      refine ⟨(a, false), Or.inl ⟨rfl, ?_⟩⟩
      have heq_t : e.symm (.inl a) = cycNext t := e.injective (by rw [e.apply_symm_apply, hvn])
      rw [heq_t, cycPrev_cycNext, e.apply_symm_apply]
    | inr x =>
      cases x with
      | inl b =>
        cases hvp : e (cycPrev t) with
        | inl a =>
          refine ⟨(a, true), Or.inr ⟨rfl, ?_⟩⟩
          have heq_t : e.symm (.inl a) = cycPrev t := e.injective (by rw [e.apply_symm_apply, hvp])
          rw [heq_t, cycNext_cycPrev, e.apply_symm_apply]
        | inr y =>
          cases y with
          | inl b' =>
            rw [hvn] at hnext_adj
            rw [hvp] at hprev_adj
            have hb1 : r = b := hnext_adj
            have hb2 : r = b' := hprev_adj
            have heq_nb : e (cycNext t) = e (cycPrev t) := by rw [hvn, hvp, ← hb1, ← hb2]
            exact (hcyc_ne t (e.injective heq_nb)).elim
          | inr _ =>
            rw [hvp] at hprev_adj; exact hprev_adj.elim
      | inr _ =>
        rw [hvn] at hnext_adj; exact hnext_adj.elim
  choose g hg using hhitA
  have hg_inj : Function.Injective g := by
    intro r₁ r₂ heq
    have h1 := hg r₁
    have h2 := hg r₂
    rw [heq] at h1
    rcases h1 with ⟨hf1, hval1⟩ | ⟨ht1, hval1⟩ <;> rcases h2 with ⟨hf2, hval2⟩ | ⟨ht2, hval2⟩
    · have := hval1.symm.trans hval2; simpa using this
    · rw [hf1] at ht2; cases ht2
    · rw [ht1] at hf2; cases hf2
    · have := hval1.symm.trans hval2; simpa using this
  have hle := Fintype.card_le_of_injective g hg_inj
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hle
  omega

/-- Upper bound `τ(G_ℓ) ≤ 3*ℓ / (2*ℓ + 1)` via the separating cut `S = A ∪ {b_r | r ≠ 0}`. -/
theorem chvatalSplit_toughness_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {t : ℚ} (hT : IsTough (ChvatalSplit ℓ) t) :
    t ≤ (3 * (ℓ : ℚ)) / (2 * (ℓ : ℚ) + 1) := by
  classical
  let r0 : Fin (2 * ℓ + 1) := ⟨0, by omega⟩
  let S : Finset (ChvatalSplitVert ℓ) :=
    (Finset.univ.image (Sum.inl : Fin ℓ → ChvatalSplitVert ℓ)) ∪
    ((Finset.univ.erase r0).image (fun r => (.inr (.inl r) : ChvatalSplitVert ℓ)))
  have hcardS : S.card = 3 * ℓ := by
    have hdisj : Disjoint (Finset.univ.image (Sum.inl : Fin ℓ → ChvatalSplitVert ℓ))
        ((Finset.univ.erase r0).image (fun r => (.inr (.inl r) : ChvatalSplitVert ℓ))) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨_, _, h⟩; cases h
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
      Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega
  let lbl : ↑(S : Set (ChvatalSplitVert ℓ))ᶜ → Fin (2 * ℓ + 1) := fun x =>
    match x.1 with
    | .inl _ => r0
    | .inr (.inl r) => r
    | .inr (.inr r) => r
  have hcomp_ge : 2 * ℓ + 1 ≤ compAfterDelete (ChvatalSplit ℓ) S := by
    unfold compAfterDelete
    have hle := card_le_numComponents_of_adj_eq
      (G := (ChvatalSplit ℓ).induce (S : Set (ChvatalSplitVert ℓ))ᶜ)
      lbl (fun x y hadj => ?_) Finset.univ (fun r _ => ?_)
    · simpa using hle
    · change (ChvatalSplit ℓ).Adj x.1 y.1 at hadj
      rcases hx : x.1 with a₁ | (b₁ | i₁) <;> rcases hy : y.1 with a₂ | (b₂ | i₂)
      · exact absurd (by simp [S, hx]) x.2
      · exact absurd (by simp [S, hx]) x.2
      · exact absurd (by simp [S, hx]) x.2
      · exact absurd (by simp [S, hy]) y.2
      · have hb1 : b₁ = r0 := by
          by_contra hne
          exact x.2 (by simp [S, hx, hne])
        have hb2 : b₂ = r0 := by
          by_contra hne
          exact y.2 (by simp [S, hy, hne])
        simp [lbl, hx, hy, hb1, hb2]
      · rw [hx, hy] at hadj; change b₁ = i₂ at hadj; simp [lbl, hx, hy, hadj]
      · exact absurd (by simp [S, hy]) y.2
      · rw [hx, hy] at hadj; change i₁ = b₂ at hadj; simp [lbl, hx, hy, hadj]
      · rw [hx, hy] at hadj; exact hadj.elim
    · refine ⟨⟨.inr (.inr r), ?_⟩, rfl⟩
      intro h
      simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_image] at h
      rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  have hsep : IsSeparatingSet (ChvatalSplit ℓ) S := by unfold IsSeparatingSet; omega
  have hcut := hT S hsep
  have hden_pos : (0 : ℚ) < 2 * (ℓ : ℚ) + 1 := by
    have : (1 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓ
    linarith
  have hcomp_q : (2 * (ℓ : ℚ) + 1) ≤ (compAfterDelete (ChvatalSplit ℓ) S : ℚ) := by
    exact_mod_cast hcomp_ge
  have hS_q : (S.card : ℚ) = 3 * (ℓ : ℚ) := by exact_mod_cast hcardS
  rw [hS_q] at hcut
  by_cases ht0 : t ≤ 0
  · have : (0 : ℚ) ≤ 3 * (ℓ : ℚ) / (2 * (ℓ : ℚ) + 1) := by positivity
    linarith
  · push Not at ht0
    have hmul : t * (2 * (ℓ : ℚ) + 1) ≤ 3 * (ℓ : ℚ) :=
      le_trans (mul_le_mul_of_nonneg_left hcomp_q (le_of_lt ht0)) hcut
    exact (le_div_iff₀ hden_pos).mpr hmul

/-- Lower bound `IsTough (ChvatalSplit ℓ) (3*ℓ / (2*ℓ + 1))`: certifies exact toughness
`τ(G_ℓ) = 3*ℓ / (2*ℓ + 1)` for every `ℓ ≥ 1`. -/
theorem chvatalSplit_isTough {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsTough (ChvatalSplit ℓ) ((3 * (ℓ : ℚ)) / (2 * (ℓ : ℚ) + 1)) := by
  classical
  intro S hS
  let G := ChvatalSplit ℓ
  let H := G.induce (S : Set (ChvatalSplitVert ℓ))ᶜ
  have hA_sub : ∀ a : Fin ℓ, (.inl a : ChvatalSplitVert ℓ) ∈ S := by
    intro a
    by_contra haS
    have hconn : H.Connected := by
      have : Nonempty ↑(S : Set (ChvatalSplitVert ℓ))ᶜ := ⟨⟨.inl a, haS⟩⟩
      refine ⟨fun x y => ?_⟩
      have hxa : H.Reachable x ⟨.inl a, haS⟩ := by
        by_cases hx : x.1 = .inl a
        · exact (Subtype.ext hx : x = ⟨.inl a, haS⟩) ▸ SimpleGraph.Reachable.refl _
        · refine SimpleGraph.Adj.reachable ?_
          change (ChvatalSplit ℓ).Adj x.1 (.inl a)
          cases hx1 : x.1 with
          | inl a' =>
            change a' ≠ a
            intro h; exact hx (by rw [hx1, h])
          | inr _ => trivial
      have hya : H.Reachable y ⟨.inl a, haS⟩ := by
        by_cases hy : y.1 = .inl a
        · exact (Subtype.ext hy : y = ⟨.inl a, haS⟩) ▸ SimpleGraph.Reachable.refl _
        · refine SimpleGraph.Adj.reachable ?_
          change (ChvatalSplit ℓ).Adj y.1 (.inl a)
          cases hy1 : y.1 with
          | inl a' =>
            change a' ≠ a
            intro h; exact hy (by rw [hy1, h])
          | inr _ => trivial
      exact hxa.trans hya.symm
    have h1 := numComponents_eq_one_of_connected hconn
    unfold IsSeparatingSet compAfterDelete at hS
    change 2 ≤ numComponents H at hS
    omega
  let Bin : Finset (Fin (2 * ℓ + 1)) :=
    Finset.univ.filter (fun r => (.inr (.inl r) : ChvatalSplitVert ℓ) ∈ S)
  have hS_ge : ℓ + Bin.card ≤ S.card := by
    let Ssub : Finset (ChvatalSplitVert ℓ) :=
      (Finset.univ.image (Sum.inl : Fin ℓ → ChvatalSplitVert ℓ)) ∪
      (Bin.image (fun r => (.inr (.inl r) : ChvatalSplitVert ℓ)))
    have hsub : Ssub ⊆ S := by
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩; exact hA_sub a
      · rcases Finset.mem_image.mp h2 with ⟨r, hr, rfl⟩; exact (Finset.mem_filter.mp hr).2
    have hdisj : Disjoint (Finset.univ.image (Sum.inl : Fin ℓ → ChvatalSplitVert ℓ))
        (Bin.image (fun r => (.inr (.inl r) : ChvatalSplitVert ℓ))) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨_, _, h⟩; cases h
    have hcard : Ssub.card = ℓ + Bin.card := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
        Finset.card_univ, Fintype.card_fin]
    exact hcard ▸ Finset.card_le_card hsub
  have hden_pos : (0 : ℚ) < 2 * (ℓ : ℚ) + 1 := by
    have : (1 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓ
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  by_cases hBall : Bin.card = 2 * ℓ + 1
  · -- All of `A ∪ B ⊆ S`, so `|S| ≥ 3*ℓ + 1` and `|Sᶜ| ≤ 2*ℓ + 1`
    have hcomp_le : compAfterDelete G S ≤ 2 * ℓ + 1 := by
      unfold compAfterDelete
      have h1 := numComponents_le_card_of_cover (G := H) Finset.univ
        (fun x => ⟨x, Finset.mem_univ x, SimpleGraph.Reachable.refl x⟩)
      rw [Finset.card_univ, card_compl_set_finset S, card_chvatalSplitVert] at h1
      change numComponents H ≤ 2 * ℓ + 1
      omega
    have hnat : 3 * ℓ * compAfterDelete G S ≤ S.card * (2 * ℓ + 1) := by nlinarith
    have hq : (3 : ℚ) * (ℓ : ℚ) * (compAfterDelete G S : ℚ) ≤ (S.card : ℚ) * (2 * (ℓ : ℚ) + 1) := by
      exact_mod_cast hnat
    linarith
  · -- Some `r₀ ∉ Bin` (`b_{r₀} ∉ S`): `c ≤ Bin.card + 1`
    have hBin_le : Bin.card ≤ 2 * ℓ := by
      have : Bin.card ≤ 2 * ℓ + 1 := by simpa using Finset.card_le_univ Bin
      omega
    have hex_b0 : ∃ r0 : Fin (2 * ℓ + 1), (.inr (.inl r0) : ChvatalSplitVert ℓ) ∉ S := by
      have hlt : Bin.card < (Finset.univ : Finset (Fin (2 * ℓ + 1))).card := by simpa using by omega
      obtain ⟨r0, _, hr0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨r0, fun h => hr0 (Finset.mem_filter.mpr ⟨Finset.mem_univ r0, h⟩)⟩
    obtain ⟨r0, hr0S⟩ := hex_b0
    let b0H : ↑(S : Set (ChvatalSplitVert ℓ))ᶜ := ⟨.inr (.inl r0), hr0S⟩
    let isolI : Finset ↑(S : Set (ChvatalSplitVert ℓ))ᶜ :=
      Finset.univ.filter (fun x => match x.1 with | .inr (.inr r) => r ∈ Bin | _ => False)
    let T : Finset ↑(S : Set (ChvatalSplitVert ℓ))ᶜ := insert b0H isolI
    have hisol_card : isolI.card ≤ Bin.card := by
      let proj : ↑(S : Set (ChvatalSplitVert ℓ))ᶜ → Fin (2 * ℓ + 1) := fun x =>
        match x.1 with | .inr (.inr r) => r | _ => r0
      have hinj : Set.InjOn proj (isolI : Set ↑(S : Set (ChvatalSplitVert ℓ))ᶜ) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, isolI, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        rcases hx1 : x.1 with _ | (_ | rx)
        · simp [hx1] at hx
        · simp [hx1] at hx
        · rcases hy1 : y.1 with _ | (_ | ry)
          · simp [hy1] at hy
          · simp [hy1] at hy
          · simp only [proj, hx1, hy1] at hxy
            exact Subtype.ext (by rw [hx1, hy1, hxy])
      have hsub : isolI.image proj ⊆ Bin := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
        simp only [isolI, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx1 : x.1 with _ | (_ | rx) <;> simp [hx1] at hx
        simpa [proj, hx1] using hx
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    have hT_cover : ∀ x : ↑(S : Set (ChvatalSplitVert ℓ))ᶜ, ∃ t ∈ T, H.Reachable x t := by
      intro x
      rcases hx : x.1 with a | (r | r)
      · exact absurd (hx ▸ hA_sub a) x.2
      · refine ⟨b0H, Finset.mem_insert_self _ _, ?_⟩
        by_cases hrr0 : r = r0
        · exact (Subtype.ext (by rw [hx, hrr0]) : x = b0H) ▸ SimpleGraph.Reachable.refl _
        · refine SimpleGraph.Adj.reachable ?_
          change (ChvatalSplit ℓ).Adj x.1 (.inr (.inl r0))
          rw [hx]; exact hrr0
      · by_cases hrBin : r ∈ Bin
        · refine ⟨x, Finset.mem_insert_of_mem ?_, SimpleGraph.Reachable.refl x⟩
          simp [isolI, hx, hrBin]
        · have hbrS : (.inr (.inl r) : ChvatalSplitVert ℓ) ∉ S := fun h =>
            hrBin (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
          refine ⟨b0H, Finset.mem_insert_self _ _, ?_⟩
          have h1 : H.Reachable x ⟨.inr (.inl r), hbrS⟩ :=
            SimpleGraph.Adj.reachable (by change (ChvatalSplit ℓ).Adj x.1 (.inr (.inl r)); rw [hx]; rfl)
          have h2 : H.Reachable ⟨.inr (.inl r), hbrS⟩ b0H := by
            by_cases hrr0 : r = r0
            · exact (Subtype.ext (by dsimp [b0H]; rw [hrr0]) :
                (⟨.inr (.inl r), hbrS⟩ : ↑(S : Set (ChvatalSplitVert ℓ))ᶜ) = b0H) ▸
                SimpleGraph.Reachable.refl _
            · exact SimpleGraph.Adj.reachable hrr0
          exact h1.trans h2
    have hcomp_le : compAfterDelete G S ≤ Bin.card + 1 := by
      unfold compAfterDelete
      exact (numComponents_le_card_of_cover T hT_cover).trans
        ((Finset.card_insert_le _ _).trans (by omega))
    -- Key factorization: `(2*ℓ + 1) * (ℓ + k) - 3*ℓ * (k + 1) = (2*ℓ - k) * (ℓ - 1) ≥ 0`
    have hnat : 3 * ℓ * compAfterDelete G S ≤ S.card * (2 * ℓ + 1) := by
      have h1 : 3 * ℓ * compAfterDelete G S ≤ 3 * ℓ * (Bin.card + 1) :=
        Nat.mul_le_mul_left (3 * ℓ) hcomp_le
      have h2 : (ℓ + Bin.card) * (2 * ℓ + 1) ≤ S.card * (2 * ℓ + 1) :=
        Nat.mul_le_mul_right (2 * ℓ + 1) hS_ge
      have h3 : 3 * ℓ * (Bin.card + 1) ≤ (ℓ + Bin.card) * (2 * ℓ + 1) := by nlinarith
      omega
    have hq : (3 : ℚ) * (ℓ : ℚ) * (compAfterDelete G S : ℚ) ≤ (S.card : ℚ) * (2 * (ℓ : ℚ) + 1) := by
      exact_mod_cast hnat
    linarith

/-! ### Theorem 3.2 Dual Certificate (`OPT_SEP(G_ℓ) ≥ (10*ℓ + 5)/2`, zero upper-bound duals) -/

/-- Local 3-set laminar dual family for index `r` of `ChvatalSplit ℓ`. -/
def chvatalDualSet (ℓ : ℕ) (r : Fin (2 * ℓ + 1)) : Fin 3 → Finset (ChvatalSplitVert ℓ)
  | 0 => {.inr (.inr r)}
  | 1 => {.inr (.inl r)}
  | 2 => {.inr (.inl r), .inr (.inr r)}

/-- Dual weight `y_k ∈ {3/4, 1/4, 1/4}` for the 3 laminar sets per index `r`. -/
def chvatalDualW : Fin 3 → ℚ
  | 0 => 3 / 4
  | 1 => 1 / 4
  | 2 => 1 / 4

/-- Explicit 3-set-per-copy laminar dual certificate for `ChvatalSplit ℓ` (`ℓ ≥ 1`):
`y({i_r}) = 3/4`, `y({b_r}) = 1/4`, `y({b_r, i_r}) = 1/4` (`z_e = 0`). -/
def chvatalSplitDualCert {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : SEPDualCert (ChvatalSplit ℓ) where
  Idx := Fin (2 * ℓ + 1) × Fin 3
  sets := fun p => chvatalDualSet ℓ p.1 p.2
  weights := fun p => chvatalDualW p.2
  nonempty := fun p => by
    rcases p with ⟨r, k⟩
    fin_cases k <;> simp [chvatalDualSet]
  ne_univ := fun p h => by
    rcases p with ⟨r, k⟩
    have hmem : (.inl ⟨0, by omega⟩ : ChvatalSplitVert ℓ) ∈ chvatalDualSet ℓ r k := by
      rw [h]; exact Finset.mem_univ _
    fin_cases k <;> simp [chvatalDualSet] at hmem
  nonneg := fun p => by
    rcases p with ⟨_, k⟩
    fin_cases k <;> (dsimp only [chvatalDualW]; norm_num)
  edge_load_le_one := fun e he => by
    have he_set : e ∈ (ChvatalSplit ℓ).edgeSet := SimpleGraph.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : (ChvatalSplit ℓ).Adj x y := he_set
      rw [Fintype.sum_prod_type]
      rcases x with a₁ | (b₁ | i₁) <;> rcases y with a₂ | (b₂ | i₂)
      · -- `(a₁, a₂)` → load `0`
        have h0 : ∀ r : Fin (2 * ℓ + 1),
            (∑ k : Fin 3, if crosses (chvatalDualSet ℓ r k)
              s(.inl a₁, .inl a₂) = true then chvatalDualW k else 0) = 0 := by
          intro r; rw [Fin.sum_univ_three]; simp [chvatalDualSet, crosses_mk]
        simp_rw [h0]; simp
      · -- `(a₁, b₂)` → crosses `(b₂, 1)` and `(b₂, 2)` → load `1/2`
        have hterm : ∀ r : Fin (2 * ℓ + 1),
            (∑ k : Fin 3, if crosses (chvatalDualSet ℓ r k)
              s(.inl a₁, .inr (.inl b₂)) = true then chvatalDualW k else 0) =
            if r = b₂ then 1 / 2 else 0 := by
          intro r; rw [Fin.sum_univ_three]
          by_cases hrb : r = b₂
          · subst hrb; simp [chvatalDualSet, chvatalDualW, crosses_mk]; norm_num
          · simp [chvatalDualSet, crosses_mk, hrb, Ne.symm hrb]
        simp_rw [hterm]; rw [Finset.sum_ite_eq' Finset.univ b₂]; simp; norm_num
      · -- `(a₁, i₂)` → crosses `(i₂, 0)` and `(i₂, 2)` → load `1`
        have hterm : ∀ r : Fin (2 * ℓ + 1),
            (∑ k : Fin 3, if crosses (chvatalDualSet ℓ r k)
              s(.inl a₁, .inr (.inr i₂)) = true then chvatalDualW k else 0) =
            if r = i₂ then 1 else 0 := by
          intro r; rw [Fin.sum_univ_three]
          by_cases hri : r = i₂
          · subst hri; simp [chvatalDualSet, chvatalDualW, crosses_mk]; norm_num
          · simp [chvatalDualSet, crosses_mk, hri, Ne.symm hri]
        simp_rw [hterm]; rw [Finset.sum_ite_eq' Finset.univ i₂]; simp
      · -- `(b₁, a₂)` → load `1/2`
        have hterm : ∀ r : Fin (2 * ℓ + 1),
            (∑ k : Fin 3, if crosses (chvatalDualSet ℓ r k)
              s(.inr (.inl b₁), .inl a₂) = true then chvatalDualW k else 0) =
            if r = b₁ then 1 / 2 else 0 := by
          intro r; rw [Fin.sum_univ_three]
          by_cases hrb : r = b₁
          · subst hrb; simp [chvatalDualSet, chvatalDualW, crosses_mk]; norm_num
          · simp [chvatalDualSet, crosses_mk, hrb, Ne.symm hrb]
        simp_rw [hterm]; rw [Finset.sum_ite_eq' Finset.univ b₁]; simp; norm_num
      · -- `(b₁, b₂)` (`b₁ ≠ b₂`) → crosses `b₁` (`1/2`) and `b₂` (`1/2`) → load `1`
        have hne : b₁ ≠ b₂ := hadj
        have hterm : ∀ r : Fin (2 * ℓ + 1),
            (∑ k : Fin 3, if crosses (chvatalDualSet ℓ r k)
              s(.inr (.inl b₁), .inr (.inl b₂)) = true then chvatalDualW k else 0) =
            (if r = b₁ then (1 : ℚ) / 2 else 0) + (if r = b₂ then 1 / 2 else 0) := by
          intro r; rw [Fin.sum_univ_three]
          by_cases h1 : r = b₁
          · subst h1; simp [chvatalDualSet, chvatalDualW, crosses_mk, hne, Ne.symm hne]; norm_num
          · by_cases h2 : r = b₂
            · subst h2; simp [chvatalDualSet, chvatalDualW, crosses_mk, h1, Ne.symm h1]; norm_num
            · simp [chvatalDualSet, crosses_mk, h1, h2, Ne.symm h1, Ne.symm h2]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ b₁, Finset.sum_ite_eq' Finset.univ b₂]
        simp; norm_num
      · -- `(b₁, i₂)` (`b₁ = i₂`) → crosses `(b₁, 0)` and `(b₁, 1)` → load `1`
        have heq : b₁ = i₂ := hadj
        subst heq
        have hterm : ∀ r : Fin (2 * ℓ + 1),
            (∑ k : Fin 3, if crosses (chvatalDualSet ℓ r k)
              s(.inr (.inl b₁), .inr (.inr b₁)) = true then chvatalDualW k else 0) =
            if r = b₁ then 1 else 0 := by
          intro r; rw [Fin.sum_univ_three]
          by_cases hr : r = b₁
          · subst hr; simp [chvatalDualSet, chvatalDualW, crosses_mk]; norm_num
          · simp [chvatalDualSet, crosses_mk, hr, Ne.symm hr]
        simp_rw [hterm]; rw [Finset.sum_ite_eq' Finset.univ b₁]; simp
      · -- `(i₁, a₂)` → load `1`
        have hterm : ∀ r : Fin (2 * ℓ + 1),
            (∑ k : Fin 3, if crosses (chvatalDualSet ℓ r k)
              s(.inr (.inr i₁), .inl a₂) = true then chvatalDualW k else 0) =
            if r = i₁ then 1 else 0 := by
          intro r; rw [Fin.sum_univ_three]
          by_cases hri : r = i₁
          · subst hri; simp [chvatalDualSet, chvatalDualW, crosses_mk]; norm_num
          · simp [chvatalDualSet, crosses_mk, hri, Ne.symm hri]
        simp_rw [hterm]; rw [Finset.sum_ite_eq' Finset.univ i₁]; simp
      · -- `(i₁, b₂)` (`i₁ = b₂`) → load `1`
        have heq : i₁ = b₂ := hadj
        subst heq
        have hterm : ∀ r : Fin (2 * ℓ + 1),
            (∑ k : Fin 3, if crosses (chvatalDualSet ℓ r k)
              s(.inr (.inr i₁), .inr (.inl i₁)) = true then chvatalDualW k else 0) =
            if r = i₁ then 1 else 0 := by
          intro r; rw [Fin.sum_univ_three]
          by_cases hr : r = i₁
          · subst hr; simp [chvatalDualSet, chvatalDualW, crosses_mk]; norm_num
          · simp [chvatalDualSet, crosses_mk, hr, Ne.symm hr]
        simp_rw [hterm]; rw [Finset.sum_ite_eq' Finset.univ i₁]; simp
      · exact hadj.elim

theorem chvatalSplitDualCert_dualObj {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (chvatalSplitDualCert hℓ).dualObj = (10 * (ℓ : ℚ) + 5) / 2 := by
  unfold SEPDualCert.dualObj chvatalSplitDualCert
  dsimp only
  rw [Fintype.sum_prod_type]
  dsimp only
  have hinner : (∑ k : Fin 3, chvatalDualW k) = 5 / 4 := by
    rw [Fin.sum_univ_three]; dsimp only [chvatalDualW]; norm_num
  rw [Finset.sum_congr rfl fun _ _ => hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Universal dual lower bound on `ChvatalSplit ℓ` for EVERY unbounded `SEP` solution `f`. -/
theorem chvatalSplit_sep_lower_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {f : Sym2 (ChvatalSplitVert ℓ) → ℚ} (hf : IsUnboundedSEP (ChvatalSplit ℓ) f) :
    (10 * (ℓ : ℚ) + 5) / 2 ≤ totalWeight (ChvatalSplit ℓ) f := by
  have h := (chvatalSplitDualCert hℓ).weak_duality hf
  rwa [chvatalSplitDualCert_dualObj hℓ] at h

/-- Corollary: `ChvatalSplit ℓ` is NOT fractionally Hamiltonian for any `ℓ ≥ 1`. -/
theorem chvatalSplit_not_sep_feasible {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ¬∃ f : Sym2 (ChvatalSplitVert ℓ) → ℚ, IsSEPPolytope (ChvatalSplit ℓ) f := by
  apply (chvatalSplitDualCert hℓ).not_sep_polytope_of_card_lt
  rw [chvatalSplitDualCert_dualObj hℓ, card_chvatalSplitVert]
  push_cast
  linarith

/-! ### Theorem 3.2 Matching Bounded Primal (`totalWeight = (10*ℓ + 5)/2` in `[0, 1]^E`) -/

/-- Symmetric primal edge weighting for `ChvatalSplit ℓ` (`ℓ ≥ 1`):
- `f(i_r, b_r) = 1`,
- `f(i_r, a) = 1 / ℓ`,
- `f(b_r, b_s) = 1 / 2` along the Hamiltonian cycle `s = cycNext r ∨ r = cycNext s` of `B`. -/
def chvatalSplitPrimalW (ℓ : ℕ) : ChvatalSplitVert ℓ → ChvatalSplitVert ℓ → ℚ
  | .inl _, .inl _ => 0
  | .inl _, .inr (.inl _) => 0
  | .inl _, .inr (.inr _) => 1 / (ℓ : ℚ)
  | .inr (.inl _), .inl _ => 0
  | .inr (.inr _), .inl _ => 1 / (ℓ : ℚ)
  | .inr (.inl r₁), .inr (.inl r₂) =>
      if r₂ = cycNext r₁ ∨ r₁ = cycNext r₂ then 1 / 2 else 0
  | .inr (.inl r₁), .inr (.inr r₂) => if r₁ = r₂ then 1 else 0
  | .inr (.inr r₁), .inr (.inl r₂) => if r₁ = r₂ then 1 else 0
  | .inr (.inr _), .inr (.inr _) => 0

theorem chvatalSplitPrimalW_symm (ℓ : ℕ) (x y : ChvatalSplitVert ℓ) :
    chvatalSplitPrimalW ℓ x y = chvatalSplitPrimalW ℓ y x := by
  rcases x with a₁ | (b₁ | i₁) <;> rcases y with a₂ | (b₂ | i₂) <;>
    simp only [chvatalSplitPrimalW, or_comm, eq_comm]

theorem chvatalSplitPrimalW_supp {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x y : ChvatalSplitVert ℓ)
    (h : ¬(ChvatalSplit ℓ).Adj x y) : chvatalSplitPrimalW ℓ x y = 0 := by
  rcases x with a₁ | (b₁ | i₁) <;> rcases y with a₂ | (b₂ | i₂)
  · rfl
  · exact (h trivial).elim
  · exact (h trivial).elim
  · exact (h trivial).elim
  · have heq : b₁ = b₂ := by
      by_contra hne; exact h hne
    subst heq
    have hne_cyc : b₁ ≠ cycNext b₁ := (cycNext_ne_self (by omega) b₁).symm
    simp [chvatalSplitPrimalW, hne_cyc]
  · have hne : b₁ ≠ i₂ := h
    simp [chvatalSplitPrimalW, hne]
  · exact (h trivial).elim
  · have hne : i₁ ≠ b₂ := h
    simp [chvatalSplitPrimalW, hne]
  · rfl

/-- Explicit bounded `SEP` primal vector for `ChvatalSplit ℓ`. -/
def chvatalSplitPrimal (ℓ : ℕ) : Sym2 (ChvatalSplitVert ℓ) → ℚ :=
  sym2Weight (chvatalSplitPrimalW ℓ) (chvatalSplitPrimalW_symm ℓ)

private theorem cycNext_ne_cycPrev_odd {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (r : Fin (2 * ℓ + 1)) :
    cycNext r ≠ cycPrev r :=
  cycNext_ne_cycPrev (by omega) r

/-- Helper: on a cycle `Fin n` (`n ≥ 1`), any proper nonempty subset `S` has both an outgoing
arc `(r, cycNext r)` with `r ∈ S, cycNext r ∉ S` and an incoming arc with `r ∉ S, cycNext r ∈ S`. -/
private theorem exists_cycle_cut_arcs {n : ℕ} (_hn : 1 ≤ n) (S : Finset (Fin n))
    (hne : S.Nonempty) (hnu : S ≠ Finset.univ) :
    (∃ r : Fin n, r ∈ S ∧ cycNext r ∉ S) ∧ (∃ r : Fin n, r ∉ S ∧ cycNext r ∈ S) := by
  have hiter : ∀ (i₀ : Fin n) (k : ℕ), (cycNext^[k] i₀).val = (i₀.val + k) % n := by
    intro i₀ k
    induction k with
    | zero => simp [Nat.mod_eq_of_lt i₀.isLt]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change ((cycNext^[k] i₀).val + 1) % n = (i₀.val + (k + 1)) % n
      rw [ih, Nat.mod_add_mod, Nat.add_assoc]
  have hreach : ∀ a b : Fin n, ∃ k : ℕ, cycNext^[k] a = b := by
    intro a b
    refine ⟨(b.val + n - a.val) % n, ?_⟩
    ext
    rw [hiter]
    have ha := a.isLt; have hb := b.isLt
    have h1 : (a.val + (b.val + n - a.val) % n) % n = (a.val + (b.val + n - a.val)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : a.val + (b.val + n - a.val) = b.val + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  obtain ⟨a, ha⟩ := hne
  have hex_out : ∃ b : Fin n, b ∉ S := by
    by_contra hall; push Not at hall; exact hnu (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨b, hb⟩ := hex_out
  constructor
  · have hex : ∃ k : ℕ, cycNext^[k] a ∉ S := by
      obtain ⟨k, hk⟩ := hreach a b; exact ⟨k, hk.symm ▸ hb⟩
    let k := Nat.find hex
    have hk_out : cycNext^[k] a ∉ S := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra h0; have : k = 0 := by omega
      rw [this] at hk_out; exact hk_out ha
    have hprev : cycNext^[k - 1] a ∈ S := of_not_not (Nat.find_min hex (by omega))
    refine ⟨cycNext^[k - 1] a, hprev, ?_⟩
    have hnext : cycNext (cycNext^[k - 1] a) = cycNext^[k] a := by
      rw [← Function.iterate_succ_apply' cycNext (k - 1) a]; congr 1; omega
    rwa [hnext]
  · have hex : ∃ k : ℕ, cycNext^[k] b ∈ S := by
      obtain ⟨k, hk⟩ := hreach b a; exact ⟨k, hk.symm ▸ ha⟩
    let k := Nat.find hex
    have hk_in : cycNext^[k] b ∈ S := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra h0; have : k = 0 := by omega
      rw [this] at hk_in; exact hb hk_in
    have hprev : cycNext^[k - 1] b ∉ S := Nat.find_min hex (by omega)
    refine ⟨cycNext^[k - 1] b, hprev, ?_⟩
    have hnext : cycNext (cycNext^[k - 1] b) = cycNext^[k] b := by
      rw [← Function.iterate_succ_apply' cycNext (k - 1) b]; congr 1; omega
    rwa [hnext]

/-- Primal feasibility (`IsBoundedSEP`) and exact total weight `(10*ℓ + 5)/2` of
`chvatalSplitPrimal ℓ` on `ChvatalSplit ℓ` for every `ℓ ≥ 1`. -/
theorem chvatalSplit_sep_primal {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsBoundedSEP (ChvatalSplit ℓ) (chvatalSplitPrimal ℓ) ∧
    totalWeight (ChvatalSplit ℓ) (chvatalSplitPrimal ℓ) = (10 * (ℓ : ℚ) + 5) / 2 := by
  have hℓ_pos : (0 : ℚ) < (ℓ : ℚ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ_ge1 : (1 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓ
  have hbounds : ∀ x y : ChvatalSplitVert ℓ,
      0 ≤ chvatalSplitPrimalW ℓ x y ∧ chvatalSplitPrimalW ℓ x y ≤ 1 := by
    intro x y
    rcases x with a₁ | (b₁ | i₁) <;> rcases y with a₂ | (b₂ | i₂) <;>
      dsimp only [chvatalSplitPrimalW]
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨by positivity, by rw [div_le_one hℓ_pos]; exact hℓ_ge1⟩
    · exact ⟨le_rfl, by norm_num⟩
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · exact ⟨by positivity, by rw [div_le_one hℓ_pos]; exact hℓ_ge1⟩
    · split_ifs <;> norm_num
    · exact ⟨le_rfl, by norm_num⟩
  have htot : totalWeight (ChvatalSplit ℓ) (chvatalSplitPrimal ℓ) = (10 * (ℓ : ℚ) + 5) / 2 := by
    have hhs := sum_fracDeg_eq_two_mul_totalWeight (ChvatalSplit ℓ) (chvatalSplitPrimal ℓ)
    have hsum_deg : ∑ v : ChvatalSplitVert ℓ, fracDeg (ChvatalSplit ℓ) (chvatalSplitPrimal ℓ) v =
        10 * (ℓ : ℚ) + 5 := by
      simp_rw [chvatalSplitPrimal, fracDeg_sym2Weight _ _ (chvatalSplitPrimalW_supp hℓ)]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hA : ∑ a : Fin ℓ, ∑ y : ChvatalSplitVert ℓ, chvatalSplitPrimalW ℓ (.inl a) y =
          2 * (ℓ : ℚ) + 1 := by
        have hrow : ∀ a : Fin ℓ, (∑ y : ChvatalSplitVert ℓ, chvatalSplitPrimalW ℓ (.inl a) y) =
            (2 * (ℓ : ℚ) + 1) / (ℓ : ℚ) := by
          intro a
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          simp only [chvatalSplitPrimalW, Finset.sum_const_zero, zero_add, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
        simp_rw [hrow]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hℓ_pos]
      have hB : ∑ r : Fin (2 * ℓ + 1), ∑ y : ChvatalSplitVert ℓ, chvatalSplitPrimalW ℓ (.inr (.inl r)) y =
          4 * (ℓ : ℚ) + 2 := by
        have hrow : ∀ r : Fin (2 * ℓ + 1),
            (∑ y : ChvatalSplitVert ℓ, chvatalSplitPrimalW ℓ (.inr (.inl r)) y) = 2 := by
          intro r
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          have h0 : (∑ a : Fin ℓ, chvatalSplitPrimalW ℓ (.inr (.inl r)) (.inl a)) = 0 := by
            simp [chvatalSplitPrimalW]
          have hI : (∑ s : Fin (2 * ℓ + 1), chvatalSplitPrimalW ℓ (.inr (.inl r)) (.inr (.inr s))) = 1 := by
            simp only [chvatalSplitPrimalW]
            have : (∑ s : Fin (2 * ℓ + 1), if r = s then (1 : ℚ) else 0) =
                ∑ s : Fin (2 * ℓ + 1), if s = r then (1 : ℚ) else 0 :=
              Finset.sum_congr rfl fun s _ => by by_cases h : r = s <;> simp [h, eq_comm]
            rw [this, Finset.sum_ite_eq' Finset.univ r]; simp
          have hC : (∑ s : Fin (2 * ℓ + 1), chvatalSplitPrimalW ℓ (.inr (.inl r)) (.inr (.inl s))) = 1 := by
            simp only [chvatalSplitPrimalW]
            have hiff : ∀ s : Fin (2 * ℓ + 1),
                (s = cycNext r ∨ r = cycNext s) ↔ (s = cycNext r ∨ s = cycPrev r) := by
              intro s
              constructor
              · rintro (h | h)
                · exact Or.inl h
                · right; rw [h, cycPrev_cycNext]
              · rintro (h | h)
                · exact Or.inl h
                · right; rw [h, cycNext_cycPrev]
            have hfilt : (Finset.univ.filter (fun s : Fin (2 * ℓ + 1) => s = cycNext r ∨ r = cycNext s)) =
                {cycNext r, cycPrev r} := by
              ext s; simp [hiff s]
            rw [← Finset.sum_filter, hfilt, Finset.sum_pair (cycNext_ne_cycPrev_odd hℓ r)]
            norm_num
          rw [h0, hC, hI]; norm_num
        simp_rw [hrow]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      have hI : ∑ r : Fin (2 * ℓ + 1), ∑ y : ChvatalSplitVert ℓ, chvatalSplitPrimalW ℓ (.inr (.inr r)) y =
          4 * (ℓ : ℚ) + 2 := by
        have hrow : ∀ r : Fin (2 * ℓ + 1),
            (∑ y : ChvatalSplitVert ℓ, chvatalSplitPrimalW ℓ (.inr (.inr r)) y) = 2 := by
          intro r
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          have hA' : (∑ a : Fin ℓ, chvatalSplitPrimalW ℓ (.inr (.inr r)) (.inl a)) = 1 := by
            simp only [chvatalSplitPrimalW, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            field_simp [ne_of_gt hℓ_pos]
          have hB' : (∑ s : Fin (2 * ℓ + 1), chvatalSplitPrimalW ℓ (.inr (.inr r)) (.inr (.inl s))) = 1 := by
            simp only [chvatalSplitPrimalW]
            have : (∑ s : Fin (2 * ℓ + 1), if r = s then (1 : ℚ) else 0) =
                ∑ s : Fin (2 * ℓ + 1), if s = r then (1 : ℚ) else 0 :=
              Finset.sum_congr rfl fun s _ => by by_cases h : r = s <;> simp [h, eq_comm]
            rw [this, Finset.sum_ite_eq' Finset.univ r]; simp
          have h0 : (∑ s : Fin (2 * ℓ + 1), chvatalSplitPrimalW ℓ (.inr (.inr r)) (.inr (.inr s))) = 0 := by
            simp [chvatalSplitPrimalW]
          rw [hA', hB', h0]; norm_num
        simp_rw [hrow]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      rw [hA, hB, hI]; ring
    linarith
  refine ⟨⟨⟨fun e _ => ?_, fun U hUne hUnu => ?_⟩, fun e _ => ?_⟩, htot⟩
  · induction e using Sym2.ind with | _ x y => exact (hbounds x y).1
  · -- Cut inequality `2 ≤ cutWeight (ChvatalSplit ℓ) (chvatalSplitPrimal ℓ) U`
    classical
    have hmain : ∀ W : Finset (ChvatalSplitVert ℓ), W.Nonempty → W ≠ Finset.univ →
        (Finset.univ.filter (fun r : Fin (2 * ℓ + 1) => (.inr (.inl r) : ChvatalSplitVert ℓ) ∈ W)) ≠ Finset.univ →
        2 ≤ cutWeight (ChvatalSplit ℓ) (chvatalSplitPrimal ℓ) W := by
      intro W hWne hWnu hWB_nu
      rw [chvatalSplitPrimal, cutWeight_sym2Weight _ _ (chvatalSplitPrimalW_supp hℓ)]
      let sA : ℕ := (Finset.univ.filter (fun a : Fin ℓ => (.inl a : ChvatalSplitVert ℓ) ∈ W)).card
      have hsA_le : sA ≤ ℓ := by simpa [sA] using Finset.card_filter_le (Finset.univ : Finset (Fin ℓ)) _
      let lam : ℚ := (sA : ℚ) / (ℓ : ℚ)
      have hlam_nn : 0 ≤ lam := div_nonneg (Nat.cast_nonneg _) (le_of_lt hℓ_pos)
      have hlam_le1 : lam ≤ 1 := by dsimp only [lam]; rw [div_le_one hℓ_pos]; exact_mod_cast hsA_le
      let WB : Finset (Fin (2 * ℓ + 1)) :=
        Finset.univ.filter (fun r => (.inr (.inl r) : ChvatalSplitVert ℓ) ∈ W)
      let cycCut : ℚ :=
        ∑ r : Fin (2 * ℓ + 1),
          ((if (.inr (.inl r) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inl (cycNext r)) : ChvatalSplitVert ℓ) ∉ W
            then (1 : ℚ) / 2 else 0) +
           (if (.inr (.inl (cycNext r)) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inl r) : ChvatalSplitVert ℓ) ∉ W
            then (1 : ℚ) / 2 else 0))
      let pairCost (r : Fin (2 * ℓ + 1)) : ℚ :=
        (if (.inr (.inl r) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inr r) : ChvatalSplitVert ℓ) ∉ W then (1 : ℚ) else 0) +
        (if (.inr (.inr r) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inl r) : ChvatalSplitVert ℓ) ∉ W then (1 : ℚ) else 0) +
        (if (.inr (.inr r) : ChvatalSplitVert ℓ) ∉ W then lam else 0) +
        (if (.inr (.inr r) : ChvatalSplitVert ℓ) ∈ W then 1 - lam else 0)
      have hdecomp :
          (∑ x : ChvatalSplitVert ℓ, ∑ y : ChvatalSplitVert ℓ,
            if x ∈ W ∧ y ∉ W then chvatalSplitPrimalW ℓ x y else 0) =
          cycCut + ∑ r : Fin (2 * ℓ + 1), pairCost r := by
        simp_rw [Fintype.sum_sum_type]
        simp only [Finset.sum_add_distrib]
        have hAA : (∑ a₁ : Fin ℓ, ∑ a₂ : Fin ℓ,
            if (.inl a₁ : ChvatalSplitVert ℓ) ∈ W ∧ (.inl a₂ : ChvatalSplitVert ℓ) ∉ W
            then chvatalSplitPrimalW ℓ (.inl a₁) (.inl a₂) else 0) = 0 := by simp [chvatalSplitPrimalW]
        have hAB : (∑ a : Fin ℓ, ∑ r : Fin (2 * ℓ + 1),
            if (.inl a : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inl r) : ChvatalSplitVert ℓ) ∉ W
            then chvatalSplitPrimalW ℓ (.inl a) (.inr (.inl r)) else 0) = 0 := by simp [chvatalSplitPrimalW]
        have hBA : (∑ r : Fin (2 * ℓ + 1), ∑ a : Fin ℓ,
            if (.inr (.inl r) : ChvatalSplitVert ℓ) ∈ W ∧ (.inl a : ChvatalSplitVert ℓ) ∉ W
            then chvatalSplitPrimalW ℓ (.inr (.inl r)) (.inl a) else 0) = 0 := by simp [chvatalSplitPrimalW]
        have hII : (∑ r₁ : Fin (2 * ℓ + 1), ∑ r₂ : Fin (2 * ℓ + 1),
            if (.inr (.inr r₁) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inr r₂) : ChvatalSplitVert ℓ) ∉ W
            then chvatalSplitPrimalW ℓ (.inr (.inr r₁)) (.inr (.inr r₂)) else 0) = 0 := by simp [chvatalSplitPrimalW]
        have hAI : (∑ a : Fin ℓ, ∑ r : Fin (2 * ℓ + 1),
            if (.inl a : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inr r) : ChvatalSplitVert ℓ) ∉ W
            then chvatalSplitPrimalW ℓ (.inl a) (.inr (.inr r)) else 0) =
            ∑ r : Fin (2 * ℓ + 1), if (.inr (.inr r) : ChvatalSplitVert ℓ) ∉ W then lam else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : (.inr (.inr r) : ChvatalSplitVert ℓ) ∈ W
          · simp [hr]
          · simp only [hr, not_false_eq_true, and_true, ↓reduceIte, chvatalSplitPrimalW]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; dsimp only [lam, sA]; ring
        have hIA : (∑ r : Fin (2 * ℓ + 1), ∑ a : Fin ℓ,
            if (.inr (.inr r) : ChvatalSplitVert ℓ) ∈ W ∧ (.inl a : ChvatalSplitVert ℓ) ∉ W
            then chvatalSplitPrimalW ℓ (.inr (.inr r)) (.inl a) else 0) =
            ∑ r : Fin (2 * ℓ + 1), if (.inr (.inr r) : ChvatalSplitVert ℓ) ∈ W then 1 - lam else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : (.inr (.inr r) : ChvatalSplitVert ℓ) ∈ W
          · simp only [hr, true_and, ↓reduceIte, chvatalSplitPrimalW]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hc : (Finset.univ.filter (fun a : Fin ℓ => (.inl a : ChvatalSplitVert ℓ) ∉ W)).card = ℓ - sA := by
              have heq : Finset.univ.filter (fun a : Fin ℓ => (.inl a : ChvatalSplitVert ℓ) ∉ W) =
                  (Finset.univ.filter (fun a : Fin ℓ => (.inl a : ChvatalSplitVert ℓ) ∈ W))ᶜ := by
                ext a; simp
              rw [heq, Finset.card_compl, Fintype.card_fin]
            rw [hc, Nat.cast_sub hsA_le]; dsimp only [lam]
            have hℓ_ne : (ℓ : ℚ) ≠ 0 := ne_of_gt hℓ_pos
            field_simp
          · simp [hr]
        have hBI : (∑ r₁ : Fin (2 * ℓ + 1), ∑ r₂ : Fin (2 * ℓ + 1),
            if (.inr (.inl r₁) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inr r₂) : ChvatalSplitVert ℓ) ∉ W
            then chvatalSplitPrimalW ℓ (.inr (.inl r₁)) (.inr (.inr r₂)) else 0) =
            ∑ r : Fin (2 * ℓ + 1),
              if (.inr (.inl r) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inr r) : ChvatalSplitVert ℓ) ∉ W
              then (1 : ℚ) else 0 := by
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          have h1 : ∀ r₂ : Fin (2 * ℓ + 1),
              (if (.inr (.inl r₁) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inr r₂) : ChvatalSplitVert ℓ) ∉ W
               then chvatalSplitPrimalW ℓ (.inr (.inl r₁)) (.inr (.inr r₂)) else 0) =
              if r₂ = r₁ then
                (if (.inr (.inl r₁) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inr r₁) : ChvatalSplitVert ℓ) ∉ W
                 then (1 : ℚ) else 0)
              else 0 := by
            intro r₂; by_cases heq : r₂ = r₁
            · subst heq; simp [chvatalSplitPrimalW]
            · simp [chvatalSplitPrimalW, heq, Ne.symm heq]
          simp_rw [h1]; rw [Finset.sum_ite_eq' Finset.univ r₁]; simp
        have hIB : (∑ r₁ : Fin (2 * ℓ + 1), ∑ r₂ : Fin (2 * ℓ + 1),
            if (.inr (.inr r₁) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inl r₂) : ChvatalSplitVert ℓ) ∉ W
            then chvatalSplitPrimalW ℓ (.inr (.inr r₁)) (.inr (.inl r₂)) else 0) =
            ∑ r : Fin (2 * ℓ + 1),
              if (.inr (.inr r) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inl r) : ChvatalSplitVert ℓ) ∉ W
              then (1 : ℚ) else 0 := by
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          have h1 : ∀ r₂ : Fin (2 * ℓ + 1),
              (if (.inr (.inr r₁) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inl r₂) : ChvatalSplitVert ℓ) ∉ W
               then chvatalSplitPrimalW ℓ (.inr (.inr r₁)) (.inr (.inl r₂)) else 0) =
              if r₂ = r₁ then
                (if (.inr (.inr r₁) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inl r₁) : ChvatalSplitVert ℓ) ∉ W
                 then (1 : ℚ) else 0)
              else 0 := by
            intro r₂; by_cases heq : r₂ = r₁
            · subst heq; simp [chvatalSplitPrimalW]
            · simp [chvatalSplitPrimalW, heq, Ne.symm heq]
          simp_rw [h1]; rw [Finset.sum_ite_eq' Finset.univ r₁]; simp
        have hBB : (∑ r₁ : Fin (2 * ℓ + 1), ∑ r₂ : Fin (2 * ℓ + 1),
            if (.inr (.inl r₁) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inl r₂) : ChvatalSplitVert ℓ) ∉ W
            then chvatalSplitPrimalW ℓ (.inr (.inl r₁)) (.inr (.inl r₂)) else 0) = cycCut := by
          have hrow : ∀ r₁ : Fin (2 * ℓ + 1),
              (∑ r₂ : Fin (2 * ℓ + 1),
                if (.inr (.inl r₁) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inl r₂) : ChvatalSplitVert ℓ) ∉ W
                then chvatalSplitPrimalW ℓ (.inr (.inl r₁)) (.inr (.inl r₂)) else 0) =
              (if (.inr (.inl r₁) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inl (cycNext r₁)) : ChvatalSplitVert ℓ) ∉ W
               then (1 : ℚ) / 2 else 0) +
              (if (.inr (.inl r₁) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inl (cycPrev r₁)) : ChvatalSplitVert ℓ) ∉ W
               then (1 : ℚ) / 2 else 0) := by
            intro r₁
            have hpt : ∀ r₂ : Fin (2 * ℓ + 1),
                (if (.inr (.inl r₁) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inl r₂) : ChvatalSplitVert ℓ) ∉ W
                 then chvatalSplitPrimalW ℓ (.inr (.inl r₁)) (.inr (.inl r₂)) else 0) =
                (if r₂ = cycNext r₁ then
                  (if (.inr (.inl r₁) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inl (cycNext r₁)) : ChvatalSplitVert ℓ) ∉ W
                   then (1 : ℚ) / 2 else 0)
                else 0) +
                (if r₂ = cycPrev r₁ then
                  (if (.inr (.inl r₁) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inl (cycPrev r₁)) : ChvatalSplitVert ℓ) ∉ W
                   then (1 : ℚ) / 2 else 0)
                else 0) := by
              intro r₂
              have hne := cycNext_ne_cycPrev_odd hℓ r₁
              by_cases h1 : r₂ = cycNext r₁
              · subst h1; simp [chvatalSplitPrimalW, hne]
              · by_cases h2 : r₂ = cycPrev r₁
                · subst h2; simp [chvatalSplitPrimalW, hne.symm, cycNext_cycPrev]
                · have h2' : r₁ ≠ cycNext r₂ := fun hc => h2 (by rw [hc, cycPrev_cycNext])
                  simp [chvatalSplitPrimalW, h1, h2, h2']
            simp_rw [hpt]
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (cycNext r₁),
              Finset.sum_ite_eq' Finset.univ (cycPrev r₁)]
            simp
          simp_rw [hrow, Finset.sum_add_distrib]
          dsimp only [cycCut]
          rw [Finset.sum_add_distrib]
          congr 1
          let eCyc : Fin (2 * ℓ + 1) ≃ Fin (2 * ℓ + 1) :=
            { toFun := cycNext, invFun := cycPrev,
              left_inv := cycPrev_cycNext, right_inv := cycNext_cycPrev }
          rw [← Equiv.sum_comp eCyc]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [eCyc, cycPrev_cycNext]
        rw [hAA, hAB, hBA, hII, hAI, hIA, hBI, hIB, hBB]
        simp only [pairCost, Finset.sum_add_distrib]
        ring
      rw [hdecomp]
      have hpair_nn : ∀ r : Fin (2 * ℓ + 1), 0 ≤ pairCost r := by
        intro r; dsimp only [pairCost]; split_ifs <;> linarith
      have hcyc_nn : 0 ≤ cycCut := Finset.sum_nonneg fun r _ => by split_ifs <;> norm_num
      by_cases hWB_ne : WB.Nonempty
      · -- Case 1: `WB` is nonempty and proper → `cycCut ≥ 1` and `pairCost r₁ + pairCost r₂ ≥ 1`
        obtain ⟨⟨r1, hr1_in, hr1_out⟩, ⟨r2, hr2_out, hr2_in⟩⟩ :=
          exists_cycle_cut_arcs (by omega : 1 ≤ 2 * ℓ + 1) WB hWB_ne hWB_nu
        have hcyc_ge1 : 1 ≤ cycCut := by
          have h1 : (1 : ℚ) / 2 ≤ ∑ r : Fin (2 * ℓ + 1),
              if (.inr (.inl r) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inl (cycNext r)) : ChvatalSplitVert ℓ) ∉ W
              then (1 : ℚ) / 2 else 0 := by
            have hmem1 : (.inr (.inl r1) : ChvatalSplitVert ℓ) ∈ W := (Finset.mem_filter.mp hr1_in).2
            have hmem2 : (.inr (.inl (cycNext r1)) : ChvatalSplitVert ℓ) ∉ W := fun h =>
              hr1_out (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hs := Finset.single_le_sum (s := Finset.univ)
              (f := fun r : Fin (2 * ℓ + 1) =>
                if (.inr (.inl r) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inl (cycNext r)) : ChvatalSplitVert ℓ) ∉ W
                then (1 : ℚ) / 2 else 0)
              (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ r1)
            simpa [hmem1, hmem2] using hs
          have h2 : (1 : ℚ) / 2 ≤ ∑ r : Fin (2 * ℓ + 1),
              if (.inr (.inl (cycNext r)) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inl r) : ChvatalSplitVert ℓ) ∉ W
              then (1 : ℚ) / 2 else 0 := by
            have hmem1 : (.inr (.inl (cycNext r2)) : ChvatalSplitVert ℓ) ∈ W := (Finset.mem_filter.mp hr2_in).2
            have hmem2 : (.inr (.inl r2) : ChvatalSplitVert ℓ) ∉ W := fun h =>
              hr2_out (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hs := Finset.single_le_sum (s := Finset.univ)
              (f := fun r : Fin (2 * ℓ + 1) =>
                if (.inr (.inl (cycNext r)) : ChvatalSplitVert ℓ) ∈ W ∧ (.inr (.inl r) : ChvatalSplitVert ℓ) ∉ W
                then (1 : ℚ) / 2 else 0)
              (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ r2)
            simpa [hmem1, hmem2] using hs
          dsimp only [cycCut]; rw [Finset.sum_add_distrib]; linarith
        have hr12_ne : r1 ≠ r2 := fun h => hr2_out (h ▸ hr1_in)
        have hp1 : 1 - lam ≤ pairCost r1 := by
          have hb1 : (.inr (.inl r1) : ChvatalSplitVert ℓ) ∈ W := (Finset.mem_filter.mp hr1_in).2
          dsimp only [pairCost]
          by_cases hi1 : (.inr (.inr r1) : ChvatalSplitVert ℓ) ∈ W
          · simp [hb1, hi1]
          · simp [hb1, hi1]; linarith
        have hp2 : lam ≤ pairCost r2 := by
          have hb2 : (.inr (.inl r2) : ChvatalSplitVert ℓ) ∉ W := fun h =>
            hr2_out (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          dsimp only [pairCost]
          by_cases hi2 : (.inr (.inr r2) : ChvatalSplitVert ℓ) ∈ W
          · simp [hb2, hi2]; linarith
          · simp [hb2, hi2]
        have hpair_ge1 : 1 ≤ ∑ r : Fin (2 * ℓ + 1), pairCost r := by
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (s := ({r1, r2} : Finset (Fin (2 * ℓ + 1))))
            (t := Finset.univ) (Finset.subset_univ _) (fun r _ _ => hpair_nn r)
          rw [Finset.sum_pair hr12_ne] at hle
          linarith
        linarith
      · -- Case 2: `WB = ∅` (no vertex of `B` is in `W`)
        have hB_out : ∀ r : Fin (2 * ℓ + 1), (.inr (.inl r) : ChvatalSplitVert ℓ) ∉ W := fun r h =>
          hWB_ne ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩⟩
        let WI : Finset (Fin (2 * ℓ + 1)) :=
          Finset.univ.filter (fun r => (.inr (.inr r) : ChvatalSplitVert ℓ) ∈ W)
        have hsum_pair : ∑ r : Fin (2 * ℓ + 1), pairCost r =
            (WI.card : ℚ) * (2 - lam) + ((2 * (ℓ : ℚ) + 1) - (WI.card : ℚ)) * lam := by
          have hpt : ∀ r : Fin (2 * ℓ + 1), pairCost r =
              if r ∈ WI then 2 - lam else lam := by
            intro r
            dsimp only [pairCost]
            by_cases hr : r ∈ WI
            · have hrW : (.inr (.inr r) : ChvatalSplitVert ℓ) ∈ W := (Finset.mem_filter.mp hr).2
              simp [hr, hrW, hB_out r]; ring
            · have hrW : (.inr (.inr r) : ChvatalSplitVert ℓ) ∉ W := fun h =>
                hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
              simp [hr, hrW, hB_out r]
          simp_rw [hpt, Finset.sum_ite]
          have hf1 : Finset.univ.filter (fun r : Fin (2 * ℓ + 1) => r ∈ WI) = WI := by ext r; simp
          have hf2 : (Finset.univ.filter (fun r : Fin (2 * ℓ + 1) => r ∉ WI)).card = 2 * ℓ + 1 - WI.card := by
            have heq : Finset.univ.filter (fun r : Fin (2 * ℓ + 1) => r ∉ WI) = WIᶜ := by ext r; simp
            rw [heq, Finset.card_compl, Fintype.card_fin]
          have hWI_le : WI.card ≤ 2 * ℓ + 1 := by simpa using Finset.card_le_univ WI
          rw [hf1, Finset.sum_const, Finset.sum_const, hf2, nsmul_eq_mul, nsmul_eq_mul,
            Nat.cast_sub hWI_le]
          push_cast; ring
        rw [hsum_pair]
        by_cases hWI0 : WI.card = 0
        · -- `W ⊆ A`, so `sA ≥ 1`
          have hsA_ge1 : 1 ≤ sA := by
            obtain ⟨z, hzW⟩ := hWne
            rcases z with a | (r | r)
            · exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hzW⟩⟩
            · exact (hB_out r hzW).elim
            · have hr : r ∈ WI := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hzW⟩
              rw [Finset.card_eq_zero.mp hWI0] at hr; exact (Finset.notMem_empty _ hr).elim
          have hsA_q : (1 : ℚ) ≤ (sA : ℚ) := by exact_mod_cast hsA_ge1
          have hlam_ge : 1 / (ℓ : ℚ) ≤ lam := by
            dsimp only [lam]; exact div_le_div_of_nonneg_right hsA_q (le_of_lt hℓ_pos)
          simp only [hWI0, Nat.cast_zero, zero_mul, sub_zero, zero_add]
          have h1 : (2 * (ℓ : ℚ) + 1) * (1 / (ℓ : ℚ)) ≤ (2 * (ℓ : ℚ) + 1) * lam :=
            mul_le_mul_of_nonneg_left hlam_ge (by linarith)
          have h2 : (2 : ℚ) ≤ (2 * (ℓ : ℚ) + 1) * (1 / (ℓ : ℚ)) := by
            rw [mul_one_div, le_div_iff₀ hℓ_pos]; linarith
          linarith
        · by_cases hWI1 : WI.card = 1
          · simp only [hWI1, Nat.cast_one, one_mul]
            nlinarith
          · have hWI_ge2 : (2 : ℚ) ≤ (WI.card : ℚ) := by exact_mod_cast (by omega : 2 ≤ WI.card)
            have hWI_le : (WI.card : ℚ) ≤ 2 * (ℓ : ℚ) + 1 := by
              exact_mod_cast (show WI.card ≤ 2 * ℓ + 1 by simpa using Finset.card_le_univ WI)
            nlinarith
    by_cases hUB : (Finset.univ.filter (fun r : Fin (2 * ℓ + 1) => (.inr (.inl r) : ChvatalSplitVert ℓ) ∈ U)) = Finset.univ
    · rw [← cutWeight_compl]
      have hUc_ne : Uᶜ.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hempty
        exact hUnu hempty
      have hUc_nu : Uᶜ ≠ Finset.univ := by
        intro heq; rw [Finset.compl_eq_univ_iff] at heq; exact hUne.ne_empty heq
      have hUcB : (Finset.univ.filter (fun r : Fin (2 * ℓ + 1) => (.inr (.inl r) : ChvatalSplitVert ℓ) ∈ Uᶜ)) ≠ Finset.univ := by
        intro heq
        let r0 : Fin (2 * ℓ + 1) := ⟨0, by omega⟩
        have h1 : r0 ∈ Finset.univ.filter (fun r : Fin (2 * ℓ + 1) => (.inr (.inl r) : ChvatalSplitVert ℓ) ∈ U) := by
          rw [hUB]; exact Finset.mem_univ r0
        have h2 : r0 ∈ Finset.univ.filter (fun r : Fin (2 * ℓ + 1) => (.inr (.inl r) : ChvatalSplitVert ℓ) ∈ Uᶜ) := by
          rw [heq]; exact Finset.mem_univ r0
        simp only [Finset.mem_filter, Finset.mem_compl] at h1 h2
        exact h2.2 h1.2
      exact hmain Uᶜ hUc_ne hUc_nu hUcB
    · exact hmain U hUne hUnu hUB
  · induction e using Sym2.ind with | _ x y => exact (hbounds x y).2

/-- **Theorem 3.2 (Exact `SEP` Optimum of Chvátal's Split Family `G_ℓ`)**:
For every `ℓ ≥ 1`, `ChvatalSplit ℓ` (`n = 5*ℓ + 2`, non-Hamiltonian, exact toughness
`3*ℓ / (2*ℓ + 1)`) has exact `SEP` LP optimum `(10*ℓ + 5)/2 = n + 1/2` simultaneously under
both bounded `[0, 1]^E` and unbounded `x_e ≥ 0` conventions (zero duality gap). -/
theorem theorem3_2_chvatalSplit_sep_opt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Fintype.card (ChvatalSplitVert ℓ) = 5 * ℓ + 2 ∧
    ¬(ChvatalSplit ℓ).IsHamiltonian ∧
    IsTough (ChvatalSplit ℓ) ((3 * (ℓ : ℚ)) / (2 * (ℓ : ℚ) + 1)) ∧
    (∀ t : ℚ, IsTough (ChvatalSplit ℓ) t → t ≤ (3 * (ℓ : ℚ)) / (2 * (ℓ : ℚ) + 1)) ∧
    (∃ f, IsBoundedSEP (ChvatalSplit ℓ) f ∧ totalWeight (ChvatalSplit ℓ) f = (10 * (ℓ : ℚ) + 5) / 2) ∧
    (∀ f, IsUnboundedSEP (ChvatalSplit ℓ) f → (10 * (ℓ : ℚ) + 5) / 2 ≤ totalWeight (ChvatalSplit ℓ) f) ∧
    (¬∃ f, IsSEPPolytope (ChvatalSplit ℓ) f) :=
  ⟨card_chvatalSplitVert ℓ,
   chvatalSplit_not_isHamiltonian hℓ,
   chvatalSplit_isTough hℓ,
   fun _ hT => chvatalSplit_toughness_le hℓ hT,
   ⟨chvatalSplitPrimal ℓ, chvatalSplit_sep_primal hℓ⟩,
   fun _ hf => chvatalSplit_sep_lower_bound hℓ hf,
   chvatalSplit_not_sep_feasible hℓ⟩

/-- Concrete Chvátal split benchmarks `G_1` (`n = 7, τ = 1, OPT_SEP = 15/2`) and
`G_2` (`n = 12, τ = 6/5, OPT_SEP = 25/2`). -/
theorem chvatalSplit_G1_G2_benchmarks :
    (Fintype.card (ChvatalSplitVert 1) = 7 ∧ ¬(ChvatalSplit 1).IsHamiltonian ∧
      IsTough (ChvatalSplit 1) 1 ∧
      (∃ f, IsBoundedSEP (ChvatalSplit 1) f ∧ totalWeight (ChvatalSplit 1) f = 15 / 2) ∧
      (∀ f, IsUnboundedSEP (ChvatalSplit 1) f → (15 : ℚ) / 2 ≤ totalWeight (ChvatalSplit 1) f)) ∧
    (Fintype.card (ChvatalSplitVert 2) = 12 ∧ ¬(ChvatalSplit 2).IsHamiltonian ∧
      IsTough (ChvatalSplit 2) (6 / 5) ∧
      (∃ f, IsBoundedSEP (ChvatalSplit 2) f ∧ totalWeight (ChvatalSplit 2) f = 25 / 2) ∧
      (∀ f, IsUnboundedSEP (ChvatalSplit 2) f → (25 : ℚ) / 2 ≤ totalWeight (ChvatalSplit 2) f)) := by
  obtain ⟨_, h1nh, h1t, _, h1p, h1lb, _⟩ := theorem3_2_chvatalSplit_sep_opt (ℓ := 1) (by decide)
  obtain ⟨_, h2nh, h2t, _, h2p, h2lb, _⟩ := theorem3_2_chvatalSplit_sep_opt (ℓ := 2) (by decide)
  norm_num at h1t h1p h1lb h2t h2p h2lb
  exact ⟨⟨by rw [card_chvatalSplitVert], h1nh, h1t, h1p, h1lb⟩,
         ⟨by rw [card_chvatalSplitVert], h2nh, h2t, h2p, h2lb⟩⟩

end ChvatalSplitFamily

/-! ## Petersen Fractional Hamiltonicity (`f ≡ 2/3` in `SEP(Petersen)`) -/

section PetersenSEP

/-- Symmetric edge weighting `2/3` on every edge of the Petersen graph. -/
def petersenPrimalW (u v : Fin 10) : ℚ :=
  if petersenGraph.Adj u v then 2 / 3 else 0

theorem petersenPrimalW_symm (u v : Fin 10) : petersenPrimalW u v = petersenPrimalW v u := by
  dsimp only [petersenPrimalW]
  by_cases h : petersenGraph.Adj u v
  · simp [h, h.symm]
  · have h' : ¬petersenGraph.Adj v u := fun ha => h ha.symm
    simp [h, h']

/-- Uniform fractional `2`-factor `f ≡ 2/3` on the Petersen graph. -/
def petersenPrimal : Sym2 (Fin 10) → ℚ :=
  sym2Weight petersenPrimalW petersenPrimalW_symm

/-- Structural proof that the Petersen graph is 3-edge-connected (every proper nonempty cut
`U ⊂ Fin 10` has at least `3` crossing edges), using only 3-regularity and triangle-freeness. -/
theorem petersen_three_edge_connected (U : Finset (Fin 10)) (hUne : U.Nonempty) (hUnu : U ≠ Finset.univ) :
    3 ≤ ∑ u ∈ U, ∑ v ∈ Uᶜ, if petersenGraph.Adj u v then 1 else 0 := by
  have hsmall : ∀ W : Finset (Fin 10), W.Nonempty → W.card ≤ 5 →
      3 ≤ ∑ u ∈ W, ∑ v ∈ Wᶜ, if petersenGraph.Adj u v then 1 else 0 := by
    intro W hWne hWle5
    let dIn (u : Fin 10) : ℕ := (W.filter (fun v => petersenGraph.Adj u v)).card
    let dOut (u : Fin 10) : ℕ := (Wᶜ.filter (fun v => petersenGraph.Adj u v)).card
    have hdeg_split : ∀ u : Fin 10, dIn u + dOut u = 3 := by
      intro u
      have hdisj : Disjoint (W.filter (fun v => petersenGraph.Adj u v))
          (Wᶜ.filter (fun v => petersenGraph.Adj u v)) := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        exact (Finset.mem_compl.mp (Finset.mem_filter.mp hv2).1) (Finset.mem_filter.mp hv1).1
      have hunion : (W.filter (fun v => petersenGraph.Adj u v)) ∪
          (Wᶜ.filter (fun v => petersenGraph.Adj u v)) = petersenGraph.neighborFinset u := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, SimpleGraph.mem_neighborFinset]
        tauto
      have hc := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree,
        petersen_degree_three u] at hc
      exact hc
    have hout_eq : (∑ u ∈ W, ∑ v ∈ Wᶜ, if petersenGraph.Adj u v then 1 else 0) = ∑ u ∈ W, dOut u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [dOut]
      rw [Finset.card_filter]
    rw [hout_eq]
    have hsum_3 : (∑ u ∈ W, dIn u) + (∑ u ∈ W, dOut u) = 3 * W.card := by
      rw [← Finset.sum_add_distrib]
      have : ∑ u ∈ W, (dIn u + dOut u) = ∑ _u ∈ W, 3 := Finset.sum_congr rfl fun u _ => hdeg_split u
      rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
    have hdIn_le3 : ∀ u : Fin 10, dIn u ≤ 3 := fun u => by have := hdeg_split u; omega
    have hdIn_lt_W : ∀ u ∈ W, dIn u ≤ W.card - 1 := by
      intro u hu
      have hsub : W.filter (fun v => petersenGraph.Adj u v) ⊆ W.erase u := by
        intro v hv
        rw [Finset.mem_filter] at hv
        refine Finset.mem_erase.mpr ⟨fun hvu => petersenGraph.loopless.irrefl u (hvu ▸ hv.2), hv.1⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hu])
    by_contra hlt3
    push Not at hlt3
    have hsum_in_ge : 3 * W.card - 2 ≤ ∑ u ∈ W, dIn u := by omega
    have hWpos : 1 ≤ W.card := hWne.card_pos
    have hcases : W.card = 1 ∨ W.card = 2 ∨ W.card = 3 ∨ W.card = 4 ∨ W.card = 5 := by omega
    rcases hcases with h1 | h2 | h3 | h4 | h5
    · have h0 : ∑ u ∈ W, dIn u ≤ ∑ _u ∈ W, 0 := Finset.sum_le_sum fun u hu => by have := hdIn_lt_W u hu; omega
      rw [Finset.sum_const_zero] at h0; omega
    · have hle : ∑ u ∈ W, dIn u ≤ ∑ _u ∈ W, 1 := Finset.sum_le_sum fun u hu => by have := hdIn_lt_W u hu; omega
      simp [h2] at hle; omega
    · have hle : ∑ u ∈ W, dIn u ≤ ∑ _u ∈ W, 2 := Finset.sum_le_sum fun u hu => by have := hdIn_lt_W u hu; omega
      simp [h3] at hle; omega
    · -- `|W| = 4`, `∑ dIn ≥ 10`: at least 2 vertices `a ≠ b` have `dIn = 3` → triangle!
      let D3 := W.filter (fun u => dIn u = 3)
      have hD3_ge2 : 2 ≤ D3.card := by
        have hpart : ∑ u ∈ W, dIn u ≤ 2 * W.card + D3.card := by
          have hpt : ∀ u ∈ W, dIn u ≤ 2 + if dIn u = 3 then 1 else 0 := fun u _ => by
            have := hdIn_le3 u; split_ifs <;> omega
          have h := Finset.sum_le_sum hpt
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm W.card 2,
            ← Finset.card_filter] at h
          exact h
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < D3.card)
      have haW : a ∈ W := (Finset.mem_filter.mp ha).1
      have ha3 : dIn a = 3 := (Finset.mem_filter.mp ha).2
      have hbW : b ∈ W := (Finset.mem_filter.mp hb).1
      have hb3 : dIn b = 3 := (Finset.mem_filter.mp hb).2
      have hNa_eq : W.filter (fun v => petersenGraph.Adj a v) = W.erase a := by
        refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
        · rw [Finset.mem_filter] at hv
          exact Finset.mem_erase.mpr ⟨fun h => petersenGraph.loopless.irrefl a (h ▸ hv.2), hv.1⟩
        · rw [Finset.card_erase_of_mem haW]; dsimp only [dIn] at ha3; omega
      have hNb_eq : W.filter (fun v => petersenGraph.Adj b v) = W.erase b := by
        refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
        · rw [Finset.mem_filter] at hv
          exact Finset.mem_erase.mpr ⟨fun h => petersenGraph.loopless.irrefl b (h ▸ hv.2), hv.1⟩
        · rw [Finset.card_erase_of_mem hbW]; dsimp only [dIn] at hb3; omega
      have hab_adj : petersenGraph.Adj a b := by
        have : b ∈ W.filter (fun v => petersenGraph.Adj a v) := by rw [hNa_eq]; exact Finset.mem_erase.mpr ⟨hab.symm, hbW⟩
        exact (Finset.mem_filter.mp this).2
      have hrem_pos : 0 < (W \ {a, b}).card := by
        have := Finset.card_sdiff_add_card_inter W {a, b}
        have : (W ∩ {a, b}).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
        omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hrem_pos
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      have hac : petersenGraph.Adj a c := by
        have : c ∈ W.filter (fun v => petersenGraph.Adj a v) := by rw [hNa_eq]; exact Finset.mem_erase.mpr ⟨hc.2.1, hc.1⟩
        exact (Finset.mem_filter.mp this).2
      have hbc : petersenGraph.Adj b c := by
        have : c ∈ W.filter (fun v => petersenGraph.Adj b v) := by rw [hNb_eq]; exact Finset.mem_erase.mpr ⟨hc.2.2, hc.1⟩
        exact (Finset.mem_filter.mp this).2
      exact petersen_no_triangle a b c hab_adj hbc hac
    · -- `|W| = 5`, `∑ dIn ≥ 13`: at least 3 vertices have `dIn = 3`; yet any `a` with `dIn a = 3`
      -- forces its 3 neighbors in `W` to be pairwise non-adjacent, so each has `dIn ≤ 2`!
      let D3 := W.filter (fun u => dIn u = 3)
      have hD3_ge3 : 3 ≤ D3.card := by
        have hpart : ∑ u ∈ W, dIn u ≤ 2 * W.card + D3.card := by
          have hpt : ∀ u ∈ W, dIn u ≤ 2 + if dIn u = 3 then 1 else 0 := fun u _ => by
            have := hdIn_le3 u; split_ifs <;> omega
          have h := Finset.sum_le_sum hpt
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm W.card 2,
            ← Finset.card_filter] at h
          exact h
        omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < D3.card)
      have ha3 : dIn a = 3 := (Finset.mem_filter.mp ha).2
      let Na := W.filter (fun v => petersenGraph.Adj a v)
      have hNa_sub : Na ⊆ W := Finset.filter_subset _ _
      have hNa_card : Na.card = 3 := ha3
      have hNa_disj : Disjoint D3 Na := by
        rw [Finset.disjoint_left]; intro x hxD hxNa
        have hx3 : dIn x = 3 := (Finset.mem_filter.mp hxD).2
        have hax : petersenGraph.Adj a x := (Finset.mem_filter.mp hxNa).2
        have hNx_sub : W.filter (fun v => petersenGraph.Adj x v) ⊆ W \ Na := by
          intro v hv
          rw [Finset.mem_filter] at hv
          refine Finset.mem_sdiff.mpr ⟨hv.1, fun hvNa => ?_⟩
          exact petersen_no_triangle a x v hax hv.2 (Finset.mem_filter.mp hvNa).2
        have hle := Finset.card_le_card hNx_sub
        have hsdiff := Finset.card_sdiff_add_card_eq_card hNa_sub
        dsimp only [dIn] at hx3
        omega
      have hun_le : (D3 ∪ Na).card ≤ W.card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hNa_sub)
      rw [Finset.card_union_of_disjoint hNa_disj] at hun_le
      omega
  by_cases hle5 : U.card ≤ 5
  · exact hsmall U hUne hle5
  · have hUc_ne : Uᶜ.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h; exact hUnu h
    have hUc_le5 : Uᶜ.card ≤ 5 := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have h := hsmall Uᶜ hUc_ne hUc_le5
    have hsymm : (∑ u ∈ Uᶜ, ∑ v ∈ (Uᶜ)ᶜ, if petersenGraph.Adj u v then 1 else 0) =
        ∑ u ∈ U, ∑ v ∈ Uᶜ, if petersenGraph.Adj u v then 1 else 0 := by
      rw [compl_compl, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases hadj : petersenGraph.Adj u v
      · simp [hadj, hadj.symm]
      · have h' : ¬petersenGraph.Adj v u := fun ha => hadj ha.symm
        simp [hadj, h']
    rwa [hsymm] at h

/-- **Petersen Fractional Hamiltonicity**: `f ≡ 2/3` is a valid point of `SEP(Petersen)`
(contrasting with `petersen_not_isHamiltonian`). -/
theorem petersen_sep_feasible : IsSEPPolytope petersenGraph petersenPrimal := by
  have hsupp : ∀ u v : Fin 10, ¬petersenGraph.Adj u v → petersenPrimalW u v = 0 := fun u v h => by
    simp [petersenPrimalW, h]
  refine ⟨⟨⟨fun e _ => ?_, fun U hUne hUnu => ?_⟩, fun e _ => ?_⟩, fun v => ?_⟩
  · induction e using Sym2.ind with | _ u v => dsimp only [petersenPrimal, sym2Weight_mk, petersenPrimalW]; split_ifs <;> norm_num
  · rw [petersenPrimal, cutWeight_sym2Weight _ _ hsupp]
    have heq : (∑ u : Fin 10, ∑ v : Fin 10, if u ∈ U ∧ v ∉ U then petersenPrimalW u v else 0) =
        (2 / 3 : ℚ) * ((∑ u ∈ U, ∑ v ∈ Uᶜ, if petersenGraph.Adj u v then (1 : ℕ) else 0 : ℕ) : ℚ) := by
      push_cast
      rw [Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.subset_univ U)]
      · refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ Uᶜ)]
        · refine Finset.sum_congr rfl fun v hv => ?_
          have hv' : v ∉ U := Finset.mem_compl.mp hv
          simp only [hu, hv', not_false_eq_true, and_self, ↓reduceIte, petersenPrimalW]
          split_ifs <;> ring
        · intro v _ hv; have hv' : v ∈ U := by by_contra hn; exact hv (Finset.mem_compl.mpr hn)
          simp [hv']
      · intro u _ hu; refine Finset.sum_eq_zero fun v _ => by simp [hu]
    rw [heq]
    have h3 : (3 : ℚ) ≤ ((∑ u ∈ U, ∑ v ∈ Uᶜ, if petersenGraph.Adj u v then (1 : ℕ) else 0 : ℕ) : ℚ) := by
      exact_mod_cast petersen_three_edge_connected U hUne hUnu
    linarith
  · induction e using Sym2.ind with | _ u v => dsimp only [petersenPrimal, sym2Weight_mk, petersenPrimalW]; split_ifs <;> norm_num
  · rw [petersenPrimal, fracDeg_sym2Weight _ _ hsupp]
    have h1 : (∑ u : Fin 10, petersenPrimalW v u) =
        (2 / 3 : ℚ) * (petersenGraph.degree v : ℚ) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum,
        Nat.cast_one, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.subset_univ (petersenGraph.neighborFinset v))]
      · refine Finset.sum_congr rfl fun u hu => ?_
        have hadj : petersenGraph.Adj v u := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
        simp [petersenPrimalW, hadj]
      · intro u _ hu; exact hsupp v u (fun ha => hu ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha))
    rw [h1, petersen_degree_three v]; norm_num

end PetersenSEP

/-! ## Planar `(5, 6)`-Bipartite Herschel Quadrangulation Witness (`n = 11, τ = 5/6`) -/

section HerschelWitness

/-- Edge list of the 11-vertex planar `(5, 6)`-bipartite Herschel graph (`charter_check.py`). -/
def herschelEdges : List (ℕ × ℕ) :=
  [(0, 5), (0, 6), (0, 7), (0, 8),
   (1, 5), (1, 6), (1, 9),
   (2, 6), (2, 7), (2, 9), (2, 10),
   (3, 7), (3, 8), (3, 10),
   (4, 8), (4, 5), (4, 9), (4, 10)]

/-- The 11-vertex Herschel graph on `Fin 11`. -/
def herschelGraph : SimpleGraph (Fin 11) :=
  graphOfEdgeList 11 herschelEdges

instance instDecidableRelHerschel : DecidableRel herschelGraph.Adj :=
  instDecidableRelGraphOfEdgeList 11 herschelEdges

/-- Proper 2-coloring of the `(5, 6)`-bipartite Herschel graph: `{0..4}` vs `{5..10}`. -/
def herschelColor (v : Fin 11) : Bool := decide (v.val < 5)

theorem herschel_bipartite : ∀ u v : Fin 11, herschelGraph.Adj u v → herschelColor u ≠ herschelColor v := by
  decide

/-- The 11-vertex planar Herschel graph is non-Hamiltonian (odd order + bipartite). -/
theorem herschel_not_isHamiltonian : ¬herschelGraph.IsHamiltonian := by
  intro hH
  have hev := even_card_of_bipartite_isHamiltonian (by decide : 3 ≤ Fintype.card (Fin 11))
    herschelColor herschel_bipartite hH
  rw [Fintype.card_fin] at hev
  exact (by decide : ¬Even 11) hev

/-- Upper bound `τ(Herschel) ≤ 5/6` via the 5-vertex bipartition cut `S = {0, 1, 2, 3, 4}`. -/
theorem herschel_toughness_le_5_6 {t : ℚ} (hT : IsTough herschelGraph t) : t ≤ 5 / 6 := by
  let S : Finset (Fin 11) := {0, 1, 2, 3, 4}
  have hS5 : S.card = 5 := by decide
  have hcomp6 : 6 ≤ compAfterDelete herschelGraph S := by
    unfold compAfterDelete
    have hnoE : ∀ x y : Fin 11, x ∉ S → y ∉ S → ¬herschelGraph.Adj x y := by decide
    have hle := card_le_numComponents_of_adj_eq (G := herschelGraph.induce (S : Set (Fin 11))ᶜ)
      (fun x : ↑(S : Set (Fin 11))ᶜ => x.1)
      (fun x y hadj => (hnoE x.1 y.1 x.2 y.2 hadj).elim)
      {5, 6, 7, 8, 9, 10} (fun b hb => by
        have hbS : b ∉ S := by
          revert b hb; decide
        exact ⟨⟨b, hbS⟩, rfl⟩)
    have h6 : ({5, 6, 7, 8, 9, 10} : Finset (Fin 11)).card = 6 := by decide
    omega
  have hcut := hT S (by unfold IsSeparatingSet; omega)
  have hc_q : (6 : ℚ) ≤ (compAfterDelete herschelGraph S : ℚ) := by exact_mod_cast hcomp6
  rw [hS5] at hcut; norm_num at hcut
  by_cases ht0 : t ≤ 0
  · linarith
  · push Not at ht0
    have : t * 6 ≤ 5 := le_trans (mul_le_mul_of_nonneg_left hc_q (le_of_lt ht0)) hcut
    linarith

private def herschelReachStep (avoid : Fin 11 → Bool) (reach : Fin 11 → Bool) : Fin 11 → Bool :=
  fun y => reach y || (!avoid y &&
    (List.finRange 11).any (fun x => reach x && edgeListAdjBool herschelEdges x.val y.val))

private theorem herschelReachStep_sound {S : Finset (Fin 11)} {avoid : Fin 11 → Bool}
    (havoid : ∀ x : Fin 11, avoid x = false → x ∉ S)
    (r : ↑(S : Set (Fin 11))ᶜ) (k : ℕ) (y : Fin 11) (hyS : y ∉ S)
    (hreach : (herschelReachStep avoid)^[k] (fun z => z == r.1) y = true) :
    (herschelGraph.induce (S : Set (Fin 11))ᶜ).Reachable r ⟨y, hyS⟩ := by
  induction k generalizing y hyS with
  | zero =>
    simp only [Function.iterate_zero_apply, beq_iff_eq] at hreach
    exact (Subtype.ext hreach.symm : r = ⟨y, hyS⟩) ▸ SimpleGraph.Reachable.refl r
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hreach
    dsimp only [herschelReachStep] at hreach
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at hreach
    rcases hreach with hprev | ⟨_, ⟨x, _, hx_r, hxy⟩⟩
    · exact ih y hyS hprev
    · have hne : x ≠ y := fun h => by
        subst h
        have hno : ∀ z : Fin 11, edgeListAdjBool herschelEdges z.val z.val = false := by decide
        rw [hno x] at hxy; cases hxy
      have hxS : x ∉ S := by
        -- Prove `x` is reachable at step `k` → either `x = r.1` (∉ S) or `avoid x = false` (∉ S)!
        have hnotA : ∀ (m : ℕ) (z : Fin 11),
            (herschelReachStep avoid)^[m] (fun w => w == r.1) z = true → z ∉ S := by
          intro m
          induction m with
          | zero =>
            intro z hz; simp only [Function.iterate_zero_apply, beq_iff_eq] at hz
            rw [hz]; exact r.2
          | succ m ihm =>
            intro z hz
            rw [Function.iterate_succ_apply'] at hz
            dsimp only [herschelReachStep] at hz
            simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hz
            rcases hz with h1 | ⟨h2, _⟩
            · exact ihm z h1
            · exact havoid z h2
        exact hnotA k x hx_r
      have hadj : (herschelGraph.induce (S : Set (Fin 11))ᶜ).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hxy
      exact (ih x hxS hx_r).trans (SimpleGraph.Adj.reachable hadj)

private def herschelMinAvoid2 (a b : Fin 11) : Fin 11 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

private theorem herschel_avoid2_bfs :
    ∀ a b : Fin 11,
      let avoid := fun z : Fin 11 => (z == a) || (z == b)
      let r := herschelMinAvoid2 a b
      avoid r = false ∧
      ∀ y : Fin 11, avoid y = false →
        (herschelReachStep avoid)^[5] (fun z => z == r) y = true := by
  decide

private theorem herschel_three_connected (S : Finset (Fin 11)) (hS : S.card ≤ 2) :
    (herschelGraph.induce (S : Set (Fin 11))ᶜ).Connected := by
  have hex : ∃ a b : Fin 11, ∀ x ∈ S, x = a ∨ x = b := by
    by_cases h0 : S = ∅
    · exact ⟨0, 0, fun x hx => by rw [h0] at hx; exact (Finset.notMem_empty x hx).elim⟩
    · by_cases h1 : S.card = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        exact ⟨a, a, fun x hx => Or.inl (Finset.mem_singleton.mp hx)⟩
      · have h2 : S.card = 2 := by have := (Finset.nonempty_iff_ne_empty.mpr h0).card_pos; omega
        obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
        exact ⟨a, b, fun x hx => by simpa using hx⟩
  obtain ⟨a, b, hSab⟩ := hex
  let avoid : Fin 11 → Bool := fun z => (z == a) || (z == b)
  have havoid : ∀ x : Fin 11, avoid x = false → x ∉ S := fun x hax hxS => by
    rcases hSab x hxS with rfl | rfl <;> simp [avoid] at hax
  obtain ⟨hr_av, hbfs⟩ := herschel_avoid2_bfs a b
  let r0 : ↑(S : Set (Fin 11))ᶜ := ⟨herschelMinAvoid2 a b, havoid _ hr_av⟩
  have : Nonempty ↑(S : Set (Fin 11))ᶜ := ⟨r0⟩
  refine ⟨fun x y => ?_⟩
  have hrx : ∀ z : ↑(S : Set (Fin 11))ᶜ,
      (herschelGraph.induce (S : Set (Fin 11))ᶜ).Reachable r0 z := by
    intro z
    by_cases hz_av : avoid z.1 = false
    · exact herschelReachStep_sound havoid r0 5 z.1 z.2 (hbfs z.1 hz_av)
    · -- `z.1 = a` or `z.1 = b`, yet `z.1 ∉ S`; pick any neighbor `w` of `z.1` with `avoid w = false`!
      have hnb_av : ∀ u a' b' : Fin 11,
          ∃ w : Fin 11, ((w == a') || (w == b')) = false ∧ herschelGraph.Adj u w := by decide
      obtain ⟨w, hw_av, hadj⟩ := hnb_av z.1 a b
      have hwS : w ∉ S := havoid w hw_av
      have hrw := herschelReachStep_sound havoid r0 5 w hwS (hbfs w hw_av)
      exact hrw.trans (SimpleGraph.Adj.reachable hadj.symm)
  exact (hrx x).symm.trans (hrx y)

private def herschelMinAvoidNb (v : Fin 11) : Fin 11 :=
  match (List.finRange 11).find? (fun z => z != v && !edgeListAdjBool herschelEdges v.val z.val) with
  | some r => r
  | none => 0

private theorem herschel_deg3_compl_bfs :
    ∀ v : Fin 11, herschelGraph.degree v = 3 →
      let avoid := fun z : Fin 11 => (z == v) || edgeListAdjBool herschelEdges v.val z.val
      let r := herschelMinAvoidNb v
      avoid r = false ∧
      ∀ y : Fin 11, avoid y = false →
        (herschelReachStep avoid)^[3] (fun z => z == r) y = true := by
  decide

private theorem herschel_min_deg_ge_three : ∀ v : Fin 11, 3 ≤ herschelGraph.degree v := by
  decide

private theorem herschel_edge_ext_ge_four :
    ∀ a b : Fin 11, herschelGraph.Adj a b →
      4 ≤ ((herschelGraph.neighborFinset a ∪ herschelGraph.neighborFinset b) \ {a, b}).card := by
  decide

private theorem herschel_triple_nb_classify :
    ∀ u v w : Fin 11, u ≠ v → u ≠ w → v ≠ w →
      ¬herschelGraph.Adj u v → ¬herschelGraph.Adj u w → ¬herschelGraph.Adj v w →
      (herschelGraph.neighborFinset u ∪ herschelGraph.neighborFinset v ∪
        herschelGraph.neighborFinset w).card ≤ 4 →
      (herschelGraph.neighborFinset u ∪ herschelGraph.neighborFinset v ∪
        herschelGraph.neighborFinset w = {0, 1, 2, 4}) ∨
      (herschelGraph.neighborFinset u ∪ herschelGraph.neighborFinset v ∪
        herschelGraph.neighborFinset w = {0, 2, 3, 4}) := by
  decide

/-- **Planar Herschel Exact Toughness (`τ = 5/6`)**: Every separating cut `S` of the 11-vertex
Herschel graph satisfies `5 * compAfterDelete herschelGraph S ≤ 6 * S.card`. -/
theorem herschel_isTough_5_6 : IsTough herschelGraph (5 / 6) := by
  intro S hS
  classical
  let H := herschelGraph.induce (S : Set (Fin 11))ᶜ
  have hcomp_eq : compAfterDelete herschelGraph S = Fintype.card H.ConnectedComponent := by
    unfold compAfterDelete; exact numComponents_eq_fintype_card H
  have hS_ge3 : 3 ≤ S.card := by
    by_contra hlt3
    have h1 := numComponents_eq_one_of_connected (herschel_three_connected S (by omega))
    unfold IsSeparatingSet compAfterDelete at hS; omega
  suffices hnat : 5 * compAfterDelete herschelGraph S ≤ 6 * S.card by
    have hq : (5 : ℚ) * (compAfterDelete herschelGraph S : ℚ) ≤ 6 * (S.card : ℚ) := by
      exact_mod_cast hnat
    linarith
  by_cases hS5 : 5 ≤ S.card
  · have hle : compAfterDelete herschelGraph S ≤ 11 - S.card := by
      unfold compAfterDelete
      have hcov := numComponents_le_card_of_cover (G := H) Finset.univ
        (fun x => ⟨x, Finset.mem_univ x, SimpleGraph.Reachable.refl x⟩)
      rw [Finset.card_univ, card_compl_set_finset S, Fintype.card_fin] at hcov
      exact hcov
    omega
  -- Now `S.card = 3` or `S.card = 4`
  have hsum_comp : ∑ c : H.ConnectedComponent, Fintype.card ↥c = 11 - S.card := by
    let e : (Σ c : H.ConnectedComponent, ↥c) ≃ ↑(S : Set (Fin 11))ᶜ :=
      { toFun := fun p => p.2.1
        invFun := fun v => ⟨H.connectedComponentMk v, ⟨v, rfl⟩⟩
        left_inv := by rintro ⟨c, ⟨v, hv⟩⟩; have hc : H.connectedComponentMk v = c := hv; subst hc; rfl
        right_inv := fun _ => rfl }
    have h1 := Fintype.card_congr e
    rw [Fintype.card_sigma] at h1
    have h2 : Fintype.card ↑(S : Set (Fin 11))ᶜ = 11 - S.card := by simpa using card_compl_set_finset S
    omega
  let c1Set := Finset.univ.filter (fun c : H.ConnectedComponent => Fintype.card ↥c = 1)
  have hcomp_pos : ∀ c : H.ConnectedComponent, 1 ≤ Fintype.card ↥c := fun c => by
    obtain ⟨v, hv⟩ := c.nonempty_supp; exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
  have hsum_lb : c1Set.card + 2 * (Fintype.card H.ConnectedComponent - c1Set.card) ≤ 11 - S.card := by
    have hpart : ∀ c : H.ConnectedComponent, (if Fintype.card ↥c = 1 then 1 else 2) ≤ Fintype.card ↥c := by
      intro c; have := hcomp_pos c; split_ifs <;> omega
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset H.ConnectedComponent)) fun c _ => hpart c
    rw [hsum_comp] at hsum
    have h1 : ∀ c : H.ConnectedComponent,
        (if Fintype.card ↥c = 1 then 1 else 2) + (if Fintype.card ↥c = 1 then 1 else 0) = 2 := by
      intro c; split_ifs <;> omega
    have h2 : (∑ c : H.ConnectedComponent,
        ((if Fintype.card ↥c = 1 then 1 else 2) + (if Fintype.card ↥c = 1 then 1 else 0))) =
        ∑ _c : H.ConnectedComponent, 2 := Finset.sum_congr rfl fun c _ => h1 c
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Finset.sum_boole, Nat.cast_id] at h2
    have hle : c1Set.card ≤ Fintype.card H.ConnectedComponent := by
      simpa [c1Set] using Finset.card_filter_le (Finset.univ : Finset H.ConnectedComponent) _
    dsimp only [c1Set] at hle ⊢
    omega
  have hisol_vert : ∀ c ∈ c1Set, ∃ v : Fin 11,
      v ∉ S ∧ herschelGraph.neighborFinset v ⊆ S ∧
      ∀ x : ↑(S : Set (Fin 11))ᶜ, x ∈ c ↔ x.1 = v := by
    intro c hc
    simp only [c1Set, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp hc
    refine ⟨u.1.1, u.1.2, fun w hw => ?_, fun x => ?_⟩
    · by_contra hwS
      have hadj : herschelGraph.Adj u.1.1 w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      have hmem : (⟨w, hwS⟩ : ↑(S : Set (Fin 11))ᶜ) ∈ c := by
        change H.connectedComponentMk ⟨w, hwS⟩ = c
        exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (show H.Adj u.1 ⟨w, hwS⟩ from hadj))).symm.trans u.2
      have hwu : w = u.1.1 := congrArg Subtype.val (congrArg Subtype.val (hu ⟨⟨w, hwS⟩, hmem⟩))
      exact herschelGraph.loopless.irrefl u.1.1 (hwu ▸ hadj)
    · constructor
      · intro hx; exact congrArg Subtype.val (congrArg Subtype.val (hu ⟨x, hx⟩))
      · intro heq; have hx : x = u.1 := Subtype.ext heq; rw [hx]; exact u.2
  by_cases hS3 : S.card = 3
  · suffices hle3 : Fintype.card H.ConnectedComponent ≤ 3 by rw [hcomp_eq]; omega
    by_contra hge4
    push Not at hge4
    by_cases hc1 : 1 ≤ c1Set.card
    · -- `S = N(v)` for a degree-3 vertex `v`: `H` has only 2 components (`{v}` and the rest)!
      obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < c1Set.card)
      obtain ⟨v, hvS, hNsub, _⟩ := hisol_vert c₀ hc₀
      have hdeg3 : herschelGraph.degree v = 3 := by
        have hlo := herschel_min_deg_ge_three v
        have hhi : herschelGraph.degree v ≤ S.card := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_card hNsub
        omega
      have hSeq : S = herschelGraph.neighborFinset v := by
        refine (Finset.eq_of_subset_of_card_le hNsub ?_).symm
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg3, hS3]
      obtain ⟨hr_av, hbfs⟩ := herschel_deg3_compl_bfs v hdeg3
      let avoid : Fin 11 → Bool := fun z => (z == v) || edgeListAdjBool herschelEdges v.val z.val
      have havoid : ∀ x : Fin 11, avoid x = false → x ∉ S := fun x hax hxS => by
        rw [hSeq, SimpleGraph.mem_neighborFinset] at hxS
        have htrue : edgeListAdjBool herschelEdges v.val x.val = true := hxS
        simp [avoid, htrue] at hax
      let r0 : ↑(S : Set (Fin 11))ᶜ := ⟨herschelMinAvoidNb v, havoid _ hr_av⟩
      have hcov : ∀ x : ↑(S : Set (Fin 11))ᶜ,
          ∃ t ∈ ({⟨v, hvS⟩, r0} : Finset ↑(S : Set (Fin 11))ᶜ), H.Reachable x t := by
        intro x
        by_cases hxv : x.1 = v
        · refine ⟨⟨v, hvS⟩, by simp, ?_⟩
          rw [show x = ⟨v, hvS⟩ from Subtype.ext hxv]
        · refine ⟨r0, by simp, ?_⟩
          have hna : edgeListAdjBool herschelEdges v.val x.1.val = false := by
            cases h : edgeListAdjBool herschelEdges v.val x.1.val
            · rfl
            · exact absurd ((Finset.ext_iff.mp hSeq x.1).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)) x.2
          have havx : avoid x.1 = false := by simp [avoid, hxv, hna]
          exact (herschelReachStep_sound havoid r0 3 x.1 x.2 (hbfs x.1 havx)).symm
      have hle2 := numComponents_le_card_of_cover (G := H) {⟨v, hvS⟩, r0} hcov
      rw [numComponents_eq_fintype_card] at hle2
      have h2 := Finset.card_le_two (a := (⟨v, hvS⟩ : ↑(S : Set (Fin 11))ᶜ)) (b := r0)
      omega
    · -- `c1Set = ∅` and `|Sᶜ| = 8` with `c ≥ 4`: there is a 2-vertex component `{a, b}`!
      have hex_c2 : ∃ c : H.ConnectedComponent, Fintype.card ↥c = 2 := by
        by_contra hall; push Not at hall
        have hge3_each : ∀ c : H.ConnectedComponent, 3 ≤ Fintype.card ↥c := by
          intro c; have := hcomp_pos c; have := hall c
          have hne1 : Fintype.card ↥c ≠ 1 := fun h => by
            have : c ∈ c1Set := by simp [c1Set, h]
            have := Finset.card_pos.mpr ⟨c, this⟩; omega
          omega
        have hsum3 : 3 * Fintype.card H.ConnectedComponent ≤ ∑ c : H.ConnectedComponent, Fintype.card ↥c := by
          calc 3 * Fintype.card H.ConnectedComponent = ∑ _c : H.ConnectedComponent, 3 := by simp [mul_comm]
            _ ≤ ∑ c : H.ConnectedComponent, Fintype.card ↥c := Finset.sum_le_sum fun c _ => hge3_each c
        omega
      obtain ⟨c₂, hc₂⟩ := hex_c2
      obtain ⟨a, b, hab_ne, huniv2⟩ := Finset.card_eq_two.mp (by rw [Finset.card_univ]; exact hc₂ : (Finset.univ : Finset ↥c₂).card = 2)
      have hcelem : ∀ x : ↥c₂, x = a ∨ x = b := fun x => by
        have hx : x ∈ ({a, b} : Finset ↥c₂) := by rw [← huniv2]; exact Finset.mem_univ x
        simpa using hx
      have hab_adj : herschelGraph.Adj a.1.1 b.1.1 := by
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (a.2.trans b.2.symm)
        have hne : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne (fun h => hab_ne (Subtype.ext h))
        have hsnd : p.snd ∈ c₂ :=
          (SimpleGraph.ConnectedComponent.sound (p.adj_snd hne).reachable).symm.trans a.2
        rcases hcelem ⟨p.snd, hsnd⟩ with h1 | h2
        · have h1' : p.snd = a.1 := congrArg Subtype.val h1
          exact absurd (h1' ▸ p.adj_snd hne) (H.loopless.irrefl _)
        · have h2' : p.snd = b.1 := congrArg Subtype.val h2
          exact h2' ▸ p.adj_snd hne
      have hnb_sub : (herschelGraph.neighborFinset a.1.1 ∪ herschelGraph.neighborFinset b.1.1) \
          {a.1.1, b.1.1} ⊆ S := by
        intro w hw
        simp only [Finset.mem_sdiff, Finset.mem_union, SimpleGraph.mem_neighborFinset,
          Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        by_contra hwS
        have hw_mem : (⟨w, hwS⟩ : ↑(S : Set (Fin 11))ᶜ) ∈ c₂ := by
          rcases hw.1 with ha | hb
          · exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (show H.Adj a.1 ⟨w, hwS⟩ from ha))).symm.trans a.2
          · exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (show H.Adj b.1 ⟨w, hwS⟩ from hb))).symm.trans b.2
        rcases hcelem ⟨⟨w, hwS⟩, hw_mem⟩ with h1 | h2
        · exact hw.2.1 (congrArg Subtype.val (congrArg Subtype.val h1))
        · exact hw.2.2 (congrArg Subtype.val (congrArg Subtype.val h2))
      have h4 := herschel_edge_ext_ge_four a.1.1 b.1.1 hab_adj
      have hle := Finset.card_le_card hnb_sub
      omega
  · -- `S.card = 4`: need `c ≤ 4`
    have hS4 : S.card = 4 := by omega
    suffices hle4 : Fintype.card H.ConnectedComponent ≤ 4 by rw [hcomp_eq]; omega
    by_contra hge5
    push Not at hge5
    have hc1_ge3 : 3 ≤ c1Set.card := by omega
    obtain ⟨c₁, hc₁, c₂, hc₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < c1Set.card)
    have hrem_pos : 0 < (c1Set \ {c₁, c₂}).card := by
      have := Finset.card_sdiff_add_card_inter c1Set {c₁, c₂}
      have : (c1Set ∩ {c₁, c₂}).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
      omega
    obtain ⟨c₃, hc₃_mem⟩ := Finset.card_pos.mp hrem_pos
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc₃_mem
    rcases hc₃_mem with ⟨hc₃, h31, h32⟩
    obtain ⟨u, huS, huN, hu_iff⟩ := hisol_vert c₁ hc₁
    obtain ⟨v, hvS, hvN, hv_iff⟩ := hisol_vert c₂ hc₂
    obtain ⟨w, hwS, hwN, hw_iff⟩ := hisol_vert c₃ hc₃
    have hne_uv : u ≠ v := fun heq => h12 (((hu_iff ⟨u, huS⟩).mpr rfl).symm.trans ((hv_iff _).mpr heq))
    have hne_uw : u ≠ w := fun heq => h31 (((hw_iff ⟨u, huS⟩).mpr heq).symm.trans ((hu_iff _).mpr rfl))
    have hne_vw : v ≠ w := fun heq => h32 (((hw_iff ⟨v, hvS⟩).mpr heq).symm.trans ((hv_iff _).mpr rfl))
    have hna_uv : ¬herschelGraph.Adj u v := fun h => hvS (huN ((SimpleGraph.mem_neighborFinset _ _ _).mpr h))
    have hna_uw : ¬herschelGraph.Adj u w := fun h => hwS (huN ((SimpleGraph.mem_neighborFinset _ _ _).mpr h))
    have hna_vw : ¬herschelGraph.Adj v w := fun h => hwS (hvN ((SimpleGraph.mem_neighborFinset _ _ _).mpr h))
    have hsub : herschelGraph.neighborFinset u ∪ herschelGraph.neighborFinset v ∪
        herschelGraph.neighborFinset w ⊆ S :=
      Finset.union_subset (Finset.union_subset huN hvN) hwN
    have hle4' : (herschelGraph.neighborFinset u ∪ herschelGraph.neighborFinset v ∪
        herschelGraph.neighborFinset w).card ≤ 4 := (Finset.card_le_card hsub).trans (by omega)
    rcases herschel_triple_nb_classify u v w hne_uv hne_uw hne_vw hna_uv hna_uw hna_vw hle4' with hEq | hEq
    · have hSeq : S = {0, 1, 2, 4} := by
        rw [hEq] at hsub
        exact (Finset.eq_of_subset_of_card_le hsub (by have h4 : ({0, 1, 2, 4} : Finset (Fin 11)).card = 4 := (by decide); omega)).symm
      have hnotS : ∀ z ∈ ({3, 5, 6, 9} : Finset (Fin 11)), z ∉ S := fun z hz => by
        rw [hSeq]; revert z hz; decide
      let T : Finset ↑(S : Set (Fin 11))ᶜ :=
        {⟨3, hnotS 3 (by decide)⟩, ⟨5, hnotS 5 (by decide)⟩,
         ⟨6, hnotS 6 (by decide)⟩, ⟨9, hnotS 9 (by decide)⟩}
      have hcov : ∀ x : ↑(S : Set (Fin 11))ᶜ, ∃ t ∈ T, H.Reachable x t := by
        intro x
        have hxS : x.1 ∉ ({0, 1, 2, 4} : Finset (Fin 11)) :=
          fun hm => x.2 ((Finset.ext_iff.mp hSeq x.1).mpr hm)
        have hcases : x.1 = 3 ∨ x.1 = 5 ∨ x.1 = 6 ∨ x.1 = 7 ∨ x.1 = 8 ∨ x.1 = 9 ∨ x.1 = 10 := by
          revert hxS; generalize x.1 = z; revert z; decide
        rcases hcases with h | h | h | h | h | h | h
        · refine ⟨⟨3, hnotS 3 (by decide)⟩, by simp [T], ?_⟩
          rw [show x = ⟨3, hnotS 3 (by decide)⟩ from Subtype.ext h]
        · refine ⟨⟨5, hnotS 5 (by decide)⟩, by simp [T], ?_⟩
          rw [show x = ⟨5, hnotS 5 (by decide)⟩ from Subtype.ext h]
        · refine ⟨⟨6, hnotS 6 (by decide)⟩, by simp [T], ?_⟩
          rw [show x = ⟨6, hnotS 6 (by decide)⟩ from Subtype.ext h]
        · exact ⟨⟨3, hnotS 3 (by decide)⟩, by simp [T],
            SimpleGraph.Adj.reachable (by change herschelGraph.Adj x.1 3; rw [h]; decide)⟩
        · exact ⟨⟨3, hnotS 3 (by decide)⟩, by simp [T],
            SimpleGraph.Adj.reachable (by change herschelGraph.Adj x.1 3; rw [h]; decide)⟩
        · refine ⟨⟨9, hnotS 9 (by decide)⟩, by simp [T], ?_⟩
          rw [show x = ⟨9, hnotS 9 (by decide)⟩ from Subtype.ext h]
        · exact ⟨⟨3, hnotS 3 (by decide)⟩, by simp [T],
            SimpleGraph.Adj.reachable (by change herschelGraph.Adj x.1 3; rw [h]; decide)⟩
      have hleT := numComponents_le_card_of_cover (G := H) T hcov
      rw [numComponents_eq_fintype_card] at hleT
      have hT4 : T.card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1)
      omega
    · have hSeq : S = {0, 2, 3, 4} := by
        rw [hEq] at hsub
        exact (Finset.eq_of_subset_of_card_le hsub (by have h4 : ({0, 2, 3, 4} : Finset (Fin 11)).card = 4 := (by decide); omega)).symm
      have hnotS : ∀ z ∈ ({1, 7, 8, 10} : Finset (Fin 11)), z ∉ S := fun z hz => by
        rw [hSeq]; revert z hz; decide
      let T : Finset ↑(S : Set (Fin 11))ᶜ :=
        {⟨1, hnotS 1 (by decide)⟩, ⟨7, hnotS 7 (by decide)⟩,
         ⟨8, hnotS 8 (by decide)⟩, ⟨10, hnotS 10 (by decide)⟩}
      have hcov : ∀ x : ↑(S : Set (Fin 11))ᶜ, ∃ t ∈ T, H.Reachable x t := by
        intro x
        have hxS : x.1 ∉ ({0, 2, 3, 4} : Finset (Fin 11)) :=
          fun hm => x.2 ((Finset.ext_iff.mp hSeq x.1).mpr hm)
        have hcases : x.1 = 1 ∨ x.1 = 5 ∨ x.1 = 6 ∨ x.1 = 7 ∨ x.1 = 8 ∨ x.1 = 9 ∨ x.1 = 10 := by
          revert hxS; generalize x.1 = z; revert z; decide
        rcases hcases with h | h | h | h | h | h | h
        · refine ⟨⟨1, hnotS 1 (by decide)⟩, by simp [T], ?_⟩
          rw [show x = ⟨1, hnotS 1 (by decide)⟩ from Subtype.ext h]
        · exact ⟨⟨1, hnotS 1 (by decide)⟩, by simp [T],
            SimpleGraph.Adj.reachable (by change herschelGraph.Adj x.1 1; rw [h]; decide)⟩
        · exact ⟨⟨1, hnotS 1 (by decide)⟩, by simp [T],
            SimpleGraph.Adj.reachable (by change herschelGraph.Adj x.1 1; rw [h]; decide)⟩
        · refine ⟨⟨7, hnotS 7 (by decide)⟩, by simp [T], ?_⟩
          rw [show x = ⟨7, hnotS 7 (by decide)⟩ from Subtype.ext h]
        · refine ⟨⟨8, hnotS 8 (by decide)⟩, by simp [T], ?_⟩
          rw [show x = ⟨8, hnotS 8 (by decide)⟩ from Subtype.ext h]
        · exact ⟨⟨1, hnotS 1 (by decide)⟩, by simp [T],
            SimpleGraph.Adj.reachable (by change herschelGraph.Adj x.1 1; rw [h]; decide)⟩
        · refine ⟨⟨10, hnotS 10 (by decide)⟩, by simp [T], ?_⟩
          rw [show x = ⟨10, hnotS 10 (by decide)⟩ from Subtype.ext h]
      have hleT := numComponents_le_card_of_cover (G := H) T hcov
      rw [numComponents_eq_fintype_card] at hleT
      have hT4 : T.card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1)
      omega

end HerschelWitness

end ChvatalToughness
