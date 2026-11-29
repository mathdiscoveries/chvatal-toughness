/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import ChvatalToughness.ChordalLeafage
public import ChvatalToughness.PaperDraft1

import Mathlib.Tactic
import ChvatalToughness.ChordalTraceable

/-!
# Sharp Discharging Trees (`prop:sharp`) and Hybrid Chordal Family `H(ℓ, a, b)` (`prop:hybrid`, `H(2,4,1)`)

Formalizes:
- **Proposition `prop:sharp` (`paper_sharp_discharging`)**: For every `L ≥ 3`, an explicit
  `(4 L - 2)`-vertex caterpillar-with-leaf-necks tree `SharpTree L` having `L` leaves, `L - 2`
  branch vertices, a `ValidGrayMatching`, black cut `B` of size `2 L - 3`, `F_gray = E_gray` of
  size `L`, `r = L`, `s = L - 2`, `λ = leafIncidence = 0`, achieving exact equality
  `Q = 5 r - 6 = 4 r + s - 4 = 4 r + b - 4 = 4 r + L - 6`.
- **Proposition `prop:hybrid` (`paper_hybrid`)**: For all `ℓ ≥ 1` and `a, b ≥ 0` with
  `a + b = 2 ℓ + 1`, the hybrid graph `HybridGraph ℓ a b` (order `ℓ + 7 a + 2 b`):
  1. admits an explicit `TreeRep` with `2 a + b` leaves (hence is chordal via
     `HasPerfectEliminationOrdering`),
  2. has leafage at least `2 a + b` (every `TreeRep` of `HybridGraph ℓ a b` has `≥ 2 a + b`
     leaves), and
  3. is non-Hamiltonian (`¬(HybridGraph ℓ a b).IsHamiltonian`).
- **Exact toughness `3/2` of `H(2, 4, 1)` (`paper_hybrid_2_4_1`)**: `HybridGraph 2 4 1` is a
  32-vertex chordal non-Hamiltonian graph of exact leafage `9` and exact toughness `3 / 2`
  (answering Zhang's MathOverflow question in pure-kernel Lean 4).
-/

@[expose] public section

namespace ChvatalToughness

open Finset

/-! ## Section 1: Proposition `prop:sharp` — Equality Trees for All `L ≥ 3` -/

section SharpDischarging

theorem sharpBranchOf_lt (L : ℕ) (hL : 3 ≤ L) (k : Fin L) : min (L - 3) (k.val - 1) < L - 2 := by
  omega

/-- Attachment branch vertex in `Fin (L - 2)` for neck `k : Fin L` (`L ≥ 3`). -/
def sharpBranchOf (L : ℕ) (hL : 3 ≤ L) (k : Fin L) : Fin (L - 2) :=
  ⟨min (L - 3) (k.val - 1), sharpBranchOf_lt L hL k⟩

/-- Adjacency relation on `Fin (L - 2) ⊕ (Fin L × Fin 3)` for the `prop:sharp` equality tree. -/
def sharpTreeAdj (L : ℕ) (hL : 3 ≤ L) :
    (Fin (L - 2) ⊕ (Fin L × Fin 3)) → (Fin (L - 2) ⊕ (Fin L × Fin 3)) → Prop
  | .inl i, .inl j => (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)
  | .inl i, .inr (k, p) => p = 0 ∧ i = sharpBranchOf L hL k
  | .inr (k, p), .inl i => p = 0 ∧ i = sharpBranchOf L hL k
  | .inr (k₁, p₁), .inr (k₂, p₂) =>
      k₁ = k₂ ∧ ((p₁ = 0 ∧ p₂ = 1) ∨ (p₁ = 1 ∧ p₂ = 0) ∨ (p₁ = 1 ∧ p₂ = 2) ∨ (p₁ = 2 ∧ p₂ = 1))

theorem sharpTree_symm (L : ℕ) (hL : 3 ≤ L) : Symmetric (sharpTreeAdj L hL) := by
  rintro (i | ⟨k₁, p₁⟩) (j | ⟨k₂, p₂⟩) h
  · exact h.symm
  · exact h
  · exact h
  · rcases h with ⟨rfl, h'⟩
    refine ⟨rfl, ?_⟩
    rcases h' with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl ⟨h1.2, h1.1⟩)
    · exact Or.inl ⟨h2.2, h2.1⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h3.2, h3.1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h4.2, h4.1⟩))

theorem sharpTree_loopless (L : ℕ) (hL : 3 ≤ L) : Std.Irrefl (sharpTreeAdj L hL) :=
  ⟨by
    rintro (i | ⟨k, p⟩) h
    · rcases h with h1 | h1 <;> omega
    · rcases h with ⟨_, h'⟩
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1] at h2; cases h2)⟩

/-- The `(4 L - 2)`-vertex equality tree for Proposition `prop:sharp` (`L ≥ 3`). -/
def sharpTree (L : ℕ) (hL : 3 ≤ L) : SimpleGraph (Fin (L - 2) ⊕ (Fin L × Fin 3)) where
  Adj := sharpTreeAdj L hL
  symm := ⟨sharpTree_symm L hL⟩
  loopless := sharpTree_loopless L hL

instance instDecidableRelSharpTree (L : ℕ) (hL : 3 ≤ L) :
    DecidableRel (sharpTree L hL).Adj := fun x y =>
  Sum.casesOn x
    (fun i => Sum.casesOn y
      (fun j => inferInstanceAs (Decidable ((i.val + 1 = j.val) ∨ (j.val + 1 = i.val))))
      (fun kp => inferInstanceAs (Decidable (kp.2 = 0 ∧ i = sharpBranchOf L hL kp.1))))
    (fun kp => Sum.casesOn y
      (fun i => inferInstanceAs (Decidable (kp.2 = 0 ∧ i = sharpBranchOf L hL kp.1)))
      (fun kp2 => inferInstanceAs (Decidable (kp.1 = kp2.1 ∧
        ((kp.2 = 0 ∧ kp2.2 = 1) ∨ (kp.2 = 1 ∧ kp2.2 = 0) ∨
         (kp.2 = 1 ∧ kp2.2 = 2) ∨ (kp.2 = 2 ∧ kp2.2 = 1))))))

/-- Exact vertex degrees in `sharpTree L hL`: branch vertices have degree 3, neck nodes `(k,0), (k,1)`
have degree 2, and leaves `(k,2)` have degree 1. -/
theorem sharpTree_degrees (L : ℕ) (hL : 3 ≤ L) :
    (∀ i : Fin (L - 2), (sharpTree L hL).degree (.inl i) = 3) ∧
    (∀ k : Fin L, (sharpTree L hL).degree (.inr (k, 0)) = 2) ∧
    (∀ k : Fin L, (sharpTree L hL).degree (.inr (k, 1)) = 2) ∧
    (∀ k : Fin L, (sharpTree L hL).degree (.inr (k, 2)) = 1) := by
  let T := sharpTree L hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hL3 : L = 3
    · subst hL3
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi0
      have hnb : T.neighborFinset (.inl ⟨0, by omega⟩) =
          {.inr (⟨0, by omega⟩, 0), .inr (⟨1, by omega⟩, 0), .inr (⟨2, by omega⟩, 0)} := by
        ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases x with j | ⟨k, p⟩
        · simp [T, sharpTree, sharpTreeAdj]
        · simp only [T, sharpTree, sharpTreeAdj, sharpBranchOf, Sum.inr.injEq, Prod.mk.injEq,
            Fin.ext_iff, Nat.sub_self, Nat.zero_min, true_and, and_true]
          constructor
          · intro hp
            have hk := k.isLt
            have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
            rcases this with h | h | h
            · exact Or.inl ⟨h, hp⟩
            · exact Or.inr (Or.inl ⟨h, hp⟩)
            · exact Or.inr (Or.inr ⟨h, hp⟩)
          · rintro (⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩) <;> exact hp
      rw [hnb, Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
    · -- `L ≥ 4`: split `i = 0`, `0 < i < L - 3`, `i = L - 3`.
      have hL4 : 4 ≤ L := by omega
      by_cases hi0 : i.val = 0
      · have hnb : T.neighborFinset (.inl i) =
            {.inl ⟨1, by omega⟩, .inr (⟨0, by omega⟩, 0), .inr (⟨1, by omega⟩, 0)} := by
          ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          rcases x with j | ⟨k, p⟩
          · simp only [T, sharpTree, sharpTreeAdj, Sum.inl.injEq, Fin.ext_iff, reduceCtorEq, or_false]
            omega
          · simp only [T, sharpTree, sharpTreeAdj, sharpBranchOf, Sum.inr.injEq, Prod.mk.injEq,
              Fin.ext_iff, reduceCtorEq, false_or]
            constructor
            · rintro ⟨hp, hmin⟩
              have : k.val = 0 ∨ k.val = 1 := by omega
              rcases this with h | h
              · exact Or.inl ⟨h, hp⟩
              · exact Or.inr ⟨h, hp⟩
            · rintro (⟨hk, hp⟩ | ⟨hk, hp⟩) <;> exact ⟨hp, by omega⟩
        rw [hnb, Finset.card_insert_of_notMem (by simp),
          Finset.card_pair (by intro h; simp [Fin.ext_iff] at h)]
      · by_cases hi_last : i.val = L - 3
        · have hnb : T.neighborFinset (.inl i) =
              {.inl ⟨L - 4, by omega⟩, .inr (⟨L - 2, by omega⟩, 0), .inr (⟨L - 1, by omega⟩, 0)} := by
            ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
            rcases x with j | ⟨k, p⟩
            · simp only [T, sharpTree, sharpTreeAdj, Sum.inl.injEq, Fin.ext_iff, reduceCtorEq, or_false]
              omega
            · simp only [T, sharpTree, sharpTreeAdj, sharpBranchOf, Sum.inr.injEq, Prod.mk.injEq,
                Fin.ext_iff, reduceCtorEq, false_or]
              constructor
              · rintro ⟨hp, hmin⟩
                have hk := k.isLt
                have : k.val = L - 2 ∨ k.val = L - 1 := by omega
                rcases this with h | h
                · exact Or.inl ⟨h, hp⟩
                · exact Or.inr ⟨h, hp⟩
              · rintro (⟨hk, hp⟩ | ⟨hk, hp⟩) <;> exact ⟨hp, by omega⟩
          rw [hnb, Finset.card_insert_of_notMem (by simp),
            Finset.card_pair (by intro h; simp [Fin.ext_iff] at h; omega)]
        · have hnb : T.neighborFinset (.inl i) =
              {.inl ⟨i.val - 1, by omega⟩, .inl ⟨i.val + 1, by omega⟩, .inr (⟨i.val + 1, by omega⟩, 0)} := by
            ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
            rcases x with j | ⟨k, p⟩
            · simp only [T, sharpTree, sharpTreeAdj, Sum.inl.injEq, Fin.ext_iff, reduceCtorEq, or_false]
              omega
            · simp only [T, sharpTree, sharpTreeAdj, sharpBranchOf, Sum.inr.injEq, Prod.mk.injEq,
                Fin.ext_iff, reduceCtorEq, false_or]
              constructor
              · rintro ⟨hp, hmin⟩; exact ⟨by omega, hp⟩
              · rintro ⟨hk, hp⟩; exact ⟨hp, by omega⟩
          rw [hnb, Finset.card_insert_of_notMem (by intro h; simp [Fin.ext_iff] at h),
            Finset.card_pair (by simp)]
  · intro k
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : T.neighborFinset (.inr (k, 0)) = {.inl (sharpBranchOf L hL k), .inr (k, 1)} := by
      ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases x with j | ⟨k', p'⟩
      · simp [T, sharpTree, sharpTreeAdj, eq_comm]
      · simp only [T, sharpTree, sharpTreeAdj, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, false_or]
        constructor
        · rintro ⟨rfl, h⟩
          rcases h with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact ⟨rfl, rfl⟩
          · cases h
          · cases h
          · cases h
        · rintro ⟨rfl, rfl⟩; simp
    rw [hnb, Finset.card_pair (by simp)]
  · intro k
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : T.neighborFinset (.inr (k, 1)) = {.inr (k, 0), .inr (k, 2)} := by
      ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases x with j | ⟨k', p'⟩
      · simp [T, sharpTree, sharpTreeAdj]
      · simp only [T, sharpTree, sharpTreeAdj, Sum.inr.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, h⟩
          rcases h with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
          · cases h
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · cases h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    rw [hnb, Finset.card_pair (by simp)]
  · intro k
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : T.neighborFinset (.inr (k, 2)) = {.inr (k, 1)} := by
      ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      rcases x with j | ⟨k', p'⟩
      · simp [T, sharpTree, sharpTreeAdj]
      · simp only [T, sharpTree, sharpTreeAdj, Sum.inr.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, h⟩
          rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
          · cases h
          · cases h
          · cases h
          · exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩; simp
    rw [hnb, Finset.card_singleton]

/-- **Proposition `prop:sharp` (`paper_sharp_discharging`)**:
For every `L ≥ 3`, `sharpTree L hL` is a tree with `L` leaves and `L - 2` branch vertices,
carrying a `ValidGrayMatching` `E_gray`, a nonempty black cut `B` (`|B| = 2 L - 3`), and
`F_gray = E_gray` (`|F_gray| = L`) with `leafIncidence = 0`, `r = L`, `s = L - 2`, and exact
equality `Q = 5 r - 6 = 4 r + s - 4 = 4 r + b - 4 = 4 r + L - 6`. -/
theorem paper_sharp_discharging (L : ℕ) (hL : 3 ≤ L) :
    let T := sharpTree L hL
    ∃ (E_gray B F_gray : Finset (Sym2 (Fin (L - 2) ⊕ (Fin L × Fin 3)))),
      T.IsTree ∧
      leafCount T = L ∧
      branchCount T = L - 2 ∧
      ValidGrayMatching T E_gray ∧
      B ⊆ T.edgeFinset ∧
      Disjoint B E_gray ∧
      B.Nonempty ∧
      F_gray ⊆ E_gray ∧
      (∀ g ∈ F_gray, ∃ b ∈ B, ∃ v, v ∈ g ∧ v ∈ b) ∧
      activeCompCount T B = L ∧
      inactiveCompCount T B = L - 2 ∧
      leafIncidence T B = 0 ∧
      let r := activeCompCount T B
      let s := inactiveCompCount T B
      let b := branchCount T
      let Q := 2 * B.card + F_gray.card
      Q = 5 * r - 6 ∧ Q = 4 * r + s - 4 ∧ Q = 4 * r + b - 4 ∧ Q = 4 * r + L - 6 := by
  classical
  let T := sharpTree L hL
  obtain ⟨hd_br, hd_0, hd_1, hd_2⟩ := sharpTree_degrees L hL
  -- Connectedness of `T`: every vertex reaches `.inl ⟨0, _⟩`.
  have hT_conn : T.Connected := by
    have : Nonempty (Fin (L - 2) ⊕ (Fin L × Fin 3)) := ⟨.inl ⟨0, by omega⟩⟩
    have hreach_inl : ∀ m : ℕ, (hm : m < L - 2) → T.Reachable (.inl ⟨m, hm⟩) (.inl ⟨0, by omega⟩) := by
      intro m
      induction m with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro hk
        have hadj : T.Adj (.inl ⟨k + 1, hk⟩) (.inl ⟨k, by omega⟩) := Or.inr rfl
        exact hadj.reachable.trans (ih (by omega))
    have hreach_all : ∀ x, T.Reachable x (.inl ⟨0, by omega⟩) := by
      rintro (i | ⟨k, p⟩)
      · exact hreach_inl i.val i.isLt
      · have h0 : T.Reachable (.inr (k, 0)) (.inl ⟨0, by omega⟩) :=
          (show T.Adj (.inr (k, 0)) (.inl (sharpBranchOf L hL k)) from ⟨rfl, rfl⟩).reachable.trans
            (hreach_inl (sharpBranchOf L hL k).val (sharpBranchOf L hL k).isLt)
        fin_cases p
        · exact h0
        · exact (show T.Adj (.inr (k, 1)) (.inr (k, 0)) from ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩).reachable.trans h0
        · exact (show T.Adj (.inr (k, 2)) (.inr (k, 1)) from ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩).reachable.trans
            ((show T.Adj (.inr (k, 1)) (.inr (k, 0)) from ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩).reachable.trans h0)
    exact ⟨fun x y => (hreach_all x).trans (hreach_all y).symm⟩
  -- Edge count via degree sum: `2 |E(T)| = 3(L-2) + 5 L = 8 L - 6`, `|V(T)| = 4 L - 2`.
  have hV_card : Fintype.card (Fin (L - 2) ⊕ (Fin L × Fin 3)) = 4 * L - 2 := by
    simp [Fintype.card_sum, Fintype.card_prod]; omega
  have hT_edges : T.edgeFinset.card + 1 = Fintype.card (Fin (L - 2) ⊕ (Fin L × Fin 3)) := by
    have hhs := T.sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hhs
    have h1 : ∑ i : Fin (L - 2), T.degree (.inl i) = 3 * (L - 2) := by
      simp [T, hd_br, mul_comm]
    have h2 : ∑ k : Fin L, ∑ p : Fin 3, T.degree (.inr (k, p)) = 5 * L := by
      have : ∀ k : Fin L, ∑ p : Fin 3, T.degree (.inr (k, p)) = 5 := fun k => by
        rw [Fin.sum_univ_three]; dsimp only [T]; rw [hd_0 k, hd_1 k, hd_2 k]
      simp [this, mul_comm]
    rw [h1, h2] at hhs
    omega
  have hT_tree : T.IsTree := isTree_of_connected_and_card_edgeFinset hT_conn hT_edges
  have hleaf : leafCount T = L := by
    unfold leafCount
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin L)))
      (fun (x : Fin (L - 2) ⊕ (Fin L × Fin 3)) _ =>
        match x with | Sum.inr (k, _) => k | Sum.inl _ => ⟨0, by omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (by simp)
    · rintro (i | ⟨k₁, p₁⟩) h1 (j | ⟨k₂, p₂⟩) h2 heq
      · have := (Finset.mem_filter.mp h1).2; dsimp only [T] at this; rw [hd_br] at this; omega
      · have := (Finset.mem_filter.mp h1).2; dsimp only [T] at this; rw [hd_br] at this; omega
      · have := (Finset.mem_filter.mp h2).2; dsimp only [T] at this; rw [hd_br] at this; omega
      · have d1 := (Finset.mem_filter.mp h1).2
        have d2 := (Finset.mem_filter.mp h2).2
        have hp1 : p₁ = 2 := by
          fin_cases p₁
          · change (sharpTree L hL).degree (.inr (k₁, 0)) = 1 at d1; rw [hd_0] at d1; omega
          · change (sharpTree L hL).degree (.inr (k₁, 1)) = 1 at d1; rw [hd_1] at d1; omega
          · rfl
        have hp2 : p₂ = 2 := by
          fin_cases p₂
          · change (sharpTree L hL).degree (.inr (k₂, 0)) = 1 at d2; rw [hd_0] at d2; omega
          · change (sharpTree L hL).degree (.inr (k₂, 1)) = 1 at d2; rw [hd_1] at d2; omega
          · rfl
        subst hp1 hp2; exact congrArg (fun k => Sum.inr (k, 2)) heq
    · intro k _
      exact ⟨.inr (k, 2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_2 k⟩, rfl⟩
  have hbranch : branchCount T = L - 2 := by
    unfold branchCount
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (L - 2))))
      (fun (x : Fin (L - 2) ⊕ (Fin L × Fin 3)) _ =>
        match x with | Sum.inl i => i | Sum.inr _ => ⟨0, by omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (by simp)
    · rintro (i₁ | ⟨k₁, p₁⟩) h1 (i₂ | ⟨k₂, p₂⟩) h2 heq
      · exact congrArg Sum.inl heq
      · have d2 := (Finset.mem_filter.mp h2).2
        fin_cases p₂
        · change 3 ≤ (sharpTree L hL).degree (.inr (k₂, 0)) at d2; rw [hd_0] at d2; omega
        · change 3 ≤ (sharpTree L hL).degree (.inr (k₂, 1)) at d2; rw [hd_1] at d2; omega
        · change 3 ≤ (sharpTree L hL).degree (.inr (k₂, 2)) at d2; rw [hd_2] at d2; omega
      · have d1 := (Finset.mem_filter.mp h1).2
        fin_cases p₁
        · change 3 ≤ (sharpTree L hL).degree (.inr (k₁, 0)) at d1; rw [hd_0] at d1; omega
        · change 3 ≤ (sharpTree L hL).degree (.inr (k₁, 1)) at d1; rw [hd_1] at d1; omega
        · change 3 ≤ (sharpTree L hL).degree (.inr (k₁, 2)) at d1; rw [hd_2] at d1; omega
      · have d1 := (Finset.mem_filter.mp h1).2
        fin_cases p₁
        · change 3 ≤ (sharpTree L hL).degree (.inr (k₁, 0)) at d1; rw [hd_0] at d1; omega
        · change 3 ≤ (sharpTree L hL).degree (.inr (k₁, 1)) at d1; rw [hd_1] at d1; omega
        · change 3 ≤ (sharpTree L hL).degree (.inr (k₁, 2)) at d1; rw [hd_2] at d1; omega
    · intro i _
      exact ⟨.inl i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [T]; rw [hd_br]⟩, rfl⟩
  -- Define `E_gray`, `B`, `F_gray = E_gray`.
  let E_gray : Finset (Sym2 (Fin (L - 2) ⊕ (Fin L × Fin 3))) :=
    Finset.univ.image (fun k : Fin L => s(Sum.inr (k, 0), Sum.inr (k, 1)))
  let B_spine : Finset (Sym2 (Fin (L - 2) ⊕ (Fin L × Fin 3))) :=
    Finset.univ.image (fun i : Fin (L - 3) => s(Sum.inl ⟨i.val, by omega⟩, Sum.inl ⟨i.val + 1, by omega⟩))
  let B_neck : Finset (Sym2 (Fin (L - 2) ⊕ (Fin L × Fin 3))) :=
    Finset.univ.image (fun k : Fin L => s(Sum.inl (sharpBranchOf L hL k), Sum.inr (k, 0)))
  let B := B_spine ∪ B_neck
  have hE_gray_card : E_gray.card = L := by
    rw [Finset.card_image_of_injective _ (fun k₁ k₂ h => by
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1; exact h1),
      Finset.card_univ, Fintype.card_fin]
  have hB_spine_card : B_spine.card = L - 3 := by
    rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => by
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · simp [Fin.ext_iff] at h1 ⊢; omega
      · simp [Fin.ext_iff] at h1 h2; omega),
      Finset.card_univ, Fintype.card_fin]
  have hB_neck_card : B_neck.card = L := by
    rw [Finset.card_image_of_injective _ (fun k₁ k₂ h => by
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · simp at h2; exact h2
      · cases h1),
      Finset.card_univ, Fintype.card_fin]
  have hB_disj_sn : Disjoint B_spine B_neck := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨k, _, heq⟩
    rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  have hB_card : B.card = 2 * L - 3 := by
    rw [Finset.card_union_of_disjoint hB_disj_sn, hB_spine_card, hB_neck_card]; omega
  have hgray : ValidGrayMatching T E_gray := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he; rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
      exact SimpleGraph.mem_edgeFinset.mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · intro e₁ h1 e₂ h2 v hv1 hv2
      rcases Finset.mem_image.mp h1 with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨k₂, _, rfl⟩
      simp only [Sym2.mem_iff] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> simp at h
      · rw [h]
      · rw [h]
    · intro e he v hv
      rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
      simp only [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact hd_0 k
      · exact hd_1 k
  have hB_sub : B ⊆ T.edgeFinset := by
    intro e he; rcases Finset.mem_union.mp he with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      exact SimpleGraph.mem_edgeFinset.mpr (Or.inl rfl)
    · rcases Finset.mem_image.mp h2 with ⟨k, _, rfl⟩
      exact SimpleGraph.mem_edgeFinset.mpr ⟨rfl, rfl⟩
  have hB_disj_gray : Disjoint B E_gray := by
    rw [Finset.disjoint_left]; intro e hB hG
    rcases Finset.mem_image.mp hG with ⟨k', _, rfl⟩
    rcases Finset.mem_union.mp hB with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨i, _, heq⟩
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases Finset.mem_image.mp h2 with ⟨k, _, heq⟩
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  have hF_touch : ∀ g ∈ E_gray, ∃ b ∈ B, ∃ v, v ∈ g ∧ v ∈ b := by
    intro g hg; rcases Finset.mem_image.mp hg with ⟨k, _, rfl⟩
    exact ⟨s(Sum.inl (sharpBranchOf L hL k), Sum.inr (k, 0)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
      .inr (k, 0), Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
  -- Leaf incidence is 0: no edge of `B` contains any `(k, 2)`.
  have hleaf_inc : leafIncidence T B = 0 := by
    unfold leafIncidence
    refine Finset.sum_eq_zero fun v hv => ?_
    have hv1 := (Finset.mem_filter.mp hv).2
    have hnot : ∀ e ∈ B, v ∉ e := by
      intro e he hve
      rcases v with i | ⟨k, p⟩
      · dsimp only [T] at hv1; rw [hd_br] at hv1; omega
      · have hp2 : p = 2 := by
          fin_cases p
          · change (sharpTree L hL).degree (.inr (k, 0)) = 1 at hv1; rw [hd_0] at hv1; omega
          · change (sharpTree L hL).degree (.inr (k, 1)) = 1 at hv1; rw [hd_1] at hv1; omega
          · rfl
        subst hp2
        rcases Finset.mem_union.mp he with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
          simp only [Sym2.mem_iff] at hve; rcases hve with h | h <;> cases h
        · rcases Finset.mem_image.mp h2 with ⟨k', _, rfl⟩
          simp only [Sym2.mem_iff] at hve; rcases hve with h | h <;> simp at h
    unfold edgeSubsetDeg
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact hnot
  -- Exact component counts `r = L` and `s = L - 2`!
  -- Every `.inl i` is isolated in `T - B` (`s ≥ L - 2`), and `r + s = |B| + 1 = 2L - 2`, while `s ≤ branchCount T = L - 2` and `r ≤ ...` wait:
  -- Check! In `T - B`, EVERY edge touching `.inl i` is in `B`!
  -- So each `.inl i` forms a singleton inactive component → `s ≥ L - 2`!
  -- And by `paper_discharge`, `s ≤ branchCount T = L - 2` AND `r + s = B.card + 1 = 2 * L - 2`!
  -- THEREFORE `s = L - 2` AND `r = L` IMMEDIATELY!!
  have hdisch := paper_discharge hT_tree (by omega) hgray hB_sub (Finset.card_pos.mp (by omega))
    (Finset.Subset.refl E_gray) hF_touch
  dsimp only at hdisch
  have hs_ge : L - 2 ≤ inactiveCompCount T B := by
    let F := T.deleteEdges (B : Set (Sym2 (Fin (L - 2) ⊕ (Fin L × Fin 3))))
    let inactSet := Finset.univ.filter (fun c : F.ConnectedComponent => ∀ v, v ∈ c → 3 ≤ T.degree v)
    have hs_eq : inactiveCompCount T B = inactSet.card := by
      unfold inactiveCompCount; rw [Nat.card_eq_fintype_card]
      convert Fintype.card_ofFinset (p := {c : F.ConnectedComponent | ∀ v, v ∈ c → 3 ≤ T.degree v})
        inactSet (by intro c; simp [inactSet])
    rw [hs_eq]
    -- Every `.inl i` has NO neighbors in `F`!
    have hisol : ∀ i : Fin (L - 2), ∀ w, ¬F.Adj (.inl i) w := by
      intro i w hFadj
      rcases (SimpleGraph.deleteEdges_adj ..).mp hFadj with ⟨hTadj, hnotB⟩
      apply hnotB
      rcases w with j | ⟨k, p⟩
      · rcases hTadj with h1 | h2
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, ?_⟩)
          have h1' : (⟨i.val + 1, by omega⟩ : Fin (L - 2)) = j := Fin.ext h1
          rw [h1']
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, ?_⟩)
          have h2' : (⟨j.val + 1, by omega⟩ : Fin (L - 2)) = i := Fin.ext h2
          rw [h2', Sym2.eq_swap]
      · rcases hTadj with ⟨rfl, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have hcomp_eq : ∀ i : Fin (L - 2), ∀ w, w ∈ F.connectedComponentMk (.inl i) → w = .inl i := by
      intro i w hw
      obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact hw
      cases q.reverse with
      | nil => rfl
      | cons hadj _ => exact (hisol i _ hadj).elim
    let f : Fin (L - 2) → F.ConnectedComponent := fun i => F.connectedComponentMk (.inl i)
    have hf_inj : Function.Injective f := fun i₁ i₂ heq => by
      have : (Sum.inl i₁ : Fin (L - 2) ⊕ (Fin L × Fin 3)) ∈ F.connectedComponentMk (.inl i₂) := heq
      exact Sum.inl.inj (hcomp_eq i₂ (.inl i₁) this)
    have hf_sub : Finset.univ.image f ⊆ inactSet := by
      intro c hc; rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
      rw [hcomp_eq i v hv, hd_br]
    have hle := Finset.card_le_card hf_sub
    rwa [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hle
  have hs_eq : inactiveCompCount T B = L - 2 := by omega
  have hr_eq : activeCompCount T B = L := by omega
  refine ⟨E_gray, B, E_gray, hT_tree, hleaf, hbranch, hgray, hB_sub, hB_disj_gray,
    Finset.card_pos.mp (by omega), Finset.Subset.refl _, hF_touch, hr_eq, hs_eq, hleaf_inc, ?_⟩
  dsimp only
  rw [hr_eq, hs_eq, hbranch, hB_card, hE_gray_card]
  omega

end SharpDischarging

/-! ## Section 2: Hybrid Chordal Family `H(ℓ, a, b)` (`prop:hybrid`) & `H(2, 4, 1)` Toughness `3/2` -/

section HybridFamily

/-- Vertex type of `H(ℓ, a, b)`: apex clique `K` (`Fin ℓ`), `a` copies of `bbvGadgetM` (`Fin a × Fin 7`),
and `b` copies of the port-leaf edge `{p, i}` (`Fin b × Fin 2`, where `0 = port p`, `1 = leaf i`). -/
abbrev HybridVert (ℓ a b : ℕ) := Fin ℓ ⊕ (Fin a × Fin 7) ⊕ (Fin b × Fin 2)

/-- Whether a vertex of `HybridVert ℓ a b` is a port (`0, 1` in any `M`-copy, or `0` in any edge-copy). -/
def isHybridPort {ℓ a b : ℕ} : HybridVert ℓ a b → Bool
  | .inl _ => false
  | .inr (.inl (_, v)) => v == 0 || v == 1
  | .inr (.inr (_, p)) => p == 0

/-- Adjacency predicate of `HybridGraph ℓ a b`:
- `K` is a clique joined to all other vertices;
- all ports across all copies are pairwise adjacent;
- each `M`-copy carries `bbvGadgetM`, each edge-copy carries the edge `(0, 1)`. -/
theorem neZero7 : NeZero 7 := ⟨Nat.succ_ne_zero 6⟩
theorem neZero2 : NeZero 2 := ⟨Nat.succ_ne_zero 1⟩

@[simp] private theorem fin7_zero_eq : @OfNat.ofNat (Fin 7) 0 (@Fin.instOfNat 7 neZero7 0) = 0 := rfl
@[simp] private theorem fin7_one_eq : @OfNat.ofNat (Fin 7) 1 (@Fin.instOfNat 7 neZero7 1) = 1 := rfl
@[simp] private theorem fin2_zero_eq : @OfNat.ofNat (Fin 2) 0 (@Fin.instOfNat 2 neZero2 0) = 0 := rfl

def hybridAdj {ℓ a b : ℕ} (x y : HybridVert ℓ a b) : Prop :=
  Sum.casesOn x
    (fun k₁ => Sum.casesOn y (fun k₂ => k₁ ≠ k₂) (fun _ => True))
    (fun r₁ => Sum.casesOn r₁
      (fun iu₁ => Sum.casesOn y (fun _ => True)
        (fun r₂ => Sum.casesOn r₂
          (fun iu₂ => if iu₁.1 = iu₂.1 then bbvGadgetM.Adj iu₁.2 iu₂.2 else (iu₁.2 = @OfNat.ofNat (Fin 7) 0 (@Fin.instOfNat 7 neZero7 0) ∨ iu₁.2 = @OfNat.ofNat (Fin 7) 1 (@Fin.instOfNat 7 neZero7 1)) ∧ (iu₂.2 = @OfNat.ofNat (Fin 7) 0 (@Fin.instOfNat 7 neZero7 0) ∨ iu₂.2 = @OfNat.ofNat (Fin 7) 1 (@Fin.instOfNat 7 neZero7 1)))
          (fun ip₂ => (iu₁.2 = @OfNat.ofNat (Fin 7) 0 (@Fin.instOfNat 7 neZero7 0) ∨ iu₁.2 = @OfNat.ofNat (Fin 7) 1 (@Fin.instOfNat 7 neZero7 1)) ∧ ip₂.2 = @OfNat.ofNat (Fin 2) 0 (@Fin.instOfNat 2 neZero2 0))))
      (fun ip₁ => Sum.casesOn y (fun _ => True)
        (fun r₂ => Sum.casesOn r₂
          (fun iu₂ => ip₁.2 = @OfNat.ofNat (Fin 2) 0 (@Fin.instOfNat 2 neZero2 0) ∧ (iu₂.2 = @OfNat.ofNat (Fin 7) 0 (@Fin.instOfNat 7 neZero7 0) ∨ iu₂.2 = @OfNat.ofNat (Fin 7) 1 (@Fin.instOfNat 7 neZero7 1)))
          (fun ip₂ => if ip₁.1 = ip₂.1 then ip₁.2 ≠ ip₂.2 else ip₁.2 = @OfNat.ofNat (Fin 2) 0 (@Fin.instOfNat 2 neZero2 0) ∧ ip₂.2 = @OfNat.ofNat (Fin 2) 0 (@Fin.instOfNat 2 neZero2 0)))))

theorem HybridGraph_symm (ℓ a b : ℕ) : Symmetric (@hybridAdj ℓ a b) := by
  rintro (k₁ | ⟨i₁, u₁⟩ | ⟨i₁, p₁⟩) (k₂ | ⟨i₂, u₂⟩ | ⟨i₂, p₂⟩) h
  · exact Ne.symm h
  · trivial
  · trivial
  · trivial
  · dsimp only [hybridAdj] at h ⊢
    by_cases h1 : i₁ = i₂
    · subst h1; simp only [↓reduceIte] at h ⊢; exact h.symm
    · have h2 : i₂ ≠ i₁ := Ne.symm h1
      simp only [h1, h2, ↓reduceIte] at h ⊢; exact ⟨h.2, h.1⟩
  · exact ⟨h.2, h.1⟩
  · trivial
  · exact ⟨h.2, h.1⟩
  · dsimp only [hybridAdj] at h ⊢
    by_cases h1 : i₁ = i₂
    · subst h1; simp only [↓reduceIte] at h ⊢; exact Ne.symm h
    · have h2 : i₂ ≠ i₁ := Ne.symm h1
      simp only [h1, h2, ↓reduceIte] at h ⊢; exact ⟨h.2, h.1⟩

theorem HybridGraph_loopless (ℓ a b : ℕ) : Std.Irrefl (@hybridAdj ℓ a b) :=
  ⟨by
    rintro (k | ⟨i, u⟩ | ⟨i, p⟩) h
    · exact h rfl
    · simp only [hybridAdj, ↓reduceIte] at h; exact bbvGadgetM.loopless.irrefl u h
    · simp only [hybridAdj, ↓reduceIte] at h; exact h rfl⟩

/-- The hybrid chordal graph `H(ℓ, a, b)` of Draft 1 §3.4 (order `ℓ + 7 a + 2 b`). -/
def HybridGraph (ℓ a b : ℕ) : SimpleGraph (HybridVert ℓ a b) where
  Adj := hybridAdj
  symm := ⟨HybridGraph_symm ℓ a b⟩
  loopless := HybridGraph_loopless ℓ a b

instance instDecidableRelHybridGraph (ℓ a b : ℕ) : DecidableRel (HybridGraph ℓ a b).Adj := fun x y =>
  Sum.casesOn x
    (fun k₁ => Sum.casesOn y (fun k₂ => inferInstanceAs (Decidable (k₁ ≠ k₂))) (fun _ => isTrue trivial))
    (fun r₁ => Sum.casesOn r₁
      (fun iu₁ => Sum.casesOn y (fun _ => isTrue trivial)
        (fun r₂ => Sum.casesOn r₂
          (fun iu₂ => inferInstanceAs (Decidable (if iu₁.1 = iu₂.1 then bbvGadgetM.Adj iu₁.2 iu₂.2 else (iu₁.2 = @OfNat.ofNat (Fin 7) 0 (@Fin.instOfNat 7 neZero7 0) ∨ iu₁.2 = @OfNat.ofNat (Fin 7) 1 (@Fin.instOfNat 7 neZero7 1)) ∧ (iu₂.2 = @OfNat.ofNat (Fin 7) 0 (@Fin.instOfNat 7 neZero7 0) ∨ iu₂.2 = @OfNat.ofNat (Fin 7) 1 (@Fin.instOfNat 7 neZero7 1)))))
          (fun ip₂ => inferInstanceAs (Decidable ((iu₁.2 = @OfNat.ofNat (Fin 7) 0 (@Fin.instOfNat 7 neZero7 0) ∨ iu₁.2 = @OfNat.ofNat (Fin 7) 1 (@Fin.instOfNat 7 neZero7 1)) ∧ ip₂.2 = @OfNat.ofNat (Fin 2) 0 (@Fin.instOfNat 2 neZero2 0))))))
      (fun ip₁ => Sum.casesOn y (fun _ => isTrue trivial)
        (fun r₂ => Sum.casesOn r₂
          (fun iu₂ => inferInstanceAs (Decidable (ip₁.2 = @OfNat.ofNat (Fin 2) 0 (@Fin.instOfNat 2 neZero2 0) ∧ (iu₂.2 = @OfNat.ofNat (Fin 7) 0 (@Fin.instOfNat 7 neZero7 0) ∨ iu₂.2 = @OfNat.ofNat (Fin 7) 1 (@Fin.instOfNat 7 neZero7 1)))))
          (fun ip₂ => inferInstanceAs (Decidable (if ip₁.1 = ip₂.1 then ip₁.2 ≠ ip₂.2 else ip₁.2 = @OfNat.ofNat (Fin 2) 0 (@Fin.instOfNat 2 neZero2 0) ∧ ip₂.2 = @OfNat.ofNat (Fin 2) 0 (@Fin.instOfNat 2 neZero2 0)))))))

theorem card_hybridVert (ℓ a b : ℕ) :
    Fintype.card (HybridVert ℓ a b) = ℓ + 7 * a + 2 * b := by
  simp [HybridVert, Fintype.card_sum, Fintype.card_prod]; ring

/-- Host tree vertex type for the `(2a + b)`-leaf tree representation of `H(ℓ, a, b)`:
- `inl ()`: center bag `K ∪ all ports`
- `inr (inl (i, 0))`: `K ∪ {0, 1, 2, 4}` (attached to center)
- `inr (inl (i, 1))`: `K ∪ {1, 2, 5}` (leaf, attached to `(i, 0)`)
- `inr (inl (i, 2))`: `K ∪ {1, 4, 6}` (attached to `(i, 0)`)
- `inr (inl (i, 3))`: `K ∪ {3, 4, 6}` (leaf, attached to `(i, 2)`)
- `inr (inr j)`: `K ∪ {p_j, i_j}` (leaf, attached to center). -/
abbrev HybridTreeVert (a b : ℕ) := Unit ⊕ (Fin a × Fin 4) ⊕ Fin b

def hybridTreeAdj {a b : ℕ} (x y : HybridTreeVert a b) : Prop :=
  Sum.casesOn x
    (fun _ => Sum.casesOn y (fun _ => False)
      (fun r₂ => Sum.casesOn r₂ (fun it₂ => it₂.2 = 0) (fun _ => True)))
    (fun r₁ => Sum.casesOn r₁
      (fun it₁ => Sum.casesOn y (fun _ => it₁.2 = 0)
        (fun r₂ => Sum.casesOn r₂
          (fun it₂ => it₁.1 = it₂.1 ∧
            ((it₁.2 = 0 ∧ it₂.2 = 1) ∨ (it₁.2 = 1 ∧ it₂.2 = 0) ∨
             (it₁.2 = 0 ∧ it₂.2 = 2) ∨ (it₁.2 = 2 ∧ it₂.2 = 0) ∨
             (it₁.2 = 2 ∧ it₂.2 = 3) ∨ (it₁.2 = 3 ∧ it₂.2 = 2)))
          (fun _ => False)))
      (fun _ => Sum.casesOn y (fun _ => True) (fun _ => False)))

theorem HybridHostTree_symm (a b : ℕ) : Symmetric (@hybridTreeAdj a b) := by
  rintro (_ | ⟨i₁, t₁⟩ | j₁) (_ | ⟨i₂, t₂⟩ | j₂) h
  · exact h
  · exact h
  · exact h
  · exact h
  · rcases h with ⟨rfl, h'⟩; refine ⟨rfl, ?_⟩; tauto
  · exact h
  · exact h
  · exact h
  · exact h

theorem HybridHostTree_loopless (a b : ℕ) : Std.Irrefl (@hybridTreeAdj a b) :=
  ⟨by
    rintro (_ | ⟨i, t⟩ | j) h
    · exact h
    · rcases h with ⟨_, h'⟩
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (rw [h1] at h2; cases h2)
    · exact h⟩

def HybridHostTree (a b : ℕ) : SimpleGraph (HybridTreeVert a b) where
  Adj := hybridTreeAdj
  symm := ⟨HybridHostTree_symm a b⟩
  loopless := HybridHostTree_loopless a b

instance instDecidableRelHybridHostTree (a b : ℕ) : DecidableRel (HybridHostTree a b).Adj := fun x y =>
  Sum.casesOn x
    (fun _ => Sum.casesOn y (fun _ => isFalse id)
      (fun r₂ => Sum.casesOn r₂ (fun it₂ => inferInstanceAs (Decidable (it₂.2 = 0))) (fun _ => isTrue trivial)))
    (fun r₁ => Sum.casesOn r₁
      (fun it₁ => Sum.casesOn y (fun _ => inferInstanceAs (Decidable (it₁.2 = 0)))
        (fun r₂ => Sum.casesOn r₂
          (fun it₂ => inferInstanceAs (Decidable (it₁.1 = it₂.1 ∧
            ((it₁.2 = 0 ∧ it₂.2 = 1) ∨ (it₁.2 = 1 ∧ it₂.2 = 0) ∨
             (it₁.2 = 0 ∧ it₂.2 = 2) ∨ (it₁.2 = 2 ∧ it₂.2 = 0) ∨
             (it₁.2 = 2 ∧ it₂.2 = 3) ∨ (it₁.2 = 3 ∧ it₂.2 = 2)))))
          (fun _ => isFalse id)))
      (fun _ => Sum.casesOn y (fun _ => isTrue trivial) (fun _ => isFalse id)))

/-- Subtree assignment for `HybridGraph ℓ a b` on `HybridHostTree a b`. -/
def hybridSub {ℓ a b : ℕ} : HybridVert ℓ a b → Finset (HybridTreeVert a b)
  | .inl _ => Finset.univ
  | .inr (.inl (i, v)) =>
      if v = 0 then {.inl (), .inr (.inl (i, 0))}
      else if v = 1 then {.inl (), .inr (.inl (i, 0)), .inr (.inl (i, 1)), .inr (.inl (i, 2))}
      else if v = 2 then {.inr (.inl (i, 0)), .inr (.inl (i, 1))}
      else if v = 3 then {.inr (.inl (i, 3))}
      else if v = 4 then {.inr (.inl (i, 0)), .inr (.inl (i, 2)), .inr (.inl (i, 3))}
      else if v = 5 then {.inr (.inl (i, 1))}
      else {.inr (.inl (i, 2)), .inr (.inl (i, 3))}
  | .inr (.inr (j, p)) =>
      if p = 0 then {.inl (), .inr (.inr j)} else {.inr (.inr j)}

/-- Concrete 5-vertex subtree projection of `bbvGadgetM` inside a single `M`-copy of `HybridHostTree`. -/
private def gadgetMSub5 : Fin 7 → Finset (Fin 5)
  | 0 => {0, 1}
  | 1 => {0, 1, 2, 3}
  | 2 => {1, 2}
  | 3 => {4}
  | 4 => {1, 3, 4}
  | 5 => {2}
  | 6 => {3, 4}

private theorem bbvGadgetM_adj_iff_sub5 : ∀ u₁ u₂ : Fin 7, u₁ ≠ u₂ →
    (bbvGadgetM.Adj u₁ u₂ ↔ ∃ t : Fin 5, t ∈ gadgetMSub5 u₁ ∧ t ∈ gadgetMSub5 u₂) := by
  decide

/-- Explicit `(2 a + b)`-leaf tree representation of `H(ℓ, a, b)` when `a + b ≥ 2`. -/
theorem hybrid_treeRep {ℓ a b : ℕ} (hab : 2 ≤ a + b) :
    ∃ rep : TreeRep (HybridGraph ℓ a b) (HybridHostTree a b),
      leafCount (HybridHostTree a b) = 2 * a + b := by
  let T := HybridHostTree a b
  -- Step 1: `T` is a tree (`|V| = 1 + 4 a + b`, `|E| = 4 a + b`, connected).
  have hT_conn : T.Connected := by
    have : Nonempty (HybridTreeVert a b) := ⟨.inl ()⟩
    have hreach : ∀ x : HybridTreeVert a b, T.Reachable x (.inl ()) := by
      rintro (_ | ⟨i, t⟩ | j)
      · exact SimpleGraph.Reachable.refl _
      · have h0 : T.Reachable (.inr (.inl (i, 0))) (.inl ()) :=
          (show T.Adj (.inr (.inl (i, 0))) (.inl ()) from rfl).reachable
        fin_cases t
        · exact h0
        · exact (show T.Adj (.inr (.inl (i, 1))) (.inr (.inl (i, 0))) from ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩).reachable.trans h0
        · exact (show T.Adj (.inr (.inl (i, 2))) (.inr (.inl (i, 0))) from ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩).reachable.trans h0
        · exact (show T.Adj (.inr (.inl (i, 3))) (.inr (.inl (i, 2))) from ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩).reachable.trans
            ((show T.Adj (.inr (.inl (i, 2))) (.inr (.inl (i, 0))) from ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩).reachable.trans h0)
      · exact (show T.Adj (.inr (.inr j)) (.inl ()) from trivial).reachable
    exact ⟨fun x y => (hreach x).trans (hreach y).symm⟩
  -- Degrees in `T`:
  have hdeg_center : T.degree (.inl ()) = a + b := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : T.neighborFinset (.inl ()) =
        (Finset.univ.image (fun i : Fin a => (Sum.inr (.inl (i, 0)) : HybridTreeVert a b))) ∪
        (Finset.univ.image (fun j : Fin b => (Sum.inr (.inr j) : HybridTreeVert a b))) := by
      ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rcases x with _ | ⟨i, t⟩ | j
      · simp [T, HybridHostTree, hybridTreeAdj]
      · simp [T, HybridHostTree, hybridTreeAdj, eq_comm]
      · simp [T, HybridHostTree, hybridTreeAdj]
    rw [hnb, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
      Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    rw [Finset.disjoint_left]; intro z h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  have hdeg_i0 : ∀ i : Fin a, T.degree (.inr (.inl (i, 0))) = 3 := fun i => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : T.neighborFinset (.inr (.inl (i, 0))) =
        {.inl (), .inr (.inl (i, 1)), .inr (.inl (i, 2))} := by
      ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases x with _ | ⟨i', t'⟩ | j
      · simp [T, HybridHostTree, hybridTreeAdj]
      · simp only [T, HybridHostTree, hybridTreeAdj, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq,
          reduceCtorEq, false_or]
        constructor
        · rintro ⟨rfl, h⟩; fin_cases t' <;> simp_all
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      · simp [T, HybridHostTree, hybridTreeAdj]
    rw [hnb, Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
  have hdeg_i1 : ∀ i : Fin a, T.degree (.inr (.inl (i, 1))) = 1 := fun i => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : T.neighborFinset (.inr (.inl (i, 1))) = {.inr (.inl (i, 0))} := by
      ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      rcases x with _ | ⟨i', t'⟩ | j
      · simp [T, HybridHostTree, hybridTreeAdj]
      · simp only [T, HybridHostTree, hybridTreeAdj, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, h⟩; fin_cases t' <;> simp_all
        · rintro ⟨rfl, rfl⟩; simp
      · simp [T, HybridHostTree, hybridTreeAdj]
    rw [hnb, Finset.card_singleton]
  have hdeg_i2 : ∀ i : Fin a, T.degree (.inr (.inl (i, 2))) = 2 := fun i => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : T.neighborFinset (.inr (.inl (i, 2))) = {.inr (.inl (i, 0)), .inr (.inl (i, 3))} := by
      ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases x with _ | ⟨i', t'⟩ | j
      · simp [T, HybridHostTree, hybridTreeAdj]
      · simp only [T, HybridHostTree, hybridTreeAdj, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, h⟩; fin_cases t' <;> simp_all
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      · simp [T, HybridHostTree, hybridTreeAdj]
    rw [hnb, Finset.card_pair (by simp)]
  have hdeg_i3 : ∀ i : Fin a, T.degree (.inr (.inl (i, 3))) = 1 := fun i => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : T.neighborFinset (.inr (.inl (i, 3))) = {.inr (.inl (i, 2))} := by
      ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      rcases x with _ | ⟨i', t'⟩ | j
      · simp [T, HybridHostTree, hybridTreeAdj]
      · simp only [T, HybridHostTree, hybridTreeAdj, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, h⟩; fin_cases t' <;> simp_all
        · rintro ⟨rfl, rfl⟩; simp
      · simp [T, HybridHostTree, hybridTreeAdj]
    rw [hnb, Finset.card_singleton]
  have hdeg_j : ∀ j : Fin b, T.degree (.inr (.inr j)) = 1 := fun j => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : T.neighborFinset (.inr (.inr j)) = {.inl ()} := by
      ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      rcases x with _ | ⟨i', t'⟩ | j' <;> simp [T, HybridHostTree, hybridTreeAdj]
    rw [hnb, Finset.card_singleton]
  have hT_edges : T.edgeFinset.card + 1 = Fintype.card (HybridTreeVert a b) := by
    have hhs := T.sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type] at hhs
    have h1 : ∑ u : Unit, T.degree (.inl u) = a + b := by simp [hdeg_center]
    have h2 : ∑ i : Fin a, ∑ t : Fin 4, T.degree (.inr (.inl (i, t))) = 7 * a := by
      have : ∀ i : Fin a, ∑ t : Fin 4, T.degree (.inr (.inl (i, t))) = 7 := fun i => by
        rw [Fin.sum_univ_four, hdeg_i0 i, hdeg_i1 i, hdeg_i2 i, hdeg_i3 i]
      simp [this, mul_comm]
    have h3 : ∑ j : Fin b, T.degree (.inr (.inr j)) = b := by simp [hdeg_j]
    have hcard : Fintype.card (HybridTreeVert a b) = 1 + 4 * a + b := by
      simp [HybridTreeVert, Fintype.card_sum, Fintype.card_prod]; ring
    omega
  have hT_tree : T.IsTree := isTree_of_connected_and_card_edgeFinset hT_conn hT_edges
  -- Step 2: Leaf count = `2 a + b`!
  have hleaf : leafCount T = 2 * a + b := by
    unfold leafCount
    have hfilt : Finset.univ.filter (fun v : HybridTreeVert a b => T.degree v = 1) =
        (Finset.univ.image (fun i : Fin a => (Sum.inr (.inl (i, 1)) : HybridTreeVert a b))) ∪
        (Finset.univ.image (fun i : Fin a => (Sum.inr (.inl (i, 3)) : HybridTreeVert a b))) ∪
        (Finset.univ.image (fun j : Fin b => (Sum.inr (.inr j) : HybridTreeVert a b))) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      rcases v with _ | ⟨i, t⟩ | j
      · simp [hdeg_center]; omega
      · fin_cases t
        · simp [hdeg_i0]
        · simp [hdeg_i1]
        · simp [hdeg_i2]
        · simp [hdeg_i3]
      · simp [hdeg_j]
    rw [hfilt, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
      Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
      Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)]
    · simp only [Finset.card_univ, Fintype.card_fin]; omega
    · rw [Finset.disjoint_left]; intro z h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; simp at h
    · rw [Finset.disjoint_left]; intro z h1 h2
      rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp h1 with ha | hb <;>
        rcases Finset.mem_image.mp ‹_› with ⟨_, _, h⟩ <;> cases h
  -- Step 3: Verify `TreeRep` axioms for `hybridSub`!
  refine ⟨⟨hT_tree, hybridSub, ?_, ?_, ?_⟩, hleaf⟩
  · rintro (k | ⟨i, v⟩ | ⟨j, p⟩)
    · exact ⟨.inl (), Finset.mem_univ _⟩
    · fin_cases v <;> simp [hybridSub]
    · fin_cases p <;> simp [hybridSub]
  · rintro (k | ⟨i, v⟩ | ⟨j, p⟩)
    · simp only [hybridSub]
      have : Nonempty ↑((Finset.univ : Finset (HybridTreeVert a b)) : Set (HybridTreeVert a b)) :=
        ⟨⟨.inl (), Finset.mem_univ _⟩⟩
      refine ⟨fun x y => ?_⟩
      obtain ⟨q⟩ := hT_conn x.1 y.1
      exact ⟨q.induce _ (fun _ _ => Finset.mem_univ _)⟩
    · -- Induced connectedness for each `v : Fin 7` (explicit 1-, 2-, 3-, or 4-vertex subtree!).
      fin_cases v
      all_goals
        simp only [hybridSub, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      · -- `v = 0`: `{.inl (), .inr (.inl (i, 0))}` (1 edge)
        let S0 : Finset (HybridTreeVert a b) := {Sum.inl (), Sum.inr (Sum.inl (i, 0))}
        have : Nonempty ↑(S0 : Set (HybridTreeVert a b)) := ⟨⟨Sum.inl (), by simp [S0]⟩⟩
        change (T.induce (S0 : Set (HybridTreeVert a b))).Connected
        refine ⟨fun x y => ?_⟩
        have hx := x.2; have hy := y.2
        simp only [S0, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with h1 | h1 <;> rcases hy with h2 | h2
        · rw [show x = y from Subtype.ext (h1.trans h2.symm)]
        · exact SimpleGraph.Adj.reachable (show T.Adj x.1 y.1 by rw [h1, h2]; rfl)
        · exact SimpleGraph.Adj.reachable (show T.Adj x.1 y.1 by rw [h1, h2]; rfl)
        · rw [show x = y from Subtype.ext (h1.trans h2.symm)]
      · -- `v = 1`: star centered at `(i, 0)` with `{.inl (), (i, 1), (i, 2)}`
        let S1 : Finset (HybridTreeVert a b) :=
          {Sum.inl (), Sum.inr (Sum.inl (i, 0)), Sum.inr (Sum.inl (i, 1)), Sum.inr (Sum.inl (i, 2))}
        let c : ↑(S1 : Set (HybridTreeVert a b)) := ⟨Sum.inr (Sum.inl (i, 0)), by simp [S1]⟩
        have : Nonempty ↑(S1 : Set (HybridTreeVert a b)) := ⟨c⟩
        change (T.induce (S1 : Set (HybridTreeVert a b))).Connected
        have hrc : ∀ x : ↑(S1 : Set (HybridTreeVert a b)),
            (T.induce (S1 : Set (HybridTreeVert a b))).Reachable x c := fun x => by
          have hx := x.2; simp only [S1, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h | h | h
          · exact SimpleGraph.Adj.reachable (show T.Adj x.1 c.1 by rw [h]; rfl)
          · rw [show x = c from Subtype.ext h]
          · exact SimpleGraph.Adj.reachable (show T.Adj x.1 c.1 by rw [h]; exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
          · exact SimpleGraph.Adj.reachable (show T.Adj x.1 c.1 by rw [h]; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩)
        exact ⟨fun x y => (hrc x).trans (hrc y).symm⟩
      · -- `v = 2`: `{(i, 0), (i, 1)}`
        let S2 : Finset (HybridTreeVert a b) := {Sum.inr (Sum.inl (i, 0)), Sum.inr (Sum.inl (i, 1))}
        have : Nonempty ↑(S2 : Set (HybridTreeVert a b)) := ⟨⟨Sum.inr (Sum.inl (i, 0)), by simp [S2]⟩⟩
        change (T.induce (S2 : Set (HybridTreeVert a b))).Connected
        refine ⟨fun x y => ?_⟩
        have hx := x.2; have hy := y.2
        simp only [S2, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with h1 | h1 <;> rcases hy with h2 | h2
        · rw [show x = y from Subtype.ext (h1.trans h2.symm)]
        · exact SimpleGraph.Adj.reachable (show T.Adj x.1 y.1 by rw [h1, h2]; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
        · exact SimpleGraph.Adj.reachable (show T.Adj x.1 y.1 by rw [h1, h2]; exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
        · rw [show x = y from Subtype.ext (h1.trans h2.symm)]
      · -- `v = 3`: singleton `{(i, 3)}`
        let S3 : Finset (HybridTreeVert a b) := {Sum.inr (Sum.inl (i, 3))}
        have : Nonempty ↑(S3 : Set (HybridTreeVert a b)) := ⟨⟨Sum.inr (Sum.inl (i, 3)), by simp [S3]⟩⟩
        change (T.induce (S3 : Set (HybridTreeVert a b))).Connected
        refine ⟨fun x y => ?_⟩
        have hx : x.1 = Sum.inr (Sum.inl (i, 3)) := by simpa [S3] using x.2
        have hy : y.1 = Sum.inr (Sum.inl (i, 3)) := by simpa [S3] using y.2
        rw [show x = y from Subtype.ext (hx.trans hy.symm)]
      · -- `v = 4`: path `(i, 0) - (i, 2) - (i, 3)` (star at `(i, 2)`)
        let S4 : Finset (HybridTreeVert a b) :=
          {Sum.inr (Sum.inl (i, 0)), Sum.inr (Sum.inl (i, 2)), Sum.inr (Sum.inl (i, 3))}
        let c : ↑(S4 : Set (HybridTreeVert a b)) := ⟨Sum.inr (Sum.inl (i, 2)), by simp [S4]⟩
        have : Nonempty ↑(S4 : Set (HybridTreeVert a b)) := ⟨c⟩
        change (T.induce (S4 : Set (HybridTreeVert a b))).Connected
        have hrc : ∀ x : ↑(S4 : Set (HybridTreeVert a b)),
            (T.induce (S4 : Set (HybridTreeVert a b))).Reachable x c := fun x => by
          have hx := x.2; simp only [S4, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h | h
          · exact SimpleGraph.Adj.reachable (show T.Adj x.1 c.1 by rw [h]; exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
          · rw [show x = c from Subtype.ext h]
          · exact SimpleGraph.Adj.reachable (show T.Adj x.1 c.1 by rw [h]; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩)
        exact ⟨fun x y => (hrc x).trans (hrc y).symm⟩
      · -- `v = 5`: singleton `{(i, 1)}`
        let S5 : Finset (HybridTreeVert a b) := {Sum.inr (Sum.inl (i, 1))}
        have : Nonempty ↑(S5 : Set (HybridTreeVert a b)) := ⟨⟨Sum.inr (Sum.inl (i, 1)), by simp [S5]⟩⟩
        change (T.induce (S5 : Set (HybridTreeVert a b))).Connected
        refine ⟨fun x y => ?_⟩
        have hx : x.1 = Sum.inr (Sum.inl (i, 1)) := by simpa [S5] using x.2
        have hy : y.1 = Sum.inr (Sum.inl (i, 1)) := by simpa [S5] using y.2
        rw [show x = y from Subtype.ext (hx.trans hy.symm)]
      · -- `v = 6`: `{(i, 2), (i, 3)}`
        let S6 : Finset (HybridTreeVert a b) := {Sum.inr (Sum.inl (i, 2)), Sum.inr (Sum.inl (i, 3))}
        have : Nonempty ↑(S6 : Set (HybridTreeVert a b)) := ⟨⟨Sum.inr (Sum.inl (i, 2)), by simp [S6]⟩⟩
        change (T.induce (S6 : Set (HybridTreeVert a b))).Connected
        refine ⟨fun x y => ?_⟩
        have hx := x.2; have hy := y.2
        simp only [S6, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with h1 | h1 <;> rcases hy with h2 | h2
        · rw [show x = y from Subtype.ext (h1.trans h2.symm)]
        · exact SimpleGraph.Adj.reachable (show T.Adj x.1 y.1 by rw [h1, h2]; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩)
        · exact SimpleGraph.Adj.reachable (show T.Adj x.1 y.1 by rw [h1, h2]; exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩)
        · rw [show x = y from Subtype.ext (h1.trans h2.symm)]
    · fin_cases p
      · simp only [hybridSub, Fin.isValue, ↓reduceIte]
        let Sp0 : Finset (HybridTreeVert a b) := {Sum.inl (), Sum.inr (Sum.inr j)}
        have : Nonempty ↑(Sp0 : Set (HybridTreeVert a b)) := ⟨⟨Sum.inl (), by simp [Sp0]⟩⟩
        change (T.induce (Sp0 : Set (HybridTreeVert a b))).Connected
        refine ⟨fun x y => ?_⟩
        have hx := x.2; have hy := y.2
        simp only [Sp0, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with h1 | h1 <;> rcases hy with h2 | h2
        · rw [show x = y from Subtype.ext (h1.trans h2.symm)]
        · exact SimpleGraph.Adj.reachable (show T.Adj x.1 y.1 by rw [h1, h2]; trivial)
        · exact SimpleGraph.Adj.reachable (show T.Adj x.1 y.1 by rw [h1, h2]; trivial)
        · rw [show x = y from Subtype.ext (h1.trans h2.symm)]
      · simp only [hybridSub, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        let Sp1 : Finset (HybridTreeVert a b) := {Sum.inr (Sum.inr j)}
        have : Nonempty ↑(Sp1 : Set (HybridTreeVert a b)) := ⟨⟨Sum.inr (Sum.inr j), by simp [Sp1]⟩⟩
        change (T.induce (Sp1 : Set (HybridTreeVert a b))).Connected
        refine ⟨fun x y => ?_⟩
        have hx : x.1 = Sum.inr (Sum.inr j) := by simpa [Sp1] using x.2
        have hy : y.1 = Sum.inr (Sum.inr j) := by simpa [Sp1] using y.2
        rw [show x = y from Subtype.ext (hx.trans hy.symm)]
  · -- Adjacency equivalence `H.Adj x y ↔ ¬Disjoint (hybridSub x) (hybridSub y)`.
    intro x y hne
    rcases x with k₁ | ⟨i₁, u₁⟩ | ⟨j₁, p₁⟩ <;> rcases y with k₂ | ⟨i₂, u₂⟩ | ⟨j₂, p₂⟩
    · simp only [HybridGraph, hybridAdj, hybridSub, Finset.not_disjoint_iff, Finset.mem_univ, and_self]
      exact ⟨fun _ => ⟨.inl (), trivial⟩, fun _ => fun h => hne (congrArg Sum.inl h)⟩
    · simp only [HybridGraph, hybridAdj, hybridSub, Finset.not_disjoint_iff, Finset.mem_univ, true_and, true_iff]
      fin_cases u₂ <;> simp
    · simp only [HybridGraph, hybridAdj, hybridSub, Finset.not_disjoint_iff, Finset.mem_univ, true_and, true_iff]
      fin_cases p₂ <;> simp
    · simp only [HybridGraph, hybridAdj, hybridSub, Finset.not_disjoint_iff, Finset.mem_univ, and_true, true_iff]
      fin_cases u₁ <;> simp
    · simp only [HybridGraph, hybridAdj, Finset.not_disjoint_iff]
      by_cases hij : i₁ = i₂
      · subst hij; simp only [↓reduceIte]
        have huv : u₁ ≠ u₂ := fun h => hne (by rw [h])
        let emb : Fin 5 → HybridTreeVert a b
          | 0 => Sum.inl ()
          | 1 => Sum.inr (Sum.inl (i₁, 0))
          | 2 => Sum.inr (Sum.inl (i₁, 1))
          | 3 => Sum.inr (Sum.inl (i₁, 2))
          | 4 => Sum.inr (Sum.inl (i₁, 3))
        have hemb_inj : Function.Injective emb := by
          intro t₁ t₂ h; fin_cases t₁ <;> fin_cases t₂ <;> simp [emb] at h ⊢
        have hsub_eq : ∀ u : Fin 7, hybridSub (ℓ := ℓ) (a := a) (b := b) (.inr (.inl (i₁, u))) =
            (gadgetMSub5 u).image emb := fun u => by
          fin_cases u <;> simp [hybridSub, gadgetMSub5, emb]
        rw [bbvGadgetM_adj_iff_sub5 u₁ u₂ huv, hsub_eq u₁, hsub_eq u₂]
        constructor
        · rintro ⟨t, ht1, ht2⟩
          exact ⟨emb t, Finset.mem_image_of_mem emb ht1, Finset.mem_image_of_mem emb ht2⟩
        · rintro ⟨z, hz1, hz2⟩
          rcases Finset.mem_image.mp hz1 with ⟨t₁, ht1, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨t₂, ht2, heq⟩
          exact ⟨t₁, ht1, hemb_inj heq ▸ ht2⟩
      · simp only [hij, ↓reduceIte]
        have hM_mem : ∀ (i : Fin a) (u : Fin 7) (z : HybridTreeVert a b),
            z ∈ hybridSub (ℓ := ℓ) (a := a) (b := b) (.inr (.inl (i, u))) →
            (z = .inl () ∧ (u = 0 ∨ u = 1)) ∨ (∃ k : Fin 4, z = .inr (.inl (i, k))) := by
          intro i u z hz
          fin_cases u
          · simp [hybridSub] at hz
            rcases hz with rfl | rfl
            · exact Or.inl ⟨rfl, Or.inl rfl⟩
            · exact Or.inr ⟨0, rfl⟩
          · simp [hybridSub] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact Or.inl ⟨rfl, Or.inr rfl⟩
            · exact Or.inr ⟨0, rfl⟩
            · exact Or.inr ⟨1, rfl⟩
            · exact Or.inr ⟨2, rfl⟩
          · simp [hybridSub] at hz
            rcases hz with rfl | rfl
            · exact Or.inr ⟨0, rfl⟩
            · exact Or.inr ⟨1, rfl⟩
          · simp [hybridSub] at hz
            exact Or.inr ⟨3, hz⟩
          · simp [hybridSub] at hz
            rcases hz with rfl | rfl | rfl
            · exact Or.inr ⟨0, rfl⟩
            · exact Or.inr ⟨2, rfl⟩
            · exact Or.inr ⟨3, rfl⟩
          · simp [hybridSub] at hz
            exact Or.inr ⟨1, hz⟩
          · simp [hybridSub] at hz
            rcases hz with rfl | rfl
            · exact Or.inr ⟨2, rfl⟩
            · exact Or.inr ⟨3, rfl⟩
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨.inl (), ?_, ?_⟩
          · rcases h1 with rfl | rfl <;> simp [hybridSub]
          · rcases h2 with rfl | rfl <;> simp [hybridSub]
        · rintro ⟨z, hz1, hz2⟩
          rcases hM_mem i₁ u₁ z hz1 with ⟨rfl, h1⟩ | ⟨k₁, rfl⟩
          · rcases hM_mem i₂ u₂ (.inl ()) hz2 with ⟨_, h2⟩ | ⟨_, h⟩
            · exact ⟨h1, h2⟩
            · cases h
          · rcases hM_mem i₂ u₂ (.inr (.inl (i₁, k₁))) hz2 with ⟨h, _⟩ | ⟨k₂, h⟩
            · cases h
            · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
              exact (hij h.1).elim
    · simp only [HybridGraph, hybridAdj, Finset.not_disjoint_iff]
      fin_cases u₁ <;> fin_cases p₂ <;> simp [hybridSub]
    · simp only [HybridGraph, hybridAdj, hybridSub, Finset.not_disjoint_iff, Finset.mem_univ, and_true, true_iff]
      fin_cases p₁ <;> simp
    · simp only [HybridGraph, hybridAdj, Finset.not_disjoint_iff]
      fin_cases p₁ <;> fin_cases u₂ <;> simp [hybridSub]
    · simp only [HybridGraph, hybridAdj, Finset.not_disjoint_iff]
      by_cases hij : j₁ = j₂
      · subst hij; simp only [↓reduceIte]
        fin_cases p₁ <;> fin_cases p₂
        · exact (hne rfl).elim
        · exact ⟨fun _ => ⟨.inr (.inr j₁), by simp [hybridSub], by simp [hybridSub]⟩, fun _ => by decide⟩
        · exact ⟨fun _ => ⟨.inr (.inr j₁), by simp [hybridSub], by simp [hybridSub]⟩, fun _ => by decide⟩
        · exact (hne rfl).elim
      · simp only [hij, ↓reduceIte]
        fin_cases p₁ <;> fin_cases p₂
        · exact ⟨fun _ => ⟨.inl (), by simp [hybridSub], by simp [hybridSub]⟩, fun _ => ⟨rfl, rfl⟩⟩
        · simp [hybridSub, hij, Ne.symm hij]
        · simp [hybridSub, hij, Ne.symm hij]
        · simp [hybridSub, hij, Ne.symm hij]

/-- **Lower bound on leafage (Draft 1, Prop. `prop:hybrid`)**:
Every tree representation of `HybridGraph ℓ a b` (`a + b ≥ 2`) has at least `2 * a + b` leaves! -/
theorem hybrid_leafage_lower_bound {W : Type*} [Fintype W] [DecidableEq W]
    {ℓ a b : ℕ} (hab : 2 ≤ a + b) {T : SimpleGraph W} [DecidableRel T.Adj]
    (rep : TreeRep (HybridGraph ℓ a b) T) :
    2 * a + b ≤ leafCount T := by
  classical
  let H := HybridGraph ℓ a b
  -- The `2a + b` simplicial witness vertices `Y`: vertices `3` and `5` in each `M`-copy, and leaf `1` in each edge-copy!
  let Y : Finset (HybridVert ℓ a b) :=
    (Finset.univ.image (fun i : Fin a => (Sum.inr (.inl (i, 3)) : HybridVert ℓ a b))) ∪
    (Finset.univ.image (fun i : Fin a => (Sum.inr (.inl (i, 5)) : HybridVert ℓ a b))) ∪
    (Finset.univ.image (fun j : Fin b => (Sum.inr (.inr (j, 1)) : HybridVert ℓ a b)))
  have hY_card : Y.card = 2 * a + b := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
      Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
      Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)]
    · simp only [Finset.card_univ, Fintype.card_fin]; omega
    · rw [Finset.disjoint_left]; intro z h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; simp at h
    · rw [Finset.disjoint_left]; intro z h1 h2
      rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp h1 with ha | hb <;>
        rcases Finset.mem_image.mp ‹_› with ⟨_, _, h⟩ <;> cases h
  -- Crucial property of `Y`: for every `y ∈ Y`, all OTHER elements `x ∈ Y \ {y}` lie in the same
  -- connected component of `H - N[y]` (via port `0` of every other copy and/or `0` of `y`'s own copy)!
  have hY_indep : ∀ x ∈ Y, ∀ y ∈ Y, ¬H.Adj x y := by
    intro x hx y hy hadj
    have hxy : x ≠ y := H.ne_of_adj hadj
    rcases Finset.mem_union.mp hx with h1 | h3
    · rcases Finset.mem_union.mp h1 with h1a | h1b
      · rcases Finset.mem_image.mp h1a with ⟨i, _, rfl⟩
        rcases Finset.mem_union.mp hy with h2 | h4
        · rcases Finset.mem_union.mp h2 with h2a | h2b
          · rcases Finset.mem_image.mp h2a with ⟨j, _, rfl⟩
            by_cases hij : i = j
            · subst hij; exact hxy rfl
            · simp [H, HybridGraph, hybridAdj, hij] at hadj
          · rcases Finset.mem_image.mp h2b with ⟨j, _, rfl⟩
            by_cases hij : i = j
            · subst hij; simp [H, HybridGraph, hybridAdj, bbvGadgetM, bbvGadgetMEdges, graphOfEdgeList, edgeListAdjBool] at hadj
            · simp [H, HybridGraph, hybridAdj, hij] at hadj
        · rcases Finset.mem_image.mp h4 with ⟨j, _, rfl⟩; simp [H, HybridGraph, hybridAdj] at hadj
      · rcases Finset.mem_image.mp h1b with ⟨i, _, rfl⟩
        rcases Finset.mem_union.mp hy with h2 | h4
        · rcases Finset.mem_union.mp h2 with h2a | h2b
          · rcases Finset.mem_image.mp h2a with ⟨j, _, rfl⟩
            by_cases hij : i = j
            · subst hij; simp [H, HybridGraph, hybridAdj, bbvGadgetM, bbvGadgetMEdges, graphOfEdgeList, edgeListAdjBool] at hadj
            · simp [H, HybridGraph, hybridAdj, hij] at hadj
          · rcases Finset.mem_image.mp h2b with ⟨j, _, rfl⟩
            by_cases hij : i = j
            · subst hij; exact hxy rfl
            · simp [H, HybridGraph, hybridAdj, hij] at hadj
        · rcases Finset.mem_image.mp h4 with ⟨j, _, rfl⟩; simp [H, HybridGraph, hybridAdj] at hadj
    · rcases Finset.mem_image.mp h3 with ⟨i, _, rfl⟩
      rcases Finset.mem_union.mp hy with h2 | h4
      · rcases Finset.mem_union.mp h2 with h2a | h2b <;>
          rcases Finset.mem_image.mp ‹_› with ⟨j, _, rfl⟩ <;> simp [H, HybridGraph, hybridAdj] at hadj
      · rcases Finset.mem_image.mp h4 with ⟨j, _, rfl⟩
        by_cases hij : i = j
        · subst hij; exact hxy rfl
        · simp [H, HybridGraph, hybridAdj, hij] at hadj
  -- For any `y ∈ Y` and any `x₁, x₂ ∈ Y \ {y}`, `x₁` and `x₂` are connected in `H - N[y]`!
  have hY_conn_avoid : ∀ (y : HybridVert ℓ a b) (hy : y ∈ Y) (x₁ : HybridVert ℓ a b) (hx₁ : x₁ ∈ Y)
      (x₂ : HybridVert ℓ a b) (hx₂ : x₂ ∈ Y) (hx1y : x₁ ≠ y) (hx2y : x₂ ≠ y),
      (H.induce {v : HybridVert ℓ a b | v ≠ y ∧ ¬H.Adj v y}).Reachable
        ⟨x₁, ⟨hx1y, hY_indep x₁ hx₁ y hy⟩⟩
        ⟨x₂, ⟨hx2y, hY_indep x₂ hx₂ y hy⟩⟩ := by
    intro y hy x₁ hx₁ x₂ hx₂ hx1y hx2y
    let S := {v : HybridVert ℓ a b | v ≠ y ∧ ¬H.Adj v y}
    -- Every `x ∈ Y \ {y}` reaches a port `p ∈ S`! And all ports in `S` are pairwise adjacent!
    have hto_port : ∀ (x : HybridVert ℓ a b) (hx : x ∈ Y) (hxy : x ≠ y), ∃ p : ↑S, isHybridPort p.1 = true ∧
        (H.induce S).Reachable ⟨x, ⟨hxy, hY_indep x hx y hy⟩⟩ p := by
      intro x hx hxy
      -- Every `y ∈ Y` is NOT adjacent to port `0` of ANY `M`-copy, and is NOT adjacent to port `0` of any OTHER edge-copy!
      have hM0_in_S : ∀ i : Fin a, (Sum.inr (.inl (i, 0)) : HybridVert ℓ a b) ∈ S := fun i => by
        refine ⟨?_, ?_⟩
        · intro h; rcases Finset.mem_union.mp hy with h1 | h3
          · rcases Finset.mem_union.mp h1 with h1a | h1b <;> rcases Finset.mem_image.mp ‹_› with ⟨_, _, heq⟩ <;> simp [← heq] at h
          · rcases Finset.mem_image.mp h3 with ⟨_, _, heq⟩; simp [← heq] at h
        · intro hadj; rcases Finset.mem_union.mp hy with h1 | h3
          · rcases Finset.mem_union.mp h1 with h1a | h1b <;> rcases Finset.mem_image.mp ‹_› with ⟨j, _, heq⟩ <;>
              (rw [← heq] at hadj; by_cases hij : i = j <;> simp [H, HybridGraph, hybridAdj, hij, bbvGadgetM, bbvGadgetMEdges, graphOfEdgeList, edgeListAdjBool] at hadj)
          · rcases Finset.mem_image.mp h3 with ⟨j, _, heq⟩
            rw [← heq] at hadj; simp [H, HybridGraph, hybridAdj] at hadj
      rcases Finset.mem_union.mp hx with h1 | h3
      · rcases Finset.mem_union.mp h1 with h1a | h1b
        · rcases Finset.mem_image.mp h1a with ⟨i, _, rfl⟩
          -- `x = (i, 3)`: path `(i, 3) - (i, 4) - (i, 0)` avoids `N[y]` (since `y ≠ (i, 3)` implies `y` is NOT adjacent to `(i, 4)`! Wait: `(i, 5)` is NOT adjacent to `(i, 4)` in `M`!).
          have h4_S : (Sum.inr (.inl (i, 4)) : HybridVert ℓ a b) ∈ S := by
            refine ⟨?_, ?_⟩
            · intro h; rcases Finset.mem_union.mp hy with ha | hc
              · rcases Finset.mem_union.mp ha with h1' | h2' <;> rcases Finset.mem_image.mp ‹_› with ⟨_, _, heq⟩ <;> simp [← heq] at h
              · rcases Finset.mem_image.mp hc with ⟨_, _, heq⟩; simp [← heq] at h
            · intro hadj; rcases Finset.mem_union.mp hy with ha | hc
              · rcases Finset.mem_union.mp ha with h1' | h2'
                · rcases Finset.mem_image.mp h1' with ⟨j, _, heq⟩
                  have hij : i ≠ j := fun h => hxy (by rw [← heq, h])
                  rw [← heq] at hadj; simp [H, HybridGraph, hybridAdj, hij] at hadj
                · rcases Finset.mem_image.mp h2' with ⟨j, _, heq⟩
                  rw [← heq] at hadj
                  by_cases hij : i = j <;> simp [H, HybridGraph, hybridAdj, hij, bbvGadgetM, bbvGadgetMEdges, graphOfEdgeList, edgeListAdjBool] at hadj
              · rcases Finset.mem_image.mp hc with ⟨j, _, heq⟩; rw [← heq] at hadj; simp [H, HybridGraph, hybridAdj] at hadj
          refine ⟨⟨.inr (.inl (i, 0)), hM0_in_S i⟩, rfl, ?_⟩
          have e1 : (H.induce S).Adj ⟨.inr (.inl (i, 3)), ⟨hxy, hY_indep _ hx y hy⟩⟩ ⟨.inr (.inl (i, 4)), h4_S⟩ := by
            rw [SimpleGraph.induce_adj]; simp [H, HybridGraph, hybridAdj]; decide
          have e2 : (H.induce S).Adj ⟨.inr (.inl (i, 4)), h4_S⟩ ⟨.inr (.inl (i, 0)), hM0_in_S i⟩ := by
            rw [SimpleGraph.induce_adj]; simp [H, HybridGraph, hybridAdj]; decide
          exact e1.reachable.trans e2.reachable
        · rcases Finset.mem_image.mp h1b with ⟨i, _, rfl⟩
          -- `x = (i, 5)`: path `(i, 5) - (i, 2) - (i, 0)` avoids `N[y]` (since `(i, 3)` is NOT adjacent to `(i, 2)` in `M`!).
          have h2_S : (Sum.inr (.inl (i, 2)) : HybridVert ℓ a b) ∈ S := by
            refine ⟨?_, ?_⟩
            · intro h; rcases Finset.mem_union.mp hy with ha | hc
              · rcases Finset.mem_union.mp ha with h1' | h2' <;> rcases Finset.mem_image.mp ‹_› with ⟨_, _, heq⟩ <;> simp [← heq] at h
              · rcases Finset.mem_image.mp hc with ⟨_, _, heq⟩; simp [← heq] at h
            · intro hadj; rcases Finset.mem_union.mp hy with ha | hc
              · rcases Finset.mem_union.mp ha with h1' | h2'
                · rcases Finset.mem_image.mp h1' with ⟨j, _, heq⟩
                  rw [← heq] at hadj
                  by_cases hij : i = j <;> simp [H, HybridGraph, hybridAdj, hij, bbvGadgetM, bbvGadgetMEdges, graphOfEdgeList, edgeListAdjBool] at hadj
                · rcases Finset.mem_image.mp h2' with ⟨j, _, heq⟩
                  have hij : i ≠ j := fun h => hxy (by rw [← heq, h])
                  rw [← heq] at hadj; simp [H, HybridGraph, hybridAdj, hij] at hadj
              · rcases Finset.mem_image.mp hc with ⟨j, _, heq⟩; rw [← heq] at hadj; simp [H, HybridGraph, hybridAdj] at hadj
          refine ⟨⟨.inr (.inl (i, 0)), hM0_in_S i⟩, rfl, ?_⟩
          have e1 : (H.induce S).Adj ⟨.inr (.inl (i, 5)), ⟨hxy, hY_indep _ hx y hy⟩⟩ ⟨.inr (.inl (i, 2)), h2_S⟩ := by
            rw [SimpleGraph.induce_adj]; simp [H, HybridGraph, hybridAdj]; decide
          have e2 : (H.induce S).Adj ⟨.inr (.inl (i, 2)), h2_S⟩ ⟨.inr (.inl (i, 0)), hM0_in_S i⟩ := by
            rw [SimpleGraph.induce_adj]; simp [H, HybridGraph, hybridAdj]; decide
          exact e1.reachable.trans e2.reachable
      · rcases Finset.mem_image.mp h3 with ⟨j, _, rfl⟩
        -- `x = (j, 1)`: edge `(j, 1) - (j, 0)` avoids `N[y]` (since `y ≠ (j, 1)`!)
        have hp_S : (Sum.inr (.inr (j, 0)) : HybridVert ℓ a b) ∈ S := by
          refine ⟨?_, ?_⟩
          · intro h; rcases Finset.mem_union.mp hy with ha | hc
            · rcases Finset.mem_union.mp ha with h1' | h2' <;> rcases Finset.mem_image.mp ‹_› with ⟨_, _, heq⟩ <;> simp [← heq] at h
            · rcases Finset.mem_image.mp hc with ⟨_, _, heq⟩; simp [← heq] at h
          · intro hadj; rcases Finset.mem_union.mp hy with ha | hc
            · rcases Finset.mem_union.mp ha with h1' | h2' <;> rcases Finset.mem_image.mp ‹_› with ⟨_, _, heq⟩ <;>
                (rw [← heq] at hadj; simp [H, HybridGraph, hybridAdj] at hadj)
            · rcases Finset.mem_image.mp hc with ⟨j', _, heq⟩
              have hjj : j ≠ j' := fun h => hxy (by rw [← heq, h])
              rw [← heq] at hadj; simp [H, HybridGraph, hybridAdj, hjj] at hadj
        refine ⟨⟨.inr (.inr (j, 0)), hp_S⟩, rfl, ?_⟩
        exact (show (H.induce S).Adj ⟨.inr (.inr (j, 1)), ⟨hxy, hY_indep _ hx y hy⟩⟩ ⟨.inr (.inr (j, 0)), hp_S⟩ from by
          rw [SimpleGraph.induce_adj]; simp [H, HybridGraph, hybridAdj]).reachable
    obtain ⟨p₁, hp₁, hr₁⟩ := hto_port x₁ hx₁ hx1y
    obtain ⟨p₂, hp₂, hr₂⟩ := hto_port x₂ hx₂ hx2y
    have hp12 : (H.induce S).Reachable p₁ p₂ := by
      by_cases heq : p₁ = p₂
      · rw [heq]
      · refine SimpleGraph.Adj.reachable ?_
        change H.Adj p₁.1 p₂.1
        have hne : p₁.1 ≠ p₂.1 := fun h => heq (Subtype.ext h)
        rcases hp1' : p₁.1 with _ | ⟨i₁, u₁⟩ | ⟨j₁, q₁⟩ <;> rcases hp2' : p₂.1 with _ | ⟨i₂, u₂⟩ | ⟨j₂, q₂⟩
        · simp [isHybridPort, hp1'] at hp₁
        · simp [isHybridPort, hp1'] at hp₁
        · simp [isHybridPort, hp1'] at hp₁
        · simp [isHybridPort, hp2'] at hp₂
        · simp only [isHybridPort, hp1', Bool.or_eq_true, beq_iff_eq] at hp₁
          simp only [isHybridPort, hp2', Bool.or_eq_true, beq_iff_eq] at hp₂
          simp only [H, HybridGraph, hybridAdj]
          split_ifs with hij
          · subst hij
            have hu12 : u₁ ≠ u₂ := fun h => hne (by rw [hp1', hp2', h])
            rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;> simp_all <;> decide
          · exact ⟨hp₁, hp₂⟩
        · simp only [isHybridPort, hp1', Bool.or_eq_true, beq_iff_eq] at hp₁
          simp only [isHybridPort, hp2', beq_iff_eq] at hp₂
          exact ⟨hp₁, hp₂⟩
        · simp [isHybridPort, hp2'] at hp₂
        · simp only [isHybridPort, hp1', beq_iff_eq] at hp₁
          simp only [isHybridPort, hp2', Bool.or_eq_true, beq_iff_eq] at hp₂
          exact ⟨hp₁, hp₂⟩
        · simp only [isHybridPort, hp1', beq_iff_eq] at hp₁
          simp only [isHybridPort, hp2', beq_iff_eq] at hp₂
          have hjj : j₁ ≠ j₂ := fun h => hne (by rw [hp1', hp2', h, hp₁, hp₂])
          simp [H, HybridGraph, hybridAdj, hjj, hp₁, hp₂]
    exact hr₁.trans (hp12.trans hr₂.symm)
  -- Step 2: Carry out the tree-separation leaf lower bound (Draft 1, lines 775–786).
  have hY_ge2 : 2 ≤ Y.card := by omega
  obtain ⟨y₀, hy₀, y₁, hy₁, hy01⟩ := Finset.one_lt_card.mp (by omega : 1 < Y.card)
  have hW_ge2 : 2 ≤ Fintype.card W := by
    by_contra hlt
    exact hY_indep y₀ hy₀ y₁ hy₁ (rep.complete_of_card_le_one (by omega) y₀ y₁ hy01)
  -- Helper: any walk in `H - N[y]` induces reachability in `T - F_y` between any nodes in the endpoints' subtrees!
  have hlift_avoid : ∀ y ∈ Y, ∀ x₁ x₂ : HybridVert ℓ a b,
      (hx1 : x₁ ≠ y ∧ ¬H.Adj x₁ y) → (hx2 : x₂ ≠ y ∧ ¬H.Adj x₂ y) →
      (H.induce {v : HybridVert ℓ a b | v ≠ y ∧ ¬H.Adj v y}).Reachable ⟨x₁, hx1⟩ ⟨x₂, hx2⟩ →
      ∀ (w₁ : W) (hw1 : w₁ ∈ rep.sub x₁) (w₂ : W) (hw2 : w₂ ∈ rep.sub x₂),
        (T.induce (rep.sub y : Set W)ᶜ).Reachable
          ⟨w₁, Finset.disjoint_left.mp (by
            by_contra hnd; exact hx1.2 ((rep.adj_iff x₁ y hx1.1).mpr hnd)) hw1⟩
          ⟨w₂, Finset.disjoint_left.mp (by
            by_contra hnd; exact hx2.2 ((rep.adj_iff x₂ y hx2.1).mpr hnd)) hw2⟩ := by
    intro y hy x₁ x₂ hx1 hx2 hreach w₁ hw1 w₂ hw2
    have hsub_disj : ∀ v : HybridVert ℓ a b, v ≠ y ∧ ¬H.Adj v y → Disjoint (rep.sub v) (rep.sub y) := by
      intro v hv; by_contra hnd; exact hv.2 ((rep.adj_iff v y hv.1).mpr hnd)
    have hsub_reach : ∀ (v : HybridVert ℓ a b) (hv : v ≠ y ∧ ¬H.Adj v y)
        (a₁ : W) (ha1 : a₁ ∈ rep.sub v) (a₂ : W) (ha2 : a₂ ∈ rep.sub v),
        (T.induce (rep.sub y : Set W)ᶜ).Reachable
          ⟨a₁, Finset.disjoint_left.mp (hsub_disj v hv) ha1⟩
          ⟨a₂, Finset.disjoint_left.mp (hsub_disj v hv) ha2⟩ := by
      intro v hv a₁ ha1 a₂ ha2
      obtain ⟨p⟩ := rep.sub_conn v ⟨a₁, ha1⟩ ⟨a₂, ha2⟩
      have hstep : ∀ {p₁ p₂ : ↑(rep.sub v : Set W)}, (T.induce (rep.sub v : Set W)).Walk p₁ p₂ →
          (T.induce (rep.sub y : Set W)ᶜ).Reachable
            ⟨p₁.1, Finset.disjoint_left.mp (hsub_disj v hv) p₁.2⟩
            ⟨p₂.1, Finset.disjoint_left.mp (hsub_disj v hv) p₂.2⟩ := by
        intro p₁ p₂ q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons q₁ q₂ _ hadj _ ih =>
          have hadj' : (T.induce (rep.sub y : Set W)ᶜ).Adj
              ⟨q₁.1, Finset.disjoint_left.mp (hsub_disj v hv) q₁.2⟩
              ⟨q₂.1, Finset.disjoint_left.mp (hsub_disj v hv) q₂.2⟩ := hadj
          exact hadj'.reachable.trans ih
      exact hstep p
    obtain ⟨p⟩ := hreach
    have hwalk : ∀ {u v : ↑{v : HybridVert ℓ a b | v ≠ y ∧ ¬H.Adj v y}},
        (H.induce {v : HybridVert ℓ a b | v ≠ y ∧ ¬H.Adj v y}).Walk u v →
        ∀ (a₁ : W) (ha1 : a₁ ∈ rep.sub u.1) (a₂ : W) (ha2 : a₂ ∈ rep.sub v.1),
          (T.induce (rep.sub y : Set W)ᶜ).Reachable
            ⟨a₁, Finset.disjoint_left.mp (hsub_disj u.1 u.2) ha1⟩
            ⟨a₂, Finset.disjoint_left.mp (hsub_disj v.1 v.2) ha2⟩ := by
      intro u v q
      induction q with
      | @nil u' => intro a₁ ha1 a₂ ha2; exact hsub_reach u'.1 u'.2 a₁ ha1 a₂ ha2
      | @cons u₁ v₁ _ huv _ ih =>
        intro a₁ ha1 a₂ ha2
        have hnd : ¬Disjoint (rep.sub u₁.1) (rep.sub v₁.1) :=
          (rep.adj_iff u₁.1 v₁.1 (H.ne_of_adj huv)).mp huv
        obtain ⟨m, hm1, hm2⟩ := Finset.not_disjoint_iff.mp hnd
        exact (hsub_reach u₁.1 u₁.2 a₁ ha1 m hm1).trans (ih m hm2 a₂ ha2)
    exact hwalk p w₁ hw1 w₂ hw2
  -- For each `y ∈ Y`, pick a canonical other element `otherY y ∈ Y \ {y}` and build `(X_y, Y_y, e_y, u_y, v_y, z_y)`.
  have hother : ∀ y ∈ Y, ∃ x ∈ Y, x ≠ y := fun y hy => by
    by_cases h : y = y₀
    · exact ⟨y₁, hy₁, h ▸ hy01.symm⟩
    · exact ⟨y₀, hy₀, Ne.symm h⟩
  have hsep_data : ∀ y : {y // y ∈ Y},
      ∃ (X_y Y_y : Finset W) (u_y v_y z_y : W),
        X_y = Y_yᶜ ∧
        rep.sub y.1 ⊆ Y_y ∧
        (∀ x ∈ Y, x ≠ y.1 → rep.sub x ⊆ X_y) ∧
        u_y ∈ rep.sub y.1 ∧ v_y ∈ X_y ∧ T.Adj u_y v_y ∧
        (∀ a ∈ Y_y, ∀ b ∈ X_y, T.Adj a b → a = u_y ∧ b = v_y) ∧
        (T.induce (Y_y : Set W)).Connected ∧
        T.degree z_y = 1 ∧ z_y ∈ Y_y := by
    intro ⟨y, hy⟩
    obtain ⟨x₀, hx₀, hx₀y⟩ := hother y hy
    obtain ⟨w₀, hw₀⟩ := rep.sub_nonempty x₀
    have hw₀_not : w₀ ∉ rep.sub y := Finset.disjoint_left.mp (by
      by_contra hnd; exact hY_indep x₀ hx₀ y hy ((rep.adj_iff x₀ y hx₀y).mpr hnd)) hw₀
    let T_av := T.induce (rep.sub y : Set W)ᶜ
    let comp₀ := T_av.connectedComponentMk ⟨w₀, hw₀_not⟩
    let X_y : Finset W := Finset.univ.filter (fun w : W =>
      ∃ hw : w ∉ rep.sub y, T_av.connectedComponentMk ⟨w, hw⟩ = comp₀)
    let Y_y : Finset W := X_yᶜ
    have hXY : X_y = Y_yᶜ := by simp [Y_y]
    have hFy_sub : rep.sub y ⊆ Y_y := by
      intro w hw; simp only [Y_y, X_y, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨hnot, _⟩; exact hnot hw
    have hFx_sub : ∀ x ∈ Y, x ≠ y → rep.sub x ⊆ X_y := by
      intro x hx hxy w hw
      have hdisj : Disjoint (rep.sub x) (rep.sub y) := by
        by_contra hnd; exact hY_indep x hx y hy ((rep.adj_iff x y hxy).mpr hnd)
      have hw_not : w ∉ rep.sub y := Finset.disjoint_left.mp hdisj hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_not, ?_⟩
      have hr := hlift_avoid y hy x x₀ ⟨hxy, hY_indep x hx y hy⟩ ⟨hx₀y, hY_indep x₀ hx₀ y hy⟩
        (hY_conn_avoid y hy x hx x₀ hx₀ hxy hx₀y) w hw w₀ hw₀
      exact SimpleGraph.ConnectedComponent.sound hr
    -- Every edge between `Y_y` and `X_y` has its `Y_y`-endpoint in `rep.sub y`!
    have hedge_in_Fy : ∀ a ∈ Y_y, ∀ b ∈ X_y, T.Adj a b → a ∈ rep.sub y := by
      intro a ha b hb hab
      by_contra ha_not
      rcases (Finset.mem_filter.mp hb).2 with ⟨hb_not, hb_comp⟩
      have hadj_av : T_av.Adj ⟨a, ha_not⟩ ⟨b, hb_not⟩ := hab
      have ha_X : a ∈ X_y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_not,
        (SimpleGraph.ConnectedComponent.sound hadj_av.reachable).trans hb_comp⟩
      exact (Finset.mem_compl.mp ha) ha_X
    -- Existence of at least one edge between `Y_y` and `X_y`:
    obtain ⟨wy, hwy⟩ := rep.sub_nonempty y
    have hex_edge : ∃ a ∈ Y_y, ∃ b ∈ X_y, T.Adj a b := by
      obtain ⟨p⟩ := rep.isTree.connected wy w₀
      have hstep : ∀ {c d : W}, T.Walk c d → c ∈ Y_y → d ∈ X_y → ∃ a ∈ Y_y, ∃ b ∈ X_y, T.Adj a b := by
        intro c d q hc hd
        induction q with
        | nil => exact ((Finset.mem_compl.mp hc) hd).elim
        | @cons c₁ c₂ _ h12 _ ih =>
          by_cases hc2 : c₂ ∈ X_y
          · exact ⟨c₁, hc, c₂, hc2, h12⟩
          · exact ih (Finset.mem_compl.mpr hc2) hd
      exact hstep p (hFy_sub hwy) (hFx_sub x₀ hx₀ hx₀y hw₀)
    obtain ⟨u_y, hu_Y, v_y, hv_X, huv_adj⟩ := hex_edge
    have hu_Fy : u_y ∈ rep.sub y := hedge_in_Fy u_y hu_Y v_y hv_X huv_adj
    -- Uniqueness of the edge `(u_y, v_y)` between `Y_y` and `X_y`!
    have hunique_edge : ∀ a ∈ Y_y, ∀ b ∈ X_y, T.Adj a b → a = u_y ∧ b = v_y := by
      intro a ha b hb hab
      have ha_Fy : a ∈ rep.sub y := hedge_in_Fy a ha b hb hab
      -- Build a walk from `a` to `b` via `a -(in F_y)-> u_y - v_y -(in X_y)-> b`!
      -- Compare its simple path reduction with the single edge `a - b`!
      obtain ⟨pF⟩ := rep.sub_conn y ⟨a, ha_Fy⟩ ⟨u_y, hu_Fy⟩
      rcases (Finset.mem_filter.mp hv_X).2 with ⟨hv_not, hv_c⟩
      rcases (Finset.mem_filter.mp hb).2 with ⟨hb_not, hb_c⟩
      obtain ⟨pX⟩ := SimpleGraph.ConnectedComponent.exact (hv_c.trans hb_c.symm)
      let pFT : T.Walk a u_y := pF.toPath.1.map (SimpleGraph.Embedding.induce _).toHom
      let pXT : T.Walk v_y b := pX.toPath.1.map (SimpleGraph.Embedding.induce _).toHom
      have hpFT_supp : pFT.support = pF.toPath.1.support.map Subtype.val :=
        SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce (rep.sub y : Set W)).toHom pF.toPath.1
      have hpXT_supp : pXT.support = pX.toPath.1.support.map Subtype.val :=
        SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce (rep.sub y : Set W)ᶜ).toHom pX.toPath.1
      have hpFT_path : pFT.IsPath := (SimpleGraph.Walk.isPath_def _).mpr (by
        rw [hpFT_supp]; exact pF.toPath.2.support_nodup.map Subtype.val_injective)
      have hpXT_path : pXT.IsPath := (SimpleGraph.Walk.isPath_def _).mpr (by
        rw [hpXT_supp]; exact pX.toPath.2.support_nodup.map Subtype.val_injective)
      have hpFT_inY : ∀ w ∈ pFT.support, w ∈ rep.sub y := fun w hw => by
        rw [hpFT_supp, List.mem_map] at hw
        rcases hw with ⟨z, _, rfl⟩; exact z.2
      have hpXT_notY : ∀ w ∈ pXT.support, w ∉ rep.sub y := fun w hw => by
        rw [hpXT_supp, List.mem_map] at hw
        rcases hw with ⟨z, _, rfl⟩; exact z.2
      have hcomb_path : (pFT.append (.cons huv_adj pXT)).IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
          SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_append]
        refine ⟨hpFT_path.support_nodup, hpXT_path.support_nodup, fun w₁ h1 w₂ h2 heq => ?_⟩
        exact hpXT_notY w₂ h2 (heq ▸ hpFT_inY w₁ h1)
      have hedge_path : (SimpleGraph.Walk.cons hab .nil : T.Walk a b).IsPath := by
        rw [SimpleGraph.Walk.isPath_def]; simp [T.ne_of_adj hab]
      have heq_walk := (rep.isTree.existsUnique_path a b).unique hcomb_path hedge_path
      have hlen := congrArg SimpleGraph.Walk.length heq_walk
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil] at hlen
      have hlenF0 : pFT.length = 0 := by omega
      have hlenX0 : pXT.length = 0 := by omega
      have ha_eq : a = u_y := by
        cases hq : pFT with
        | nil => rfl
        | cons _ _ => rw [hq] at hlenF0; simp at hlenF0
      have hb_eq : v_y = b := by
        cases hq : pXT with
        | nil => rfl
        | cons _ _ => rw [hq] at hlenX0; simp at hlenX0
      exact ⟨ha_eq, hb_eq.symm⟩
    -- Connectedness of `Y_y` in `T`: for every `w ∈ Y_y`, the unique path from `w` to `u_y` stays in `Y_y`!
    have hYy_conn : (T.induce (Y_y : Set W)).Connected := by
      have : Nonempty ↑(Y_y : Set W) := ⟨⟨u_y, hu_Y⟩⟩
      have hto_u : ∀ w : ↑(Y_y : Set W), (T.induce (Y_y : Set W)).Reachable w ⟨u_y, hu_Y⟩ := by
        intro ⟨w, hw⟩
        obtain ⟨p, hp⟩ := (rep.isTree.existsUnique_path w u_y).exists
        have hstay : ∀ z ∈ p.support, z ∈ Y_y := by
          -- If `p` ever leaves `Y_y` to `X_y`, it must cross the UNIQUE edge `u_y - v_y`, meaning `u_y` appears BEFORE the end of `p`, violating `p.IsPath`!
          by_contra hnot
          push Not at hnot
          obtain ⟨z, hzP, hz_notY⟩ := hnot
          have hzX : z ∈ X_y := by simpa [Y_y] using hz_notY
          -- Walk backward from `z` to `u_y` along `p.dropUntil z hzP`: it must cross from `X_y` to `Y_y`!
          have hcross : ∀ {c d : W} (q : T.Walk c d), c ∈ X_y → d ∈ Y_y →
              ∃ a b : W, a ∈ X_y ∧ b ∈ Y_y ∧ T.Adj a b ∧ a ∈ q.support ∧ b ∈ q.support := by
            intro c d q hc hd
            induction q with
            | nil => exact ((Finset.mem_compl.mp hd) hc).elim
            | @cons c₁ c₂ _ h12 _ ih =>
              by_cases hc2 : c₂ ∈ Y_y
              · exact ⟨c₁, c₂, hc, hc2, h12, SimpleGraph.Walk.start_mem_support _,
                  List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)⟩
              · obtain ⟨a, b, ha, hb, hab, ham, hbm⟩ := ih (by simpa [Y_y] using hc2) hd
                exact ⟨a, b, ha, hb, hab, List.mem_cons_of_mem _ ham, List.mem_cons_of_mem _ hbm⟩
          -- On `p.takeUntil z hzP` (from `w ∈ Y_y` to `z ∈ X_y`), it crosses from `Y_y` to `X_y` at `(u_y, v_y)`, so `u_y ∈ (p.takeUntil z hzP).support`!
          have hcross1 : ∀ {c d : W} (q : T.Walk c d), c ∈ Y_y → d ∈ X_y →
              ∃ a b : W, a ∈ Y_y ∧ b ∈ X_y ∧ T.Adj a b ∧ a ∈ q.support := by
            intro c d q hc hd
            induction q with
            | nil => exact ((Finset.mem_compl.mp hc) hd).elim
            | @cons c₁ c₂ _ h12 _ ih =>
              by_cases hc2 : c₂ ∈ X_y
              · exact ⟨c₁, c₂, hc, hc2, h12, SimpleGraph.Walk.start_mem_support _⟩
              · obtain ⟨a, b, ha, hb, hab, ham⟩ := ih (Finset.mem_compl.mpr hc2) hd
                exact ⟨a, b, ha, hb, hab, List.mem_cons_of_mem _ ham⟩
          obtain ⟨a, b, haY, hbX, hab, ha_tk⟩ := hcross1 (p.takeUntil z hzP) hw hzX
          obtain ⟨hau, _⟩ := hunique_edge a haY b hbX hab
          subst a
          -- Now `u_y ∈ (p.takeUntil z hzP).support`, AND `u_y` is the endpoint of `p.dropUntil z hzP`, AND `z ≠ u_y` (`z ∈ X_y, u_y ∈ Y_y`), contradicting `p.IsPath`!
          have hzu : z ≠ u_y := fun h => (Finset.mem_compl.mp hu_Y) (h ▸ hzX)
          have hnd := hp.support_nodup
          have hsupp : p.support = (p.takeUntil z hzP).support ++ (p.dropUntil z hzP).support.tail :=
            (congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec p hzP)).symm.trans
              (SimpleGraph.Walk.support_append _ _)
          rw [hsupp, List.nodup_append] at hnd
          have hu_tail : u_y ∈ (p.dropUntil z hzP).support.tail := by
            have hne_d : ¬(p.dropUntil z hzP).Nil := SimpleGraph.Walk.not_nil_of_ne hzu
            cases hq : p.dropUntil z hzP with
            | nil => rw [hq] at hne_d; exact (hne_d .nil).elim
            | cons _ _ => simp [SimpleGraph.Walk.end_mem_support]
          exact hnd.2.2 u_y ha_tk u_y hu_tail rfl
        exact ⟨p.induce (Y_y : Set W) hstay⟩
      exact ⟨fun a b => (hto_u a).trans (hto_u b).symm⟩
    -- Existence of a leaf `z_y ∈ Y_y` of `T`!
    have hex_leaf : ∃ z_y : W, T.degree z_y = 1 ∧ z_y ∈ Y_y := by
      by_cases hcard1 : Y_y.card = 1
      · obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hcard1
        have htu : u_y = t := Finset.mem_singleton.mp (ht ▸ hu_Y)
        subst htu
        have hnb : T.neighborFinset u_y = {v_y} := by
          ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · intro hux
            by_cases hxX : x ∈ X_y
            · exact (hunique_edge u_y hu_Y x hxX hux).2
            · have hxY : x ∈ Y_y := Finset.mem_compl.mpr hxX
              rw [ht, Finset.mem_singleton] at hxY
              exact (T.ne_of_adj hux hxY.symm).elim
          · rintro rfl; exact huv_adj
        exact ⟨u_y, by rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton], hu_Y⟩
      · have hcard_pos : 1 ≤ Y_y.card := Finset.card_pos.mpr ⟨u_y, hu_Y⟩
        have hcard2 : 2 ≤ Fintype.card ↑(Y_y : Set W) := by
          change 2 ≤ Fintype.card {x // x ∈ Y_y}; rw [Fintype.card_coe]; omega
        have hTY_tree : (T.induce (Y_y : Set W)).IsTree :=
          isTree_induce_of_connected rep.isTree hYy_conn
        obtain ⟨z₁, z₂, hz12, hz1, hz2⟩ := exists_two_leaves_of_isTree hTY_tree hcard2
        have hpick : ∃ z : ↑(Y_y : Set W), (T.induce (Y_y : Set W)).degree z = 1 ∧ z.1 ≠ u_y := by
          by_cases h1 : z₁.1 = u_y
          · exact ⟨z₂, hz2, fun h2 => hz12 (Subtype.ext (h1.trans h2.symm))⟩
          · exact ⟨z₁, hz1, h1⟩
        obtain ⟨z, hz_deg1, hzu⟩ := hpick
        -- Clean bijection between `T.neighborFinset z.1` and `(T.induce Y_y).neighborFinset z`:
        have hdeg_eq' : T.degree z.1 = (T.induce (Y_y : Set W)).degree z := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          symm
          refine Finset.card_bij (fun (x : ↑(Y_y : Set W)) _ => x.1)
            (fun x hx => (SimpleGraph.mem_neighborFinset T z.1 x.1).mpr
              ((SimpleGraph.mem_neighborFinset (T.induce (Y_y : Set W)) z x).mp hx))
            (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ?_)
          have hzx : T.Adj z.1 x := (SimpleGraph.mem_neighborFinset _ _ _).mp hx
          have hxY : x ∈ Y_y := by
            by_contra hxnot
            have hxX : x ∈ X_y := by simpa [Y_y] using hxnot
            exact hzu (hunique_edge z.1 z.2 x hxX hzx).1
          exact ⟨⟨x, hxY⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hzx, rfl⟩
        exact ⟨z.1, by rw [hdeg_eq', hz_deg1], z.2⟩
    obtain ⟨z_y, hz_deg1, hz_Y⟩ := hex_leaf
    exact ⟨X_y, Y_y, u_y, v_y, z_y, hXY, hFy_sub, hFx_sub, hu_Fy, hv_X, huv_adj, hunique_edge,
      hYy_conn, hz_deg1, hz_Y⟩
  choose Xf Yf uf vf zf hXY hFy_sub hFx_sub huf_Fy hvf_X huv_adj hunique hYconn hzf_deg hzf_Y
    using hsep_data
  -- Step 3: Show `Disjoint (Yf x) (Yf y)` for all `x ≠ y : {y // y ∈ Y}`!
  have hY_disj : ∀ x y : {y // y ∈ Y}, x ≠ y → Disjoint (Yf x) (Yf y) := by
    intro x y hxy
    have hxy_val : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    -- Show `Yf x ⊆ Xf y` (since `Yf x` is connected in `T`, misses the cut-edge `s(uf y, vf y)` OR equals `Xf y` when cut-edges coincide!).
    suffices hsub : Yf x ⊆ Xf y by
      rw [Finset.disjoint_left]; intro w h1 h2
      have := hsub h1
      rw [hXY y] at this
      exact (Finset.mem_compl.mp this) h2
    by_cases he_eq : s(uf x, vf x) = s(uf y, vf y)
    · -- Same cut-edge: `Yf x` is connected in `T`, contains `rep.sub x ⊆ Xf y`, and CANNOT cross `s(uf y, vf y)` into `Yf y`!
      -- Wait: if `w ∈ Yf x ∩ Yf y`, take a path in `Yf x` from `wx ∈ rep.sub x ⊆ Xf y` to `w ∈ Yf y`; it crosses `s(uf y, vf y) = s(uf x, vf x)`, which has `vf x ∈ Xf x` NOT in `Yf x`, contradiction!
      intro w hw
      by_contra hw_notX
      have hwYy : w ∈ Yf y := by rw [hXY y, Finset.mem_compl, not_not] at hw_notX; exact hw_notX
      obtain ⟨wx, hwx⟩ := rep.sub_nonempty x.1
      have hwx_Yx : wx ∈ Yf x := hFy_sub x hwx
      have hwx_Xy : wx ∈ Xf y := hFx_sub y x.1 x.2 hxy_val hwx
      obtain ⟨p⟩ := hYconn x ⟨wx, hwx_Yx⟩ ⟨w, hw⟩
      have hcross : ∀ {c d : ↑(Yf x : Set W)}, (T.induce (Yf x : Set W)).Walk c d →
          c.1 ∈ Xf y → d.1 ∈ Yf y →
          ∃ a b : ↑(Yf x : Set W), a.1 ∈ Xf y ∧ b.1 ∈ Yf y ∧ T.Adj a.1 b.1 := by
        intro c d q hc hd
        induction q with
        | nil => rw [hXY y] at hc; exact ((Finset.mem_compl.mp hc) hd).elim
        | @cons c₁ c₂ _ h12 _ ih =>
          by_cases hc2 : c₂.1 ∈ Yf y
          · exact ⟨c₁, c₂, hc, hc2, h12⟩
          · exact ih (by rw [hXY y]; exact Finset.mem_compl.mpr hc2) hd
      obtain ⟨a, b, haXy, hbYy, hab⟩ := hcross p hwx_Xy hwYy
      obtain ⟨hbu, hav⟩ := hunique y b.1 hbYy a.1 haXy hab.symm
      have hpair : s(a.1, b.1) = s(uf x, vf x) := by rw [hav, hbu, Sym2.eq_swap, he_eq]
      have hvx_in : vf x ∈ s(a.1, b.1) := hpair ▸ Sym2.mem_mk_right _ _
      simp only [Sym2.mem_iff] at hvx_in
      have hvx_notYx : vf x ∉ Yf x := by
        have := hvf_X x; rw [hXY x] at this; exact Finset.mem_compl.mp this
      rcases hvx_in with h | h
      · exact hvx_notYx (h ▸ a.2)
      · exact hvx_notYx (h ▸ b.2)
    · -- Different cut-edges: `uf y ∈ rep.sub y ⊆ Xf x`, and `vf y ∈ Xf x` too (else `s(vf y, uf y)` crosses `(Yf x, Xf x)`, forcing `s(uf x, vf x) = s(uf y, vf y)`!).
      have hufy_Xx : uf y ∈ Xf x := hFx_sub x y.1 y.2 hxy_val.symm (huf_Fy y)
      have hvfy_Xx : vf y ∈ Xf x := by
        by_contra hnot
        have hvfy_Yx : vf y ∈ Yf x := by rw [hXY x, Finset.mem_compl, not_not] at hnot; exact hnot
        obtain ⟨h1, h2⟩ := hunique x (vf y) hvfy_Yx (uf y) hufy_Xx (huv_adj y).symm
        exact he_eq (by rw [← h1, ← h2, Sym2.eq_swap])
      -- Hence `Yf x` contains NEITHER `uf y` NOR `vf y`, so any path in `Yf x` from `wx ∈ rep.sub x ⊆ Xf y` to `w ∈ Yf x` cannot cross `s(uf y, vf y)`, forcing `w ∈ Xf y`!
      intro w hw
      by_contra hw_notX
      have hwYy : w ∈ Yf y := by rw [hXY y, Finset.mem_compl, not_not] at hw_notX; exact hw_notX
      obtain ⟨wx, hwx⟩ := rep.sub_nonempty x.1
      have hwx_Yx : wx ∈ Yf x := hFy_sub x hwx
      have hwx_Xy : wx ∈ Xf y := hFx_sub y x.1 x.2 hxy_val hwx
      obtain ⟨p⟩ := hYconn x ⟨wx, hwx_Yx⟩ ⟨w, hw⟩
      have hcross : ∀ {c d : ↑(Yf x : Set W)}, (T.induce (Yf x : Set W)).Walk c d →
          c.1 ∈ Xf y → d.1 ∈ Yf y →
          ∃ a b : ↑(Yf x : Set W), a.1 ∈ Xf y ∧ b.1 ∈ Yf y ∧ T.Adj a.1 b.1 := by
        intro c d q hc hd
        induction q with
        | nil => rw [hXY y] at hc; exact ((Finset.mem_compl.mp hc) hd).elim
        | @cons c₁ c₂ _ h12 _ ih =>
          by_cases hc2 : c₂.1 ∈ Yf y
          · exact ⟨c₁, c₂, hc, hc2, h12⟩
          · exact ih (by rw [hXY y]; exact Finset.mem_compl.mpr hc2) hd
      obtain ⟨a, b, haXy, hbYy, hab⟩ := hcross p hwx_Xy hwYy
      obtain ⟨hbu, _⟩ := hunique y b.1 hbYy a.1 haXy hab.symm
      rw [hXY x] at hufy_Xx
      exact (Finset.mem_compl.mp hufy_Xx) (hbu ▸ b.2)
  -- Step 4: `zf` injects `{y // y ∈ Y}` into the leaves of `T`!
  have hzf_inj : Function.Injective zf := fun x y heq => by
    by_contra hne
    exact Finset.disjoint_left.mp (hY_disj x y hne) (hzf_Y x) (heq ▸ hzf_Y y)
  have hsub_leaf : Finset.univ.image zf ⊆ Finset.univ.filter (fun w : W => T.degree w = 1) := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨y, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzf_deg y⟩
  have hle := Finset.card_le_card hsub_leaf
  rw [Finset.card_image_of_injective _ hzf_inj, Finset.card_univ, Fintype.card_coe, hY_card] at hle
  exact hle

/-- **Non-Hamiltonicity of `H(ℓ, a, b)` (Draft 1, Prop. `prop:hybrid`)**:
Whenever `ℓ ≥ 1` and `2 * ℓ + 1 ≤ a + b`, `HybridGraph ℓ a b` is non-Hamiltonian! -/
theorem hybrid_not_isHamiltonian {ℓ a b : ℕ} (hℓ : 1 ≤ ℓ) (hm : 2 * ℓ + 1 ≤ a + b) :
    ¬(HybridGraph ℓ a b).IsHamiltonian := by
  classical
  intro hH
  let G := HybridGraph ℓ a b
  have hcard_ge3 : 3 ≤ Fintype.card (HybridVert ℓ a b) := by
    rw [card_hybridVert]; omega
  obtain ⟨e, he⟩ := isHamiltonian_exists_cyclic_equiv hcard_ge3 hH
  let N := Fintype.card (HybridVert ℓ a b)
  -- Define the `a + b ≥ 2ℓ + 1` disjoint copy interior sets `W_c` (`c : Fin a ⊕ Fin b`):
  -- for `M`-copy `i`, `{.inr (.inl (i, v)) | v ∈ {2,3,4,5,6}}`; for edge-copy `j`, `{.inr (.inr (j, 1))}`.
  -- Count indices `k : Fin N` adjacent on the cycle to `K = {.inl t}`.
  let apexIdx : Finset (Fin N) := Finset.univ.filter (fun k : Fin N =>
    match e k with | .inl _ => true | .inr _ => false)
  have hapex_card : apexIdx.card = ℓ := by
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin ℓ)))
      (fun k _ => match e k with | .inl t => t | .inr _ => ⟨0, by omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (by simp)
    · intro k₁ h1 k₂ h2 heq
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rcases he1 : e k₁ with t₁ | _
      · rcases he2 : e k₂ with t₂ | _
        · rw [he1, he2] at heq; exact e.injective (he1.trans ((congrArg Sum.inl heq).trans he2.symm))
        · simp [he2] at h2'
      · simp [he1] at h1'
    · intro t _
      refine ⟨e.symm (.inl t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Equiv.apply_symm_apply]⟩, ?_⟩
      simp [Equiv.apply_symm_apply]
  -- Vertices whose cyclic neighbor is in `K` (at most `2 ℓ` of them, since `cycPrev` and `cycNext` are bijections!).
  let endIdx : Finset (Fin N) := apexIdx.image cycNext ∪ apexIdx.image cycPrev
  have hend_card : endIdx.card ≤ 2 * ℓ := by
    calc endIdx.card ≤ (apexIdx.image cycNext).card + (apexIdx.image cycPrev).card := Finset.card_union_le _ _
      _ ≤ apexIdx.card + apexIdx.card := by
        have h1 := Finset.card_image_le (f := cycNext) (s := apexIdx)
        have h2 := Finset.card_image_le (f := cycPrev) (s := apexIdx)
        omega
      _ = 2 * ℓ := by rw [hapex_card]; omega
  -- Map each `k ∈ endIdx` to its copy in `Option (Fin a ⊕ Fin b)` (`none` if `K` or port, `some (.inl i)` if `M`-interior `i`, `some (.inr j)` if edge-leaf `j`)!
  let copyOf : HybridVert ℓ a b → Option (Fin a ⊕ Fin b)
    | .inl _ => none
    | .inr (.inl (i, v)) => if v = 0 ∨ v = 1 then none else some (.inl i)
    | .inr (.inr (j, p)) => if p = 0 then none else some (.inr j)
  let hitCopies : Finset (Fin a ⊕ Fin b) :=
    Finset.univ.filter (fun c : Fin a ⊕ Fin b => ∃ k ∈ endIdx, copyOf (e k) = some c)
  have hhit_le : hitCopies.card ≤ 2 * ℓ := by
    have hsub : hitCopies.image some ⊆ endIdx.image (fun k => copyOf (e k)) := by
      intro o ho; rcases Finset.mem_image.mp ho with ⟨c, hc, rfl⟩
      rcases (Finset.mem_filter.mp hc).2 with ⟨k, hk, hck⟩
      exact Finset.mem_image.mpr ⟨k, hk, hck⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (Option.some_injective _)] at h1
    exact h1.trans (Finset.card_image_le.trans hend_card)
  have htot_copies : Fintype.card (Fin a ⊕ Fin b) = a + b := by simp [Fintype.card_sum]
  have hmiss : (Finset.univ \ hitCopies).Nonempty := by
    have hcard_s : (Finset.univ \ hitCopies).card ≥ Fintype.card (Fin a ⊕ Fin b) - hitCopies.card := by
      have := Finset.le_card_sdiff hitCopies Finset.univ; simpa using this
    exact Finset.card_pos.mp (by omega)
  obtain ⟨c₀, hc₀⟩ := hmiss
  have hc₀_clean : ∀ k : Fin N, copyOf (e k) = some c₀ → k ∉ endIdx := fun k hk hke =>
    (Finset.mem_sdiff.mp hc₀).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hke, hk⟩)
  -- That means for EVERY `k : Fin N` with `copyOf (e k) = some c₀`, NEITHER `e (cycPrev k)` NOR `e (cycNext k)` lies in `K`!
  have hno_apex_nb : ∀ k : Fin N, copyOf (e k) = some c₀ →
      (match e (cycNext k) with | .inl _ => False | .inr _ => True) ∧
      (match e (cycPrev k) with | .inl _ => False | .inr _ => True) := by
    intro k hk
    have hnot := hc₀_clean k hk
    have hNpos : 0 < N := by omega
    refine ⟨?_, ?_⟩
    · rcases hn : e (cycNext k) with t | _
      · apply hnot; refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨cycNext k, ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hn]⟩
        · exact cycPrev_cycNext k
      · trivial
    · rcases hp : e (cycPrev k) with t | _
      · apply hnot; refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨cycPrev k, ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hp]⟩
        · exact cycNext_cycPrev k
      · trivial
  -- Case 1: `c₀ = .inr j` (an edge-copy `{p_j, i_j}`): `i_j` has ONLY ONE neighbor outside `K` (namely `p_j`), impossible on a cycle of length `≥ 3`!
  rcases c₀ with i₀ | j₀
  · -- Case 2: `c₀ = .inl i₀` (an `M`-copy): both neighbors of every interior vertex `(i₀, v)` (`v ∈ {2,3,4,5,6}`) lie inside `M`-copy `i₀`!
    -- Start at port `0` (`k₀ := e.symm (.inr (.inl (i₀, 0)))`) and port `1` (`k₁ := e.symm (.inr (.inl (i₀, 1)))`).
    -- Since `K` is nonempty (`ℓ ≥ 1`), pick `kA := e.symm (.inl ⟨0, by omega⟩)`.
    -- Walk forward from `k₀` around the cycle: it hits either `k₁` or `kA` first; actually even simpler,
    -- consider the two arcs of the cycle between `k₀` and `k₁`! One arc contains `kA` (outside copy `i₀`),
    -- and every vertex of the interior `{(i₀, 2)..(i₀, 6)}` MUST lie on the OTHER arc (because any interior vertex
    -- lies in a maximal block of interior vertices bounded at BOTH ends by distinct ports of `i₀`, i.e., `k₀` and `k₁`!).
    -- Wait: let's prove that directly in 35 lines: build the `bbvGadgetM` Hamilton path from `0` to `1`, contradicting `bbvGadgetM_no_ham_path`!
    let k₀ : Fin N := e.symm (.inr (.inl (i₀, 0)))
    let k₁ : Fin N := e.symm (.inr (.inl (i₀, 1)))
    have hk0_eq : e k₀ = .inr (.inl (i₀, 0)) := e.apply_symm_apply _
    have hk1_eq : e k₁ = .inr (.inl (i₀, 1)) := e.apply_symm_apply _
    have hk01 : k₀ ≠ k₁ := fun h => by
      have := congrArg e h; rw [hk0_eq, hk1_eq] at this; simp at this
    -- Cyclic shift `shift t = (k₀ + t) % N`: `shift 0 = k₀`, and `k₁ = shift d` for some `0 < d < N`.
    let shift (t : ℕ) : Fin N := ⟨(k₀.val + t) % N, Nat.mod_lt _ (by omega)⟩
    have hshift0 : shift 0 = k₀ := Fin.ext (by simp [shift, Nat.mod_eq_of_lt k₀.isLt])
    have hshift_succ : ∀ t : ℕ, cycNext (shift t) = shift (t + 1) := fun t => by
      apply Fin.ext; simp only [cycNext, shift, Nat.add_assoc, Nat.mod_add_mod]
    have hshift_adj : ∀ t : ℕ, G.Adj (e (shift t)) (e (shift (t + 1))) := fun t => by
      rw [← hshift_succ t]; exact he (shift t)
    have hshift_inj : ∀ t₁ t₂ : ℕ, t₁ < N → t₂ < N → shift t₁ = shift t₂ → t₁ = t₂ := by
      intro t₁ t₂ h1 h2 heq
      have hval := congrArg Fin.val heq
      dsimp only [shift] at hval
      have hk0_lt := k₀.isLt
      -- `(k₀ + t₁) % N = (k₀ + t₂) % N` with `0 ≤ t₁, t₂ < N` implies `t₁ = t₂`!
      by_cases c1 : k₀.val + t₁ < N <;> by_cases c2 : k₀.val + t₂ < N
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hval; omega
      · have hmod2 : (k₀.val + t₂) % N = k₀.val + t₂ - N := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt c1, hmod2] at hval; omega
      · have hmod1 : (k₀.val + t₁) % N = k₀.val + t₁ - N := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, Nat.mod_eq_of_lt c2] at hval; omega
      · have hmod1 : (k₀.val + t₁) % N = k₀.val + t₁ - N := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (k₀.val + t₂) % N = k₀.val + t₂ - N := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, hmod2] at hval; omega
    have hshift_surj : ∀ k : Fin N, ∃ t < N, shift t = k := fun k => by
      refine ⟨(k.val + N - k₀.val) % N, Nat.mod_lt _ (by omega), ?_⟩
      apply Fin.ext; dsimp only [shift]
      have hk0_lt := k₀.isLt; have hk_lt := k.isLt
      by_cases hle : k₀.val ≤ k.val
      · have h1 : (k.val + N - k₀.val) % N = k.val - k₀.val := by
          have : k.val + N - k₀.val = (k.val - k₀.val) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show k₀.val + (k.val - k₀.val) = k.val by omega, Nat.mod_eq_of_lt hk_lt]
      · have h1 : (k.val + N - k₀.val) % N = k.val + N - k₀.val := Nat.mod_eq_of_lt (by omega)
        rw [h1, show k₀.val + (k.val + N - k₀.val) = k.val + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hk_lt]
    obtain ⟨d, hd_lt, hd_eq⟩ := hshift_surj k₁
    have hd_pos : 0 < d := by
      by_contra h0; have hd0 : d = 0 := by omega
      apply hk01; rw [← hd_eq, hd0]; apply Fin.ext; simp [shift, Nat.mod_eq_of_lt k₀.isLt]
    -- Every neighbor of an interior vertex `e k = .inr (.inl (i₀, v))` (`v ≥ 2`) on the cycle is ANOTHER vertex of copy `i₀`!
    have hint_nb_copy : ∀ k : Fin N, ∀ v : Fin 7, v ≠ 0 → v ≠ 1 → e k = .inr (.inl (i₀, v)) →
        (∃ v' : Fin 7, e (cycNext k) = .inr (.inl (i₀, v')) ∧ bbvGadgetM.Adj v v') ∧
        (∃ v' : Fin 7, e (cycPrev k) = .inr (.inl (i₀, v')) ∧ bbvGadgetM.Adj v v') := by
      intro k v hv0 hv1 hek
      have hcopy : copyOf (e k) = some (.inl i₀) := by simp [hek, copyOf, hv0, hv1]
      obtain ⟨hnA, hpA⟩ := hno_apex_nb k hcopy
      have hnext := he k
      have hprev := (he (cycPrev k)).symm
      rw [cycNext_cycPrev k] at hprev
      rw [hek] at hnext hprev
      refine ⟨?_, ?_⟩
      · rcases hne : e (cycNext k) with t | ⟨j, w⟩ | ⟨j, p⟩
        · simp [hne] at hnA
        · rw [hne] at hnext
          by_cases hij : i₀ = j
          · subst hij; exact ⟨w, rfl, by simpa [G, HybridGraph, hybridAdj] using hnext⟩
          · simp [G, HybridGraph, hybridAdj, hij, hv0, hv1] at hnext
        · rw [hne] at hnext; simp [G, HybridGraph, hybridAdj, hv0, hv1] at hnext
      · rcases hpe : e (cycPrev k) with t | ⟨j, w⟩ | ⟨j, p⟩
        · simp [hpe] at hpA
        · rw [hpe] at hprev
          by_cases hij : i₀ = j
          · subst hij; exact ⟨w, rfl, by simpa [G, HybridGraph, hybridAdj] using hprev⟩
          · simp [G, HybridGraph, hybridAdj, hij, hv0, hv1] at hprev
        · rw [hpe] at hprev; simp [G, HybridGraph, hybridAdj, hv0, hv1] at hprev
    -- Helper: if ANY interior vertex of `i₀` lies in `{shift 1, ..., shift (d - 1)}`, then EVERY vertex of `{shift 1, ..., shift (d - 1)}` is an interior vertex of `i₀`!
    -- Symmetrically for `{shift (d + 1), ..., shift (N - 1)}`!
    have hint_spread_lo : ∀ t : ℕ, 0 < t → t < d →
        (∃ v : Fin 7, v ≠ 0 ∧ v ≠ 1 ∧ e (shift t) = .inr (.inl (i₀, v))) →
        ∀ s : ℕ, 0 < s → s < d → ∃ v : Fin 7, v ≠ 0 ∧ v ≠ 1 ∧ e (shift s) = .inr (.inl (i₀, v)) := by
      intro t ht1 ht2 hex
      have hup : ∀ m : ℕ, t + m < d → ∃ v : Fin 7, v ≠ 0 ∧ v ≠ 1 ∧ e (shift (t + m)) = .inr (.inl (i₀, v)) := by
        intro m; induction m with
        | zero => intro _; exact hex
        | succ m ih =>
          intro hlt
          obtain ⟨v, hv0, hv1, hev⟩ := ih (by omega)
          obtain ⟨⟨w, hw, _⟩, _⟩ := hint_nb_copy (shift (t + m)) v hv0 hv1 hev
          rw [hshift_succ] at hw
          have hw0 : w ≠ 0 := fun h => by
            have := hshift_inj (t + m + 1) 0 (by omega) (by omega) (e.injective (hw.trans (by rw [h, ← hk0_eq]; congr 1; apply Fin.ext; simp [shift, Nat.mod_eq_of_lt k₀.isLt])))
            omega
          have hw1 : w ≠ 1 := fun h => by
            have := hshift_inj (t + m + 1) d (by omega) hd_lt (e.injective (hw.trans (by rw [h, ← hk1_eq, hd_eq])))
            omega
          exact ⟨w, hw0, hw1, hw⟩
      have hdn : ∀ m : ℕ, m < t → ∃ v : Fin 7, v ≠ 0 ∧ v ≠ 1 ∧ e (shift (t - m)) = .inr (.inl (i₀, v)) := by
        intro m; induction m with
        | zero => intro _; simpa using hex
        | succ m ih =>
          intro hlt
          obtain ⟨v, hv0, hv1, hev⟩ := ih (by omega)
          obtain ⟨_, ⟨w, hw, _⟩⟩ := hint_nb_copy (shift (t - m)) v hv0 hv1 hev
          have hprev_eq : cycPrev (shift (t - m)) = shift (t - (m + 1)) := by
            have : t - m = t - (m + 1) + 1 := by omega
            rw [this, ← hshift_succ, cycPrev_cycNext]
          rw [hprev_eq] at hw
          have hw0 : w ≠ 0 := fun h => by
            have := hshift_inj (t - (m + 1)) 0 (by omega) (by omega) (e.injective (hw.trans (by rw [h, ← hk0_eq]; congr 1; apply Fin.ext; simp [shift, Nat.mod_eq_of_lt k₀.isLt])))
            omega
          have hw1 : w ≠ 1 := fun h => by
            have := hshift_inj (t - (m + 1)) d (by omega) hd_lt (e.injective (hw.trans (by rw [h, ← hk1_eq, hd_eq])))
            omega
          exact ⟨w, hw0, hw1, hw⟩
      intro s hs1 hs2
      by_cases hst : t ≤ s
      · have := hup (s - t) (by omega); rwa [Nat.add_sub_cancel' hst] at this
      · have := hdn (t - s) (by omega); rwa [Nat.sub_sub_self (by omega)] at this
    have hint_spread_hi : ∀ t : ℕ, d < t → t < N →
        (∃ v : Fin 7, v ≠ 0 ∧ v ≠ 1 ∧ e (shift t) = .inr (.inl (i₀, v))) →
        ∀ s : ℕ, d < s → s < N → ∃ v : Fin 7, v ≠ 0 ∧ v ≠ 1 ∧ e (shift s) = .inr (.inl (i₀, v)) := by
      intro t ht1 ht2 hex
      have hup : ∀ m : ℕ, t + m < N → ∃ v : Fin 7, v ≠ 0 ∧ v ≠ 1 ∧ e (shift (t + m)) = .inr (.inl (i₀, v)) := by
        intro m; induction m with
        | zero => intro _; exact hex
        | succ m ih =>
          intro hlt
          obtain ⟨v, hv0, hv1, hev⟩ := ih (by omega)
          obtain ⟨⟨w, hw, _⟩, _⟩ := hint_nb_copy (shift (t + m)) v hv0 hv1 hev
          rw [hshift_succ] at hw
          have hw0 : w ≠ 0 := fun h => by
            have := hshift_inj (t + m + 1) 0 (by omega) (by omega) (e.injective (hw.trans (by rw [h, ← hk0_eq]; congr 1; apply Fin.ext; simp [shift, Nat.mod_eq_of_lt k₀.isLt])))
            omega
          have hw1 : w ≠ 1 := fun h => by
            have := hshift_inj (t + m + 1) d (by omega) hd_lt (e.injective (hw.trans (by rw [h, ← hk1_eq, hd_eq])))
            omega
          exact ⟨w, hw0, hw1, hw⟩
      have hdn : ∀ m : ℕ, d < t - m → ∃ v : Fin 7, v ≠ 0 ∧ v ≠ 1 ∧ e (shift (t - m)) = .inr (.inl (i₀, v)) := by
        intro m; induction m with
        | zero => intro _; simpa using hex
        | succ m ih =>
          intro hlt
          obtain ⟨v, hv0, hv1, hev⟩ := ih (by omega)
          obtain ⟨_, ⟨w, hw, _⟩⟩ := hint_nb_copy (shift (t - m)) v hv0 hv1 hev
          have hprev_eq : cycPrev (shift (t - m)) = shift (t - (m + 1)) := by
            have : t - m = t - (m + 1) + 1 := by omega
            rw [this, ← hshift_succ, cycPrev_cycNext]
          rw [hprev_eq] at hw
          have hw0 : w ≠ 0 := fun h => by
            have := hshift_inj (t - (m + 1)) 0 (by omega) (by omega) (e.injective (hw.trans (by rw [h, ← hk0_eq]; congr 1; apply Fin.ext; simp [shift, Nat.mod_eq_of_lt k₀.isLt])))
            omega
          have hw1 : w ≠ 1 := fun h => by
            have := hshift_inj (t - (m + 1)) d (by omega) hd_lt (e.injective (hw.trans (by rw [h, ← hk1_eq, hd_eq])))
            omega
          exact ⟨w, hw0, hw1, hw⟩
      intro s hs1 hs2
      by_cases hst : t ≤ s
      · have := hup (s - t) (by omega); rwa [Nat.add_sub_cancel' hst] at this
      · have := hdn (t - s) (by omega); rwa [Nat.sub_sub_self (by omega)] at this
    -- Pick apex vertex `kA = e.symm (.inl ⟨0, hℓ⟩)`: `kA = shift tA` lies in EITHER `(0, d)` OR `(d, N)`.
    obtain ⟨tA, htA_lt, htA_eq⟩ := hshift_surj (e.symm (.inl ⟨0, by omega⟩))
    have htA_e : e (shift tA) = .inl ⟨0, by omega⟩ := by rw [htA_eq, e.apply_symm_apply]
    have htA_ne0 : tA ≠ 0 := fun h => by
      have : e (shift 0) = .inr (.inl (i₀, 0)) := by rw [hshift0]; exact hk0_eq
      rw [← h, htA_e] at this; cases this
    have htA_ned : tA ≠ d := fun h => by rw [h, hd_eq, hk1_eq] at htA_e; cases htA_e
    -- Therefore ALL 5 interior vertices `(i₀, 2)..(i₀, 6)` lie on the arc NOT containing `tA`!
    -- Hence that arc has length EXACTLY 6 (5 interior vertices + 2 ports `0, 1`), giving a Hamilton path of `bbvGadgetM` from `0` to `1`!
    apply bbvGadgetM_no_ham_path
    by_cases htA_hi : d < tA
    · -- Apex is in `(d, N)`, so `(d, N)` contains NO interior vertex of `i₀`; ALL 5 interior vertices lie in `(0, d)`!
      have hno_hi : ∀ t : ℕ, d < t → t < N → ¬∃ v : Fin 7, v ≠ 0 ∧ v ≠ 1 ∧ e (shift t) = .inr (.inl (i₀, v)) := by
        intro t ht1 ht2 hex
        obtain ⟨_, _, _, heA⟩ := hint_spread_hi t ht1 ht2 hex tA htA_hi htA_lt
        rw [htA_e] at heA; cases heA
      -- Every interior vertex `v ∈ {2,3,4,5,6}` maps into `(0, d)`!
      have hlo_all : ∀ s : ℕ, 0 < s → s < d → ∃ v : Fin 7, v ≠ 0 ∧ v ≠ 1 ∧ e (shift s) = .inr (.inl (i₀, v)) := by
        obtain ⟨t2, ht2_lt, ht2_eq⟩ := hshift_surj (e.symm (.inr (.inl (i₀, 2))))
        have ht2_e : e (shift t2) = .inr (.inl (i₀, 2)) := by rw [ht2_eq, e.apply_symm_apply]
        have ht2_ne0 : t2 ≠ 0 := fun h => by
          have : e (shift 0) = .inr (.inl (i₀, 0)) := by rw [hshift0]; exact hk0_eq
          rw [← h, ht2_e] at this; simp at this
        have ht2_ned : t2 ≠ d := fun h => by rw [h, hd_eq, hk1_eq] at ht2_e; simp at ht2_e
        have ht2_lo : t2 < d := by
          by_contra hge; exact hno_hi t2 (by omega) ht2_lt ⟨2, by decide, by decide, ht2_e⟩
        exact hint_spread_lo t2 (by omega) ht2_lo ⟨2, by decide, by decide, ht2_e⟩
      -- Map `s ∈ [0..d]` to `v(s) : Fin 7` (`0` at `s = 0`, `1` at `s = d`, interior at `0 < s < d`)!
      have hv_ex : ∀ s : Fin (d + 1), ∃ v : Fin 7, e (shift s.val) = .inr (.inl (i₀, v)) := fun s => by
        by_cases h0 : s.val = 0
        · exact ⟨0, by rw [h0, hshift0, hk0_eq]⟩
        · by_cases hd' : s.val = d
          · exact ⟨1, by rw [hd', hd_eq, hk1_eq]⟩
          · obtain ⟨v, _, _, hv⟩ := hlo_all s.val (by omega) (by omega); exact ⟨v, hv⟩
      choose vf hvf using hv_ex
      let L : List (Fin 7) := List.ofFn vf
      have hLne : L ≠ [] := by simp [L]
      have hLnodup : L.Nodup := by
        rw [List.nodup_ofFn]
        intro a' b' hab
        have heq := (hvf a').trans ((congrArg (fun v => (Sum.inr (Sum.inl (i₀, v)) : HybridVert ℓ a b)) hab).trans (hvf b').symm)
        exact Fin.ext (hshift_inj a'.val b'.val (by omega) (by omega) (e.injective heq))
      have hLmem : ∀ v : Fin 7, v ∈ L := fun v => by
        obtain ⟨t, ht_lt, ht_eq⟩ := hshift_surj (e.symm (.inr (.inl (i₀, v))))
        have ht_e : e (shift t) = .inr (.inl (i₀, v)) := by rw [ht_eq, e.apply_symm_apply]
        have ht_le : t ≤ d := by
          by_contra hgt
          have hv0 : v ≠ 0 := fun h => by
            have := hshift_inj t 0 ht_lt (by omega) (e.injective (ht_e.trans (by rw [h, ← hk0_eq]; congr 1; apply Fin.ext; simp [shift, Nat.mod_eq_of_lt k₀.isLt])))
            omega
          have hv1 : v ≠ 1 := fun h => by
            have := hshift_inj t d ht_lt hd_lt (e.injective (ht_e.trans (by rw [h, ← hk1_eq, hd_eq])))
            omega
          exact hno_hi t (by omega) ht_lt ⟨v, hv0, hv1, ht_e⟩
        have hveq : vf ⟨t, by omega⟩ = v := by
          have := (hvf ⟨t, by omega⟩).symm.trans ht_e; simpa using this
        exact List.mem_ofFn.mpr ⟨⟨t, by omega⟩, hveq⟩
      have hLchain : L.IsChain bbvGadgetM.Adj := by
        refine List.isChain_iff_getElem.mpr fun k hk => ?_
        simp only [L, List.length_ofFn] at hk
        simp only [L, List.getElem_ofFn]
        have hadj := hshift_adj k
        rw [hvf ⟨k, by omega⟩, hvf ⟨k + 1, hk⟩] at hadj
        simpa [G, HybridGraph, hybridAdj] using hadj
      have hLhead : L.head hLne = 0 := by
        have h0 : L.head hLne = vf ⟨0, by omega⟩ := by
          rw [List.head_eq_getElem_zero]; simp [L]
        rw [h0]
        have hk0' : e (shift 0) = .inr (.inl (i₀, 0)) := by rw [hshift0, hk0_eq]
        have := (hvf ⟨0, by omega⟩).symm.trans hk0'
        simpa using this
      have hLlast : L.getLast hLne = 1 := by
        have hl : L.getLast hLne = vf ⟨d, by omega⟩ := by
          rw [List.getLast_eq_getElem]; simp only [L, List.length_ofFn, List.getElem_ofFn]; rfl
        rw [hl]
        have hk1' : e (shift d) = .inr (.inl (i₀, 1)) := by rw [hd_eq, hk1_eq]
        have := (hvf ⟨d, by omega⟩).symm.trans hk1'
        simpa using this
      exact hasHamPathBetween_of_list L hLne hLhead hLlast hLnodup hLmem hLchain
    · -- Symmetrically, apex is in `(0, d)`, so ALL 5 interior vertices lie in `(d, N)` (`[0, N-1, ..., d]` reversed from `0` to `1`!)!
      have htA_lo : 0 < tA ∧ tA < d := ⟨by omega, by omega⟩
      have hno_lo : ∀ t : ℕ, 0 < t → t < d → ¬∃ v : Fin 7, v ≠ 0 ∧ v ≠ 1 ∧ e (shift t) = .inr (.inl (i₀, v)) := by
        intro t ht1 ht2 hex
        obtain ⟨_, _, _, heA⟩ := hint_spread_lo t ht1 ht2 hex tA htA_lo.1 htA_lo.2
        rw [htA_e] at heA; cases heA
      have hhi_all : ∀ s : ℕ, d < s → s < N → ∃ v : Fin 7, v ≠ 0 ∧ v ≠ 1 ∧ e (shift s) = .inr (.inl (i₀, v)) := by
        obtain ⟨t2, ht2_lt, ht2_eq⟩ := hshift_surj (e.symm (.inr (.inl (i₀, 2))))
        have ht2_e : e (shift t2) = .inr (.inl (i₀, 2)) := by rw [ht2_eq, e.apply_symm_apply]
        have ht2_ne0 : t2 ≠ 0 := fun h => by
          have : e (shift 0) = .inr (.inl (i₀, 0)) := by rw [hshift0]; exact hk0_eq
          rw [← h, ht2_e] at this; simp at this
        have ht2_ned : t2 ≠ d := fun h => by rw [h, hd_eq, hk1_eq] at ht2_e; simp at ht2_e
        have ht2_hi : d < t2 := by
          by_contra hle; exact hno_lo t2 (by omega) (by omega) ⟨2, by decide, by decide, ht2_e⟩
        exact hint_spread_hi t2 ht2_hi ht2_lt ⟨2, by decide, by decide, ht2_e⟩
      let m := N - d
      have hv_ex : ∀ s : Fin (m + 1), ∃ v : Fin 7, e (shift (d + s.val)) = .inr (.inl (i₀, v)) := fun s => by
        by_cases h0 : s.val = 0
        · exact ⟨1, by rw [h0, Nat.add_zero, hd_eq, hk1_eq]⟩
        · by_cases hm' : s.val = m
          · refine ⟨0, ?_⟩
            have hwrap : shift (d + m) = k₀ := by
              apply Fin.ext; dsimp only [shift, m]
              rw [show d + (N - d) = N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt k₀.isLt]
            rw [hm', hwrap, hk0_eq]
          · obtain ⟨v, _, _, hv⟩ := hhi_all (d + s.val) (by omega) (by omega); exact ⟨v, hv⟩
      choose vf hvf using hv_ex
      let L : List (Fin 7) := (List.ofFn vf).reverse
      have hLne : L ≠ [] := by simp [L]
      have hLnodup : L.Nodup := by
        rw [List.nodup_reverse, List.nodup_ofFn]
        intro a' b' hab
        have heq := (hvf a').trans ((congrArg (fun v => (Sum.inr (Sum.inl (i₀, v)) : HybridVert ℓ a b)) hab).trans (hvf b').symm)
        have hse : shift (d + a'.val) = shift (d + b'.val) := e.injective heq
        by_cases ha_m : a'.val = m <;> by_cases hb_m : b'.val = m
        · exact Fin.ext (ha_m.trans hb_m.symm)
        · have h0 : shift (d + a'.val) = shift 0 := by
            apply Fin.ext; dsimp only [shift]; rw [ha_m, show d + m = N by omega, Nat.add_mod_right]; simp
          have := hshift_inj 0 (d + b'.val) (by omega) (by omega) (h0.symm.trans hse)
          omega
        · have h0 : shift (d + b'.val) = shift 0 := by
            apply Fin.ext; dsimp only [shift]; rw [hb_m, show d + m = N by omega, Nat.add_mod_right]; simp
          have := hshift_inj (d + a'.val) 0 (by omega) (by omega) (hse.trans h0)
          omega
        · have := hshift_inj (d + a'.val) (d + b'.val) (by omega) (by omega) hse
          exact Fin.ext (by omega)
      have hLmem : ∀ v : Fin 7, v ∈ L := fun v => by
        rw [List.mem_reverse]
        obtain ⟨t, ht_lt, ht_eq⟩ := hshift_surj (e.symm (.inr (.inl (i₀, v))))
        have ht_e : e (shift t) = .inr (.inl (i₀, v)) := by rw [ht_eq, e.apply_symm_apply]
        by_cases ht0 : t = 0
        · have hv0 : v = 0 := by
            have : e (shift 0) = .inr (.inl (i₀, 0)) := by rw [hshift0]; exact hk0_eq
            rw [ht0, this] at ht_e; simpa using ht_e.symm
          have hfm : vf ⟨m, by omega⟩ = 0 := by
            have hwrap : shift (d + m) = k₀ := by
              apply Fin.ext; dsimp only [shift, m]
              rw [show d + (N - d) = N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt k₀.isLt]
            have := hvf ⟨m, by omega⟩; rw [hwrap, hk0_eq] at this; simpa using this.symm
          exact List.mem_ofFn.mpr ⟨⟨m, by omega⟩, hfm.trans hv0.symm⟩
        · have htd : d ≤ t := by
            by_contra hlt
            have hv0 : v ≠ 0 := fun h => by
              have := hshift_inj t 0 ht_lt (by omega) (e.injective (ht_e.trans (by rw [h, ← hk0_eq]; congr 1; apply Fin.ext; simp [shift, Nat.mod_eq_of_lt k₀.isLt])))
              omega
            have hv1 : v ≠ 1 := fun h => by
              have := hshift_inj t d ht_lt hd_lt (e.injective (ht_e.trans (by rw [h, ← hk1_eq, hd_eq])))
              omega
            exact hno_lo t (by omega) (by omega) ⟨v, hv0, hv1, ht_e⟩
          have hveq : vf ⟨t - d, by omega⟩ = v := by
            have h1 : d + (t - d) = t := by omega
            have := hvf ⟨t - d, by omega⟩; rw [h1, ht_e] at this; simpa using this.symm
          exact List.mem_ofFn.mpr ⟨⟨t - d, by omega⟩, hveq⟩
      have hLchain : L.IsChain bbvGadgetM.Adj := by
        rw [List.isChain_reverse]
        have hch : (List.ofFn vf).IsChain bbvGadgetM.Adj := by
          refine List.isChain_iff_getElem.mpr fun k hk => ?_
          simp only [List.length_ofFn] at hk
          simp only [List.getElem_ofFn]
          have hadj := hshift_adj (d + k)
          rw [show d + k + 1 = d + (k + 1) by omega, hvf ⟨k, by omega⟩, hvf ⟨k + 1, hk⟩] at hadj
          simpa [G, HybridGraph, hybridAdj] using hadj
        exact hch.imp fun _ _ h => h.symm
      have hLhead : L.head hLne = 0 := by
        rw [List.head_reverse]
        have hl : (List.ofFn vf).getLast (by simp) = vf ⟨m, by omega⟩ := by
          rw [List.getLast_eq_getElem]; simp only [List.length_ofFn, List.getElem_ofFn]; rfl
        rw [hl]
        have hwrap : shift (d + m) = k₀ := by
          apply Fin.ext; dsimp only [shift, m]
          rw [show d + (N - d) = N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt k₀.isLt]
        have := hvf ⟨m, by omega⟩; rw [hwrap, hk0_eq] at this; simpa using this.symm
      have hLlast : L.getLast hLne = 1 := by
        rw [List.getLast_reverse]
        have h0 : (List.ofFn vf).head (by simp) = vf ⟨0, by omega⟩ := by
          rw [List.head_eq_getElem_zero]; simp
        rw [h0]
        have := hvf ⟨0, by omega⟩; simp only [Nat.add_zero, hd_eq, hk1_eq] at this; simpa using this.symm
      exact hasHamPathBetween_of_list L hLne hLhead hLlast hLnodup hLmem hLchain
  · -- Case 1: `c₀ = .inr j₀` (edge-copy `{p_{j₀}, i_{j₀}}`): `i_{j₀}` has only 1 neighbor outside `K`!
    let k := e.symm (.inr (.inr (j₀, 1)))
    have hek : e k = .inr (.inr (j₀, 1)) := e.apply_symm_apply _
    have hcopy : copyOf (e k) = some (.inr j₀) := by simp [hek, copyOf]
    obtain ⟨hnA, hpA⟩ := hno_apex_nb k hcopy
    have hnext := he k
    have hprev := (he (cycPrev k)).symm
    rw [cycNext_cycPrev k] at hprev
    rw [hek] at hnext hprev
    have hnext_eq : e (cycNext k) = .inr (.inr (j₀, 0)) := by
      rcases h : e (cycNext k) with t | ⟨j, w⟩ | ⟨j, p⟩
      · simp [h] at hnA
      · rw [h] at hnext; simp [G, HybridGraph, hybridAdj] at hnext
      · rw [h] at hnext
        by_cases hij : j₀ = j
        · subst hij; simp only [G, HybridGraph, hybridAdj, ↓reduceIte] at hnext
          fin_cases p
          · rfl
          · exact (hnext rfl).elim
        · simp [G, HybridGraph, hybridAdj, hij] at hnext
    have hprev_eq : e (cycPrev k) = .inr (.inr (j₀, 0)) := by
      rcases h : e (cycPrev k) with t | ⟨j, w⟩ | ⟨j, p⟩
      · simp [h] at hpA
      · rw [h] at hprev; simp [G, HybridGraph, hybridAdj] at hprev
      · rw [h] at hprev
        by_cases hij : j₀ = j
        · subst hij; simp only [G, HybridGraph, hybridAdj, ↓reduceIte] at hprev
          fin_cases p
          · rfl
          · exact (hprev rfl).elim
        · simp [G, HybridGraph, hybridAdj, hij] at hprev
    have hcyc_eq : cycNext k = cycPrev k := e.injective (hnext_eq.trans hprev_eq.symm)
    -- Impossible on a cycle of length `N ≥ 3`!
    have hval := congrArg Fin.val hcyc_eq
    simp only [cycNext, cycPrev] at hval
    have hk_lt := k.isLt
    by_cases hk0 : k.val = 0
    · rw [hk0] at hval
      simp only [Nat.zero_add, Nat.add_sub_cancel_left] at hval
      rw [Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt (by omega : N - 1 < N)] at hval
      omega
    · by_cases hkl : k.val = N - 1
      · rw [hkl] at hval
        have h1 : N - 1 + 1 = N := by omega
        have h2 : N - 1 + N - 1 = (N - 2) + N := by omega
        rw [h1, Nat.mod_self, h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : N - 2 < N)] at hval
        omega
      · have h2 : k.val + N - 1 = (k.val - 1) + N := by omega
        rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < N), h2, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : k.val - 1 < N)] at hval
        omega

/-- **Proposition `prop:hybrid` (`paper_hybrid`)**:
For all `ℓ ≥ 1` and `a, b ≥ 0` with `a + b = 2 ℓ + 1`, `HybridGraph ℓ a b` has order
`ℓ + 7 a + 2 b`, is chordal (has a perfect elimination ordering), is non-Hamiltonian, admits a
tree representation with `2 a + b` leaves, and every tree representation of it has at least
`2 a + b` leaves (exact leafage `2 a + b`). -/
theorem paper_hybrid {ℓ a b : ℕ} (hℓ : 1 ≤ ℓ) (hab : a + b = 2 * ℓ + 1) :
    Fintype.card (HybridVert ℓ a b) = ℓ + 7 * a + 2 * b ∧
    HasPerfectEliminationOrdering (HybridGraph ℓ a b) ∧
    ¬(HybridGraph ℓ a b).IsHamiltonian ∧
    (∃ rep : TreeRep (HybridGraph ℓ a b) (HybridHostTree a b),
      leafCount (HybridHostTree a b) = 2 * a + b) ∧
    (∀ (W : Type) [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
      TreeRep (HybridGraph ℓ a b) T → 2 * a + b ≤ leafCount T) := by
  obtain ⟨rep, hleaf⟩ := hybrid_treeRep (ℓ := ℓ) (a := a) (b := b) (by omega)
  refine ⟨card_hybridVert ℓ a b, rep.hasPerfectEliminationOrdering,
    hybrid_not_isHamiltonian hℓ (by omega), ⟨rep, hleaf⟩, ?_⟩
  intro W _ _ T _ rep'
  exact hybrid_leafage_lower_bound (by omega) rep'

/-- Exact separating-set profile for ANY hybrid graph `HybridGraph ℓ a b`:
every separating set `S` contains the apex clique `K`, and decomposes into `M`-copy cuts `sM`
and edge-copy cuts `sP` with `compAfterDelete ≤ x + y + f`, `x ≤ 2 * a`, `y ≤ b`, `f ≤ 1`,
`3 * x ≤ 2 * sM`, `y ≤ sP`, `(f = 0 → b ≤ sP)`, and `(a = 0 → f = 1 → y < b)`. -/
theorem hybrid_separating_profile {ℓ a b : ℕ} {S : Finset (HybridVert ℓ a b)}
    (hS : IsSeparatingSet (HybridGraph ℓ a b) S) :
    ∃ x y f sM sP : ℕ,
      S.card = ℓ + sM + sP ∧
      x ≤ 2 * a ∧ y ≤ b ∧ f ≤ 1 ∧
      3 * x ≤ 2 * sM ∧ y ≤ sP ∧
      compAfterDelete (HybridGraph ℓ a b) S ≤ x + y + f ∧
      (f = 0 → b ≤ sP) ∧
      (a = 0 → f = 1 → y < b) := by
  classical
  let G := HybridGraph ℓ a b
  let H := G.induce (S : Set (HybridVert ℓ a b))ᶜ
  have hapex_sub : ∀ k : Fin ℓ, (Sum.inl k : HybridVert ℓ a b) ∈ S := by
    intro k; by_contra hkS
    have hconn : H.Connected := by
      have : Nonempty ↑(S : Set (HybridVert ℓ a b))ᶜ := ⟨⟨.inl k, hkS⟩⟩
      refine ⟨fun x y => ?_⟩
      have hxk : H.Reachable x ⟨.inl k, hkS⟩ := by
        by_cases hx : x = ⟨.inl k, hkS⟩
        · rw [hx]
        · refine SimpleGraph.Adj.reachable ?_
          change G.Adj x.1 (.inl k)
          rcases hx1 : x.1 with k' | _ | _
          · exact fun h => hx (Subtype.ext (by rw [hx1, h]))
          · trivial
          · trivial
      have hyk : H.Reachable y ⟨.inl k, hkS⟩ := by
        by_cases hy : y = ⟨.inl k, hkS⟩
        · rw [hy]
        · refine SimpleGraph.Adj.reachable ?_
          change G.Adj y.1 (.inl k)
          rcases hy1 : y.1 with k' | _ | _
          · exact fun h => hy (Subtype.ext (by rw [hy1, h]))
          · trivial
          · trivial
      exact hxk.trans hyk.symm
    have h1 := numComponents_eq_one_of_connected hconn
    unfold IsSeparatingSet compAfterDelete at hS
    change 2 ≤ numComponents H at hS
    omega
  let Sloc (i : Fin a) : Finset (Fin 7) :=
    Finset.univ.filter (fun v : Fin 7 => (Sum.inr (.inl (i, v)) : HybridVert ℓ a b) ∈ S)
  let Sb (j : Fin b) : Finset (Fin 2) :=
    Finset.univ.filter (fun p : Fin 2 => (Sum.inr (.inr (j, p)) : HybridVert ℓ a b) ∈ S)
  have hScard_eq : S.card = ℓ + (∑ i : Fin a, (Sloc i).card) + (∑ j : Fin b, (Sb j).card) := by
    have h1 : S = (Finset.univ.image (Sum.inl : Fin ℓ → HybridVert ℓ a b)) ∪
        (Finset.univ.biUnion (fun i : Fin a => (Sloc i).image (fun v => (Sum.inr (.inl (i, v)) : HybridVert ℓ a b)))) ∪
        (Finset.univ.biUnion (fun j : Fin b => (Sb j).image (fun p => (Sum.inr (.inr (j, p)) : HybridVert ℓ a b)))) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Sloc, Sb, Finset.mem_filter]
      rcases x with k | ⟨i, v⟩ | ⟨j, p⟩
      · simp [hapex_sub k]
      · constructor
        · intro h; left; right; exact ⟨i, v, h, rfl⟩
        · rintro ((⟨_, h⟩ | ⟨i', v', hv', heq⟩) | ⟨_, _, _, h⟩)
          · cases h
          · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩; exact hv'
          · cases h
      · constructor
        · intro h; right; exact ⟨j, p, h, rfl⟩
        · rintro ((⟨_, h⟩ | ⟨_, _, _, h⟩) | ⟨j', p', hp', heq⟩)
          · cases h
          · cases h
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩; exact hp'
    rw [h1, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin,
      Finset.card_biUnion, Finset.card_biUnion]
    · congr 1
      · congr 1
        exact Finset.sum_congr rfl fun i _ =>
          Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)
      · exact Finset.sum_congr rfl fun j _ =>
          Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)
    · intro j₁ _ j₂ _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro z h1' h2'
      rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩
      simp only [Sum.inr.injEq, Prod.mk.injEq] at heq; exact hij heq.1.symm
    · intro i₁ _ i₂ _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro z h1' h2'
      rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at heq; exact hij heq.1.symm
    · rw [Finset.disjoint_left]; intro z h1' h2'
      rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp h2' with ⟨_, _, hi⟩
      rcases Finset.mem_image.mp hi with ⟨_, _, heq⟩; cases heq
    · rw [Finset.disjoint_left]; intro z h1' h2'
      rcases Finset.mem_biUnion.mp h2' with ⟨_, _, hj⟩
      rcases Finset.mem_image.mp hj with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp h1' with ha | hb
      · rcases Finset.mem_image.mp ha with ⟨_, _, heq⟩; cases heq
      · rcases Finset.mem_biUnion.mp hb with ⟨_, _, hi⟩
        rcases Finset.mem_image.mp hi with ⟨_, _, heq⟩; cases heq
  let Hi (i : Fin a) := bbvGadgetM.induce (Sloc i : Set (Fin 7))ᶜ
  let goodC (i : Fin a) : Finset (Hi i).ConnectedComponent :=
    Finset.univ.filter (fun comp => ∀ x : ↑(Sloc i : Set (Fin 7))ᶜ, x ∈ comp → x.1 ≠ 0 ∧ x.1 ≠ 1)
  have hgoodC_card : ∀ i : Fin a, (goodC i).card = omegaPrime bbvGadgetM 0 1 (Sloc i) := fun i => by
    unfold omegaPrime; rw [Nat.card_eq_fintype_card]; symm
    convert Fintype.card_ofFinset
      (p := {comp : (Hi i).ConnectedComponent | ∀ x : ↑(Sloc i : Set (Fin 7))ᶜ, x ∈ comp → x.1 ≠ 0 ∧ x.1 ≠ 1})
      (goodC i) (by intro comp; simp [goodC])
  let connVerts : Finset ↑(S : Set (HybridVert ℓ a b))ᶜ :=
    Finset.univ.filter (fun x => isHybridPort x.1 = true)
  let repComp (i : Fin a) (comp : (Hi i).ConnectedComponent) : ↑(S : Set (HybridVert ℓ a b))ᶜ :=
    let v := comp.nonempty_supp.some
    ⟨.inr (.inl (i, v.1)), fun hS' => v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)⟩
  let T_M : Finset ↑(S : Set (HybridVert ℓ a b))ᶜ :=
    Finset.univ.biUnion (fun i : Fin a => (goodC i).image (repComp i))
  let T_b : Finset ↑(S : Set (HybridVert ℓ a b))ᶜ :=
    Finset.univ.biUnion fun j : Fin b =>
      if h : (0 : Fin 2) ∈ Sb j ∧ (1 : Fin 2) ∉ Sb j then
        {⟨.inr (.inr (j, 1)), fun hS' => h.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)⟩}
      else ∅
  let T_cov : Finset ↑(S : Set (HybridVert ℓ a b))ᶜ :=
    (if hconn : connVerts.Nonempty then insert hconn.choose T_M else T_M) ∪ T_b
  let x := ∑ i : Fin a, omegaPrime bbvGadgetM 0 1 (Sloc i)
  let y := ∑ j : Fin b, if (0 : Fin 2) ∈ Sb j ∧ (1 : Fin 2) ∉ Sb j then 1 else 0
  let f := if connVerts.Nonempty then 1 else 0
  have hTb_card : T_b.card ≤ y := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs <;> simp
  have hTcov_card : T_cov.card ≤ x + y + f := by
    have hTM : T_M.card ≤ x :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => by rw [← hgoodC_card i]; exact Finset.card_image_le)
    have hu := Finset.card_union_le (if hconn : connVerts.Nonempty then insert hconn.choose T_M else T_M) T_b
    dsimp only [T_cov, f]
    by_cases hc : connVerts.Nonempty
    · simp only [hc, ↓reduceIte, ↓reduceDIte] at hu ⊢
      have := Finset.card_insert_le hc.choose T_M
      omega
    · simp only [hc, ↓reduceIte, ↓reduceDIte] at hu ⊢
      omega
  have hport_adj : ∀ u v : ↑(S : Set (HybridVert ℓ a b))ᶜ, u ≠ v →
      isHybridPort u.1 = true → isHybridPort v.1 = true → H.Adj u v := by
    intro u v huv hu hv
    change G.Adj u.1 v.1
    have hne : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
    rcases ha' : u.1 with _ | ⟨i₁, u₁⟩ | ⟨j₁, p₁⟩ <;> rcases hb' : v.1 with _ | ⟨i₂, u₂⟩ | ⟨j₂, p₂⟩
    · simp [isHybridPort, ha'] at hu
    · simp [isHybridPort, ha'] at hu
    · simp [isHybridPort, ha'] at hu
    · simp [isHybridPort, hb'] at hv
    · simp only [isHybridPort, ha', Bool.or_eq_true, beq_iff_eq] at hu
      simp only [isHybridPort, hb', Bool.or_eq_true, beq_iff_eq] at hv
      simp only [G, HybridGraph, hybridAdj]
      split_ifs with hij
      · subst hij
        have hu12 : u₁ ≠ u₂ := fun h => hne (by rw [ha', hb', h])
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all <;> decide
      · exact ⟨hu, hv⟩
    · simp only [isHybridPort, ha', Bool.or_eq_true, beq_iff_eq] at hu
      simp only [isHybridPort, hb', beq_iff_eq] at hv
      exact ⟨hu, hv⟩
    · simp [isHybridPort, hb'] at hv
    · simp only [isHybridPort, ha', beq_iff_eq] at hu
      simp only [isHybridPort, hb', Bool.or_eq_true, beq_iff_eq] at hv
      exact ⟨hu, hv⟩
    · simp only [isHybridPort, ha', beq_iff_eq] at hu
      simp only [isHybridPort, hb', beq_iff_eq] at hv
      simp only [G, HybridGraph, hybridAdj]
      split_ifs with hij
      · subst hij; exact (hne (by rw [ha', hb', hu, hv])).elim
      · exact ⟨hu, hv⟩
  have hTcov_cover : ∀ u : ↑(S : Set (HybridVert ℓ a b))ᶜ, ∃ t ∈ T_cov, H.Reachable u t := by
    intro u
    rcases hx : u.1 with k | ⟨i, v⟩ | ⟨j, p⟩
    · exact (u.2 (hx ▸ hapex_sub k)).elim
    · have hv_not : v ∉ Sloc i := fun hvS => u.2 (hx ▸ (Finset.mem_filter.mp hvS).2)
      let comp := (Hi i).connectedComponentMk ⟨v, hv_not⟩
      have hlift_reach : ∀ a' b' : ↑(Sloc i : Set (Fin 7))ᶜ, (Hi i).Reachable a' b' →
          H.Reachable
            ⟨.inr (.inl (i, a'.1)), fun hS' => a'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)⟩
            ⟨.inr (.inl (i, b'.1)), fun hS' => b'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)⟩ := by
        intro a' b' ⟨w⟩; induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hadj _ ih =>
          refine (SimpleGraph.Adj.reachable ?_).trans ih
          change G.Adj (.inr (.inl (i, _))) (.inr (.inl (i, _)))
          simp [G, HybridGraph, hybridAdj]; exact hadj
      by_cases hgood : comp ∈ goodC i
      · refine ⟨repComp i comp, ?_, ?_⟩
        · refine Finset.mem_union_left _ ?_
          have hm : repComp i comp ∈ T_M :=
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨comp, hgood, rfl⟩⟩
          split_ifs; exact Finset.mem_insert_of_mem hm; exact hm
        · have hrl : (Hi i).Reachable ⟨v, hv_not⟩ comp.nonempty_supp.some :=
            SimpleGraph.ConnectedComponent.exact comp.nonempty_supp.some_mem.symm
          rw [show u = ⟨.inr (.inl (i, v)), fun hS' => hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)⟩ from Subtype.ext hx]
          exact hlift_reach _ _ hrl
      · simp only [goodC, Finset.mem_filter, Finset.mem_univ, true_and] at hgood
        push Not at hgood; obtain ⟨w, hw_comp, hw01⟩ := hgood
        have hw01' : w.1 = 0 ∨ w.1 = 1 := by by_cases h0 : w.1 = 0; exact Or.inl h0; exact Or.inr (hw01 h0)
        let wH : ↑(S : Set (HybridVert ℓ a b))ᶜ :=
          ⟨.inr (.inl (i, w.1)), fun hS' => w.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)⟩
        have hwH_p : isHybridPort wH.1 = true := by
          simp only [wH, isHybridPort, Bool.or_eq_true, beq_iff_eq]; exact hw01'
        have hconn_ne : connVerts.Nonempty := ⟨wH, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwH_p⟩⟩
        refine ⟨hconn_ne.choose, Finset.mem_union_left _ (by simp [hconn_ne]), ?_⟩
        have hr1 : H.Reachable u wH := by
          rw [show u = ⟨.inr (.inl (i, v)), fun hS' => hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)⟩ from Subtype.ext hx]
          exact hlift_reach _ _ (SimpleGraph.ConnectedComponent.exact hw_comp.symm)
        have hr2 : H.Reachable wH hconn_ne.choose := by
          by_cases heq : wH = hconn_ne.choose
          · rw [heq]
          · exact (hport_adj wH hconn_ne.choose heq hwH_p (Finset.mem_filter.mp hconn_ne.choose_spec).2).reachable
        exact hr1.trans hr2
    · have hp_not : p ∉ Sb j := fun hpS => u.2 (hx ▸ (Finset.mem_filter.mp hpS).2)
      fin_cases p
      · have hu_p : isHybridPort u.1 = true := by rw [hx]; rfl
        have hconn_ne : connVerts.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_p⟩⟩
        refine ⟨hconn_ne.choose, Finset.mem_union_left _ (by simp [hconn_ne]), ?_⟩
        by_cases heq : u = hconn_ne.choose
        · rw [heq]
        · exact (hport_adj u hconn_ne.choose heq hu_p (Finset.mem_filter.mp hconn_ne.choose_spec).2).reachable
      · by_cases h0S : (0 : Fin 2) ∈ Sb j
        · have hcond : (0 : Fin 2) ∈ Sb j ∧ (1 : Fin 2) ∉ Sb j := ⟨h0S, hp_not⟩
          refine ⟨⟨.inr (.inr (j, 1)), fun hS' => hp_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)⟩,
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp [hcond]⟩), ?_⟩
          rw [show u = ⟨.inr (.inr (j, 1)), fun hS' => hp_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)⟩ from Subtype.ext hx]
        · let p0 : ↑(S : Set (HybridVert ℓ a b))ᶜ :=
            ⟨.inr (.inr (j, 0)), fun hS' => h0S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)⟩
          have hp0_p : isHybridPort p0.1 = true := rfl
          have hconn_ne : connVerts.Nonempty := ⟨p0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0_p⟩⟩
          refine ⟨hconn_ne.choose, Finset.mem_union_left _ (by simp [hconn_ne]), ?_⟩
          have hr1 : H.Reachable u p0 := SimpleGraph.Adj.reachable (by
            change G.Adj u.1 p0.1; rw [hx]; simp [G, HybridGraph, hybridAdj, p0])
          have hr2 : H.Reachable p0 hconn_ne.choose := by
            by_cases heq : p0 = hconn_ne.choose
            · rw [heq]
            · exact (hport_adj p0 hconn_ne.choose heq hp0_p (Finset.mem_filter.mp hconn_ne.choose_spec).2).reachable
          exact hr1.trans hr2
  have hcomp_le : compAfterDelete G S ≤ x + y + f :=
    (numComponents_le_card_of_cover T_cov hTcov_cover).trans hTcov_card
  have hx_le : x ≤ 2 * a := by
    calc x ≤ ∑ _i : Fin a, 2 := Finset.sum_le_sum fun i _ => (bbvGadgetM_cut_profile (Sloc i)).1
      _ = 2 * a := by simp [mul_comm]
  have hy_le : y ≤ b := by
    calc y ≤ ∑ _j : Fin b, 1 := Finset.sum_le_sum fun j _ => by split_ifs <;> omega
      _ = b := by simp
  have hf_le : f ≤ 1 := by dsimp only [f]; split_ifs <;> omega
  have h3x : 3 * x ≤ 2 * ∑ i : Fin a, (Sloc i).card := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (bbvGadgetM_cut_profile (Sloc i)).2
  have hyP : y ≤ ∑ j : Fin b, (Sb j).card := by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h
    · exact Finset.card_pos.mpr ⟨0, h.1⟩
    · exact Nat.zero_le _
  have hf0 : f = 0 → b ≤ ∑ j : Fin b, (Sb j).card := by
    intro hfzero
    have hnotconn : ¬connVerts.Nonempty := by dsimp only [f] at hfzero; split_ifs at hfzero <;> omega
    have hj1 : ∀ j : Fin b, 1 ≤ (Sb j).card := fun j => by
      have h0in : (0 : Fin 2) ∈ Sb j := by
        by_contra h0not
        have hnotS : (Sum.inr (.inr (j, 0)) : HybridVert ℓ a b) ∉ S := fun hS' =>
          h0not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)
        exact hnotconn ⟨⟨.inr (.inr (j, 0)), hnotS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      exact Finset.card_pos.mpr ⟨0, h0in⟩
    calc b = ∑ _j : Fin b, 1 := by simp
      _ ≤ ∑ j : Fin b, (Sb j).card := Finset.sum_le_sum fun j _ => hj1 j
  have ha0 : a = 0 → f = 1 → y < b := by
    intro ha hf1
    have hconn : connVerts.Nonempty := by dsimp only [f] at hf1; split_ifs at hf1 <;> omega
    obtain ⟨u, hu⟩ := hconn
    have hu_p : isHybridPort u.1 = true := (Finset.mem_filter.mp hu).2
    rcases hu1 : u.1 with _ | ⟨i, _⟩ | ⟨j₀, p₀⟩
    · simp [isHybridPort, hu1] at hu_p
    · exact absurd i.isLt (by omega)
    · simp only [isHybridPort, hu1, beq_iff_eq] at hu_p
      subst hu_p
      have h0not : (0 : Fin 2) ∉ Sb j₀ := fun h0 => u.2 (hu1 ▸ (Finset.mem_filter.mp h0).2)
      have hj0_zero : (if (0 : Fin 2) ∈ Sb j₀ ∧ (1 : Fin 2) ∉ Sb j₀ then 1 else 0) = 0 := by
        simp [h0not]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun j : Fin b => if (0 : Fin 2) ∈ Sb j ∧ (1 : Fin 2) ∉ Sb j then 1 else 0) (Finset.mem_univ j₀)
      have hrest : (∑ j ∈ Finset.univ.erase j₀, if (0 : Fin 2) ∈ Sb j ∧ (1 : Fin 2) ∉ Sb j then 1 else 0) ≤
          (Finset.univ.erase j₀).card := by
        calc _ ≤ ∑ _j ∈ Finset.univ.erase j₀, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
          _ = (Finset.univ.erase j₀).card := by simp
      have hcard_er : (Finset.univ.erase j₀).card + 1 = b := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
        have := j₀.isLt; omega
      dsimp only [y]; omega
  exact ⟨x, y, f, ∑ i : Fin a, (Sloc i).card, ∑ j : Fin b, (Sb j).card,
    hScard_eq, hx_le, hy_le, hf_le, h3x, hyP, hcomp_le, hf0, ha0⟩

private theorem hybrid_isTough_of_arith {ℓ a b : ℕ} {p q : ℕ} (hq : 0 < q)
    (h : ∀ x y f sM sP : ℕ,
      x ≤ 2 * a → y ≤ b → f ≤ 1 → 3 * x ≤ 2 * sM → y ≤ sP →
      (f = 0 → b ≤ sP) → (a = 0 → f = 1 → y < b) →
      2 ≤ x + y + f → p * (x + y + f) ≤ q * (ℓ + sM + sP)) :
    IsTough (HybridGraph ℓ a b) ((p : ℚ) / (q : ℚ)) := by
  intro S hS
  obtain ⟨x, y, f, sM, sP, hScard, hx, hy, hf, h3x, hyP, hcomp, hf0, ha0⟩ :=
    hybrid_separating_profile hS
  have h2 : 2 ≤ x + y + f := le_trans hS hcomp
  have hnat : p * compAfterDelete (HybridGraph ℓ a b) S ≤ q * S.card := by
    have := h x y f sM sP hx hy hf h3x hyP hf0 ha0 h2
    calc p * compAfterDelete (HybridGraph ℓ a b) S
        ≤ p * (x + y + f) := Nat.mul_le_mul_left p hcomp
      _ ≤ q * (ℓ + sM + sP) := this
      _ = q * S.card := by rw [hScard]
  have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have hqnat : (p : ℚ) * (compAfterDelete (HybridGraph ℓ a b) S : ℚ) ≤ (q : ℚ) * (S.card : ℚ) := by
    exact_mod_cast hnat
  rw [div_mul_eq_mul_div, div_le_iff₀ hqpos]
  linarith

/-- Parameterized separating cut on `HybridGraph ℓ a b`: for any `k ≤ a` and `y ≤ b` with
`1 ≤ 2 * k + y` and `(0 < a ∨ y < b)`, deleting `K`, `{1, 2, 4}` in the first `k` copies of `M`,
and `{0}` in the first `y` copies of `P` leaves `≥ 2 * k + y + 1` components with `ℓ + 3 * k + y`
deleted vertices, yielding `t ≤ (ℓ + 3 * k + y) / (2 * k + y + 1)` for every `t`-tough `H(ℓ, a, b)`. -/
theorem hybrid_cut_bound {ℓ a b k y : ℕ} (hk : k ≤ a) (hy : y ≤ b)
    (hsep : 1 ≤ 2 * k + y) (hport : 0 < a ∨ y < b) :
    ∀ t : ℚ, IsTough (HybridGraph ℓ a b) t →
      t ≤ ((ℓ + 3 * k + y : ℕ) : ℚ) / ((2 * k + y + 1 : ℕ) : ℚ) := by
  classical
  intro t ht
  let G := HybridGraph ℓ a b
  let Ik : Finset (Fin a) := Finset.univ.filter fun i : Fin a => i.val < k
  let Iy : Finset (Fin b) := Finset.univ.filter fun j : Fin b => j.val < y
  have hIk_card : Ik.card = k := by
    have hbij : Ik.card = (Finset.univ : Finset (Fin k)).card :=
      Finset.card_bij
        (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
        (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
    simpa using hbij
  have hIy_card : Iy.card = y := by
    have hbij : Iy.card = (Finset.univ : Finset (Fin y)).card :=
      Finset.card_bij
        (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin y → ℕ) h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    simpa using hbij
  let S : Finset (HybridVert ℓ a b) :=
    (Finset.univ.image (Sum.inl : Fin ℓ → HybridVert ℓ a b)) ∪
    (Ik.biUnion (fun i : Fin a =>
      ({(1 : Fin 7), 2, 4} : Finset (Fin 7)).image (fun v => (Sum.inr (.inl (i, v)) : HybridVert ℓ a b)))) ∪
    (Iy.image (fun j : Fin b => (Sum.inr (.inr (j, 0)) : HybridVert ℓ a b)))
  have hS_card : S.card = ℓ + 3 * k + y := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin,
      Finset.card_biUnion, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), hIy_card]
    · have h3 : ∀ i : Fin a,
          (({(1 : Fin 7), 2, 4} : Finset (Fin 7)).image
            (fun v => (Sum.inr (.inl (i, v)) : HybridVert ℓ a b))).card = 3 := fun i => by
        rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
          Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
      rw [Finset.sum_congr rfl (fun i _ => h3 i), Finset.sum_const, smul_eq_mul, hIk_card]; ring
    · intro i₁ _ i₂ _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro z h1' h2'
      rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at heq; exact hij heq.1.symm
    · rw [Finset.disjoint_left]; intro z h1' h2'
      rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp h2' with ⟨_, _, hi⟩
      rcases Finset.mem_image.mp hi with ⟨_, _, heq⟩; cases heq
    · rw [Finset.disjoint_left]; intro z h1' h2'
      rcases Finset.mem_image.mp h2' with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp h1' with ha | hb
      · rcases Finset.mem_image.mp ha with ⟨_, _, heq⟩; cases heq
      · rcases Finset.mem_biUnion.mp hb with ⟨_, _, hi⟩
        rcases Finset.mem_image.mp hi with ⟨_, _, heq⟩; cases heq
  have hmem_K : ∀ r : Fin ℓ, (Sum.inl r : HybridVert ℓ a b) ∈ S := fun r =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
  have hmem_M : ∀ (i : Fin a) (v : Fin 7), i.val < k → v ∈ ({1, 2, 4} : Finset (Fin 7)) →
      (Sum.inr (.inl (i, v)) : HybridVert ℓ a b) ∈ S := fun i v hik hv =>
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩,
        Finset.mem_image_of_mem _ hv⟩))
  have hmem_P : ∀ j : Fin b, j.val < y → (Sum.inr (.inr (j, 0)) : HybridVert ℓ a b) ∈ S := fun j hjy =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjy⟩))
  let lbl : ↑(S : Set (HybridVert ℓ a b))ᶜ → Fin (2 * k + y + 1) := fun x =>
    match x.1 with
    | .inl _ => ⟨0, by omega⟩
    | .inr (.inl (i, v)) =>
        if hik : i.val < k then
          if v = 0 then ⟨0, by omega⟩
          else if v = 5 then ⟨1 + i.val, by omega⟩
          else ⟨1 + k + i.val, by omega⟩
        else ⟨0, by omega⟩
    | .inr (.inr (j, _)) =>
        if hjy : j.val < y then ⟨1 + 2 * k + j.val, by omega⟩ else ⟨0, by omega⟩
  have hlbl_adj : ∀ u v : ↑(S : Set (HybridVert ℓ a b))ᶜ,
      (G.induce (S : Set (HybridVert ℓ a b))ᶜ).Adj u v → lbl u = lbl v := by
    intro u v hab
    have hu_not : u.1 ∉ S := u.2
    have hv_not : v.1 ∉ S := v.2
    change G.Adj u.1 v.1 at hab
    rcases ha : u.1 with k₁ | ⟨i₁, u₁⟩ | ⟨j₁, p₁⟩ <;> rcases hb : v.1 with k₂ | ⟨i₂, u₂⟩ | ⟨j₂, p₂⟩
    · exact (hu_not (ha ▸ hmem_K k₁)).elim
    · exact (hu_not (ha ▸ hmem_K k₁)).elim
    · exact (hu_not (ha ▸ hmem_K k₁)).elim
    · exact (hv_not (hb ▸ hmem_K k₂)).elim
    · rw [ha, hb] at hab
      dsimp only [lbl]; rw [ha, hb]
      by_cases hij : i₁ = i₂
      · subst hij; simp only [G, HybridGraph, hybridAdj, ↓reduceIte] at hab
        by_cases hik : i₁.val < k
        · simp only [hik, ↓reduceDIte]
          have hu1_ok : u₁ = 0 ∨ u₁ = 3 ∨ u₁ = 5 ∨ u₁ = 6 := by
            fin_cases u₁ <;> [exact Or.inl rfl; exact (hu_not (ha ▸ hmem_M i₁ 1 hik (by simp))).elim;
              exact (hu_not (ha ▸ hmem_M i₁ 2 hik (by simp))).elim; exact Or.inr (Or.inl rfl);
              exact (hu_not (ha ▸ hmem_M i₁ 4 hik (by simp))).elim; exact Or.inr (Or.inr (Or.inl rfl));
              exact Or.inr (Or.inr (Or.inr rfl))]
          have hu2_ok : u₂ = 0 ∨ u₂ = 3 ∨ u₂ = 5 ∨ u₂ = 6 := by
            fin_cases u₂ <;> [exact Or.inl rfl; exact (hv_not (hb ▸ hmem_M i₁ 1 hik (by simp))).elim;
              exact (hv_not (hb ▸ hmem_M i₁ 2 hik (by simp))).elim; exact Or.inr (Or.inl rfl);
              exact (hv_not (hb ▸ hmem_M i₁ 4 hik (by simp))).elim; exact Or.inr (Or.inr (Or.inl rfl));
              exact Or.inr (Or.inr (Or.inr rfl))]
          have hM_rem : ∀ w₁ w₂ : Fin 7, (w₁ = 0 ∨ w₁ = 3 ∨ w₁ = 5 ∨ w₁ = 6) →
              (w₂ = 0 ∨ w₂ = 3 ∨ w₂ = 5 ∨ w₂ = 6) → bbvGadgetM.Adj w₁ w₂ →
              (w₁ = 3 ∧ w₂ = 6) ∨ (w₁ = 6 ∧ w₂ = 3) := by decide
          rcases hM_rem u₁ u₂ hu1_ok hu2_ok hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        · simp [hik]
      · simp only [G, HybridGraph, hybridAdj, hij, ↓reduceIte] at hab
        have h1z : (if hik : i₁.val < k then
            if u₁ = 0 then (⟨0, by omega⟩ : Fin (2 * k + y + 1))
            else if u₁ = 5 then ⟨1 + i₁.val, by omega⟩ else ⟨1 + k + i₁.val, by omega⟩
            else ⟨0, by omega⟩) = ⟨0, by omega⟩ := by
          split_ifs with hik hu0
          · rfl
          · rcases hab.1 with h0 | h1
            · exact (hu0 h0).elim
            · exact (hu_not (ha ▸ hmem_M i₁ u₁ hik (by simp [h1]))).elim
          · rcases hab.1 with h0 | h1
            · exact (hu0 h0).elim
            · exact (hu_not (ha ▸ hmem_M i₁ u₁ hik (by simp [h1]))).elim
          · rfl
        have h2z : (if hik : i₂.val < k then
            if u₂ = 0 then (⟨0, by omega⟩ : Fin (2 * k + y + 1))
            else if u₂ = 5 then ⟨1 + i₂.val, by omega⟩ else ⟨1 + k + i₂.val, by omega⟩
            else ⟨0, by omega⟩) = ⟨0, by omega⟩ := by
          split_ifs with hik hu0
          · rfl
          · rcases hab.2 with h0 | h1
            · exact (hu0 h0).elim
            · exact (hv_not (hb ▸ hmem_M i₂ u₂ hik (by simp [h1]))).elim
          · rcases hab.2 with h0 | h1
            · exact (hu0 h0).elim
            · exact (hv_not (hb ▸ hmem_M i₂ u₂ hik (by simp [h1]))).elim
          · rfl
        exact h1z.trans h2z.symm
    · rw [ha, hb] at hab; rcases hab with ⟨hu1, rfl⟩
      have hj2 : ¬j₂.val < y := fun hlt => hv_not (hb ▸ hmem_P j₂ hlt)
      dsimp only [lbl]; rw [ha, hb]; dsimp only; rw [dif_neg hj2]
      split_ifs with hik hu0
      · rfl
      · rcases hu1 with h0 | h1
        · exact (hu0 h0).elim
        · exact (hu_not (ha ▸ hmem_M i₁ u₁ hik (by dsimp only at h1; simp [h1]))).elim
      · rcases hu1 with h0 | h1
        · exact (hu0 h0).elim
        · exact (hu_not (ha ▸ hmem_M i₁ u₁ hik (by dsimp only at h1; simp [h1]))).elim
      · rfl
    · exact (hv_not (hb ▸ hmem_K k₂)).elim
    · rw [ha, hb] at hab; rcases hab with ⟨rfl, hu2⟩
      have hj1 : ¬j₁.val < y := fun hlt => hu_not (ha ▸ hmem_P j₁ hlt)
      dsimp only [lbl]; rw [ha, hb]; dsimp only; rw [dif_neg hj1]
      split_ifs with hik hu0
      · rfl
      · rcases hu2 with h0 | h1
        · exact (hu0 h0).elim
        · exact (hv_not (hb ▸ hmem_M i₂ u₂ hik (by dsimp only at h1; simp [h1]))).elim
      · rcases hu2 with h0 | h1
        · exact (hu0 h0).elim
        · exact (hv_not (hb ▸ hmem_M i₂ u₂ hik (by dsimp only at h1; simp [h1]))).elim
      · rfl
    · rw [ha, hb] at hab
      dsimp only [lbl]; rw [ha, hb]
      by_cases hij : j₁ = j₂
      · subst hij; simp only [G, HybridGraph, hybridAdj, ↓reduceIte] at hab
        have hj1 : ¬j₁.val < y := fun hlt => by
          fin_cases p₁ <;> fin_cases p₂
          · exact hab rfl
          · exact hu_not (ha ▸ hmem_P j₁ hlt)
          · exact hv_not (hb ▸ hmem_P j₁ hlt)
          · exact hab rfl
        simp [hj1]
      · simp only [G, HybridGraph, hybridAdj, hij, ↓reduceIte] at hab
        rcases hab with ⟨rfl, rfl⟩
        have hj1 : ¬j₁.val < y := fun hlt => hu_not (ha ▸ hmem_P j₁ hlt)
        have hj2 : ¬j₂.val < y := fun hlt => hv_not (hb ▸ hmem_P j₂ hlt)
        simp [hj1, hj2]
  have hnotS : ∀ x : HybridVert ℓ a b,
      (∀ r : Fin ℓ, x ≠ .inl r) →
      (∀ (i : Fin a) (v : Fin 7), i.val < k → v ∈ ({1, 2, 4} : Finset (Fin 7)) → x ≠ .inr (.inl (i, v))) →
      (∀ j : Fin b, j.val < y → x ≠ .inr (.inr (j, 0))) → x ∉ S := by
    intro x h1 h2 h3 hxS
    rcases Finset.mem_union.mp hxS with h12 | h3'
    · rcases Finset.mem_union.mp h12 with h1' | h2'
      · rcases Finset.mem_image.mp h1' with ⟨r, _, rfl⟩; exact h1 r rfl
      · rcases Finset.mem_biUnion.mp h2' with ⟨i, hi, hv⟩
        rcases Finset.mem_image.mp hv with ⟨v, hv', rfl⟩
        exact h2 i v (Finset.mem_filter.mp hi).2 hv' rfl
    · rcases Finset.mem_image.mp h3' with ⟨j, hj, rfl⟩
      exact h3 j (Finset.mem_filter.mp hj).2 rfl
  have hhit : ∀ c ∈ (Finset.univ : Finset (Fin (2 * k + y + 1))),
      ∃ x : ↑(S : Set (HybridVert ℓ a b))ᶜ, lbl x = c := by
    intro c _
    by_cases hc0 : c.val = 0
    · rcases hport with ha_pos | hy_lt
      · let x0 : HybridVert ℓ a b := .inr (.inl (⟨0, ha_pos⟩, 0))
        have hx0 : x0 ∉ S := hnotS x0 (by simp [x0])
          (by intro i v _ hv h; simp [x0] at h; rcases h with ⟨_, rfl⟩; simp at hv) (by simp [x0])
        refine ⟨⟨x0, hx0⟩, Fin.ext ?_⟩
        dsimp only [lbl, x0]
        by_cases h0k : (0 : ℕ) < k <;> simp [h0k, hc0]
      · let x0 : HybridVert ℓ a b := .inr (.inr (⟨y, hy_lt⟩, 0))
        have hx0 : x0 ∉ S := hnotS x0 (by simp [x0]) (by simp [x0])
          (by intro j hj h; simp only [x0, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h; omega)
        refine ⟨⟨x0, hx0⟩, Fin.ext ?_⟩
        dsimp only [lbl, x0]; simp [hc0]
    · by_cases hc1 : c.val < 1 + k
      · let i : Fin a := ⟨c.val - 1, by omega⟩
        let x1 : HybridVert ℓ a b := .inr (.inl (i, 5))
        have hx1 : x1 ∉ S := hnotS x1 (by simp [x1])
          (by intro i' v _ hv h; simp [x1] at h; rcases h with ⟨_, rfl⟩; simp at hv) (by simp [x1])
        refine ⟨⟨x1, hx1⟩, Fin.ext ?_⟩
        dsimp only [lbl, x1]
        have hik : i.val < k := by dsimp only [i]; omega
        rw [dif_pos hik]; simp only [Fin.reduceEq, ↓reduceIte, i]; omega
      · by_cases hc2 : c.val < 1 + 2 * k
        · let i : Fin a := ⟨c.val - 1 - k, by omega⟩
          let x2 : HybridVert ℓ a b := .inr (.inl (i, 3))
          have hx2 : x2 ∉ S := hnotS x2 (by simp [x2])
            (by intro i' v _ hv h; simp [x2] at h; rcases h with ⟨_, rfl⟩; simp at hv) (by simp [x2])
          refine ⟨⟨x2, hx2⟩, Fin.ext ?_⟩
          dsimp only [lbl, x2]
          have hik : i.val < k := by dsimp only [i]; omega
          rw [dif_pos hik]; simp only [Fin.reduceEq, ↓reduceIte, i]; omega
        · let j : Fin b := ⟨c.val - 1 - 2 * k, by omega⟩
          let x3 : HybridVert ℓ a b := .inr (.inr (j, 1))
          have hx3 : x3 ∉ S := hnotS x3 (by simp [x3]) (by simp [x3]) (by simp [x3])
          refine ⟨⟨x3, hx3⟩, Fin.ext ?_⟩
          dsimp only [lbl, x3]
          have hjy : j.val < y := by dsimp only [j]; have := c.isLt; omega
          rw [dif_pos hjy]; dsimp only [j]; omega
  have hcomp_ge : 2 * k + y + 1 ≤ compAfterDelete G S := by
    have := card_le_numComponents_of_adj_eq lbl hlbl_adj Finset.univ hhit
    simpa [compAfterDelete] using this
  have hsepS : IsSeparatingSet G S := by unfold IsSeparatingSet; omega
  have hle := ht S hsepS
  rw [hS_card] at hle
  have hden_pos : (0 : ℚ) < ((2 * k + y + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 2 * k + y + 1)
  have hcg_q : ((2 * k + y + 1 : ℕ) : ℚ) ≤ (compAfterDelete G S : ℚ) := by exact_mod_cast hcomp_ge
  rw [le_div_iff₀ hden_pos]
  by_cases ht0 : 0 ≤ t
  · have hmul : t * ((2 * k + y + 1 : ℕ) : ℚ) ≤ t * (compAfterDelete G S : ℚ) :=
      mul_le_mul_of_nonneg_left hcg_q ht0
    linarith
  · have hneg : t * ((2 * k + y + 1 : ℕ) : ℚ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht0) (le_of_lt hden_pos)
    have hnum : (0 : ℚ) ≤ ((ℓ + 3 * k + y : ℕ) : ℚ) := Nat.cast_nonneg _
    linarith

/-- **Exact toughness `3/2` of `H(2, 4, 1)` (Draft 1, Prop. `prop:hybridtau` highlight)**:
`HybridGraph 2 4 1` is a 32-vertex chordal non-Hamiltonian graph of exact leafage `9` and
exact toughness `3 / 2` (`IsTough (HybridGraph 2 4 1) (3 / 2)` and `∀ t, IsTough → t ≤ 3 / 2`). -/
theorem paper_hybrid_2_4_1 :
    Fintype.card (HybridVert 2 4 1) = 32 ∧
    HasPerfectEliminationOrdering (HybridGraph 2 4 1) ∧
    ¬(HybridGraph 2 4 1).IsHamiltonian ∧
    (∃ rep : TreeRep (HybridGraph 2 4 1) (HybridHostTree 4 1),
      leafCount (HybridHostTree 4 1) = 9) ∧
    (∀ (W : Type) [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
      TreeRep (HybridGraph 2 4 1) T → 9 ≤ leafCount T) ∧
    IsTough (HybridGraph 2 4 1) (3 / 2) ∧
    (∀ t : ℚ, IsTough (HybridGraph 2 4 1) t → t ≤ 3 / 2) := by
  have hbase := paper_hybrid (ℓ := 2) (a := 4) (b := 1) (by omega) (by omega)
  refine ⟨by simpa using hbase.1, hbase.2.1, hbase.2.2.1, by simpa using hbase.2.2.2.1,
    by simpa using hbase.2.2.2.2, ?_, ?_⟩
  · have h := hybrid_isTough_of_arith (ℓ := 2) (a := 4) (b := 1) (p := 3) (q := 2) (by omega)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by omega)
    simpa using h
  · intro t ht
    have h := hybrid_cut_bound (ℓ := 2) (a := 4) (b := 1) (k := 4) (y := 1)
      (by omega) (by omega) (by omega) (Or.inl (by omega)) t ht
    norm_num at h; exact h

/-- Table 1 of Draft 1 (`prop:hybridtau`): winning parameters `(ℓ, a, b)`, order, and exact
maximum toughness `τ` for each leafage `L ∈ {3, ..., 14}`. -/
def hybridTableRow (L : ℕ) : (ℕ × ℕ × ℕ) × ℕ × ℚ :=
  match L with
  | 3 => ((1, 0, 3), 7, 1)
  | 4 => ((1, 1, 2), 12, 1)
  | 5 => ((2, 0, 5), 12, 6 / 5)
  | 6 => ((1, 3, 0), 22, 4 / 3)
  | 7 => ((3, 0, 7), 17, 9 / 7)
  | 8 => ((2, 3, 2), 27, 4 / 3)
  | 9 => ((2, 4, 1), 32, 3 / 2)
  | 10 => ((2, 5, 0), 37, 17 / 11)
  | 11 => ((3, 4, 3), 37, 3 / 2)
  | 12 => ((3, 5, 2), 42, 20 / 13)
  | 13 => ((3, 6, 1), 47, 11 / 7)
  | 14 => ((3, 7, 0), 52, 8 / 5)
  | _ => ((1, 0, 3), 7, 1)

/-- **Proposition `prop:hybridtau` (Complete Table 1 for ALL `3 ≤ L ≤ 14`)**:
For every leafage `3 ≤ L ≤ 14`, letting `((ℓ*, a*, b*), ord*, τ*) := hybridTableRow L`:
1. `H(ℓ*, a*, b*)` has valid parameters `1 ≤ ℓ*`, `a* + b* = 2 * ℓ* + 1`, exact leafage
   `2 * a* + b* = L`, order `ord*`, is chordal and non-Hamiltonian, and has exact toughness `τ*`;
2. Every `H(ℓ, a, b)` with `1 ≤ ℓ`, `a + b = 2 * ℓ + 1`, and `2 * a + b = L` has toughness
   `≤ τ*`, and in fact strictly `< τ*` whenever `(ℓ, a, b) ≠ (ℓ*, a*, b*)` (so `H(ℓ*, a*, b*)`
   is the unique maximizer of toughness in Table 1 for every `3 ≤ L ≤ 14`). -/
theorem paper_hybrid_table_3_to_14 (L : ℕ) (hL3 : 3 ≤ L) (hL14 : L ≤ 14) :
    let row := hybridTableRow L
    let ℓs := row.1.1
    let as := row.1.2.1
    let bs := row.1.2.2
    let ords := row.2.1
    let τs := row.2.2
    (1 ≤ ℓs ∧ as + bs = 2 * ℓs + 1 ∧ 2 * as + bs = L ∧
      Fintype.card (HybridVert ℓs as bs) = ords ∧
      HasPerfectEliminationOrdering (HybridGraph ℓs as bs) ∧
      ¬(HybridGraph ℓs as bs).IsHamiltonian ∧
      IsTough (HybridGraph ℓs as bs) τs ∧
      (∀ t : ℚ, IsTough (HybridGraph ℓs as bs) t → t ≤ τs)) ∧
    (∀ ℓ a b : ℕ, 1 ≤ ℓ → a + b = 2 * ℓ + 1 → 2 * a + b = L →
      (∀ t : ℚ, IsTough (HybridGraph ℓ a b) t → t ≤ τs) ∧
      ((ℓ, a, b) ≠ (ℓs, as, bs) → ¬IsTough (HybridGraph ℓ a b) τs)) := by
  have hsplit : ∀ (ℓ a b : ℕ) (hℓ : 1 ≤ ℓ) (hab : a + b = 2 * ℓ + 1) (p q : ℕ),
      0 < q →
      (∀ x y f sM sP : ℕ,
        x ≤ 2 * a → y ≤ b → f ≤ 1 → 3 * x ≤ 2 * sM → y ≤ sP →
        (f = 0 → b ≤ sP) → (a = 0 → f = 1 → y < b) →
        2 ≤ x + y + f → p * (x + y + f) ≤ q * (ℓ + sM + sP)) →
      ∀ k y : ℕ, k ≤ a → y ≤ b → 1 ≤ 2 * k + y → (0 < a ∨ y < b) →
        ((ℓ + 3 * k + y : ℕ) : ℚ) / ((2 * k + y + 1 : ℕ) : ℚ) = (p : ℚ) / (q : ℚ) →
      Fintype.card (HybridVert ℓ a b) = ℓ + 7 * a + 2 * b ∧
      HasPerfectEliminationOrdering (HybridGraph ℓ a b) ∧
      ¬(HybridGraph ℓ a b).IsHamiltonian ∧
      IsTough (HybridGraph ℓ a b) ((p : ℚ) / (q : ℚ)) ∧
      (∀ t : ℚ, IsTough (HybridGraph ℓ a b) t → t ≤ (p : ℚ) / (q : ℚ)) := by
    intro ℓ a b hℓ hab p q hq harith k y hk hy hsep hport heq
    have hb := paper_hybrid hℓ hab
    refine ⟨hb.1, hb.2.1, hb.2.2.1, hybrid_isTough_of_arith hq harith, fun t ht => ?_⟩
    rw [← heq]
    exact hybrid_cut_bound hk hy hsep hport t ht
  interval_cases L
  · -- L = 3: (1, 0, 3), order 7, τ = 1
    dsimp only; rw [show hybridTableRow 3 = ((1, 0, 3), 7, 1) from rfl]; dsimp only
    have hwin := hsplit 1 0 3 (by omega) (by omega) 1 1 (by omega) (fun x y f sM sP hx hy hf h3x hyP hf0 ha0 h2 => by
      by_cases hf0' : f = 0
      · have := hf0 hf0'; omega
      · have := ha0 rfl (by omega); omega) 0 2 (by omega) (by omega) (by omega) (Or.inr (by omega)) (by norm_num)
    refine ⟨⟨by omega, by omega, by omega, by simpa using hwin.1, hwin.2.1, hwin.2.2.1,
      by simpa using hwin.2.2.2.1, by simpa using hwin.2.2.2.2⟩, fun ℓ a b hℓ hab hL => ?_⟩
    have : ℓ = 1 ∧ a = 0 ∧ b = 3 := by omega
    rcases this with ⟨rfl, rfl, rfl⟩
    exact ⟨by simpa using hwin.2.2.2.2, fun hne => (hne rfl).elim⟩
  · -- L = 4: (1, 1, 2), order 12, τ = 1
    dsimp only; rw [show hybridTableRow 4 = ((1, 1, 2), 12, 1) from rfl]; dsimp only
    have hwin := hsplit 1 1 2 (by omega) (by omega) 1 1 (by omega) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by omega)
      0 2 (by omega) (by omega) (by omega) (Or.inl (by omega)) (by norm_num)
    refine ⟨⟨by omega, by omega, by omega, by simpa using hwin.1, hwin.2.1, hwin.2.2.1,
      by simpa using hwin.2.2.2.1, by simpa using hwin.2.2.2.2⟩, fun ℓ a b hℓ hab hL => ?_⟩
    have : ℓ = 1 ∧ a = 1 ∧ b = 2 := by omega
    rcases this with ⟨rfl, rfl, rfl⟩
    exact ⟨by simpa using hwin.2.2.2.2, fun hne => (hne rfl).elim⟩
  · -- L = 5: (2, 0, 5), order 12, τ = 6/5; other candidate (1, 2, 1) has τ ≤ 1 < 6/5
    dsimp only; rw [show hybridTableRow 5 = ((2, 0, 5), 12, 6 / 5) from rfl]; dsimp only
    have hwin := hsplit 2 0 5 (by omega) (by omega) 6 5 (by omega) (fun x y f sM sP hx hy hf h3x hyP hf0 ha0 h2 => by
      by_cases hf0' : f = 0
      · have := hf0 hf0'; omega
      · have := ha0 rfl (by omega); omega) 0 4 (by omega) (by omega) (by omega) (Or.inr (by omega)) (by norm_num)
    refine ⟨⟨by omega, by omega, by omega, by simpa using hwin.1, hwin.2.1, hwin.2.2.1,
      by simpa using hwin.2.2.2.1, by simpa using hwin.2.2.2.2⟩, fun ℓ a b hℓ hab hL => ?_⟩
    have hcases : (ℓ = 2 ∧ a = 0 ∧ b = 5) ∨ (ℓ = 1 ∧ a = 2 ∧ b = 1) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by simpa using hwin.2.2.2.2, fun hne => (hne rfl).elim⟩
    · have hcut : ∀ t, IsTough (HybridGraph 1 2 1) t → t ≤ 1 := fun t ht => by
        have := hybrid_cut_bound (ℓ := 1) (a := 2) (b := 1) (k := 0) (y := 1) (by omega) (by omega) (by omega) (Or.inl (by omega)) t ht
        norm_num at this; exact this
      exact ⟨fun t ht => (hcut t ht).trans (by norm_num), fun _ ht => by have := hcut _ ht; norm_num at this⟩
  · -- L = 6: (1, 3, 0), order 22, τ = 4/3; other candidate (2, 1, 4) has τ ≤ 6/5 < 4/3
    dsimp only; rw [show hybridTableRow 6 = ((1, 3, 0), 22, 4 / 3) from rfl]; dsimp only
    have hwin := hsplit 1 3 0 (by omega) (by omega) 4 3 (by omega) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by omega)
      1 0 (by omega) (by omega) (by omega) (Or.inl (by omega)) (by norm_num)
    refine ⟨⟨by omega, by omega, by omega, by simpa using hwin.1, hwin.2.1, hwin.2.2.1,
      by simpa using hwin.2.2.2.1, by simpa using hwin.2.2.2.2⟩, fun ℓ a b hℓ hab hL => ?_⟩
    have hcases : (ℓ = 1 ∧ a = 3 ∧ b = 0) ∨ (ℓ = 2 ∧ a = 1 ∧ b = 4) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by simpa using hwin.2.2.2.2, fun hne => (hne rfl).elim⟩
    · have hcut : ∀ t, IsTough (HybridGraph 2 1 4) t → t ≤ 6 / 5 := fun t ht => by
        have := hybrid_cut_bound (ℓ := 2) (a := 1) (b := 4) (k := 0) (y := 4) (by omega) (by omega) (by omega) (Or.inl (by omega)) t ht
        norm_num at this; exact this
      exact ⟨fun t ht => (hcut t ht).trans (by norm_num), fun _ ht => by have := hcut _ ht; norm_num at this⟩
  · -- L = 7: (3, 0, 7), order 17, τ = 9/7; other candidate (2, 2, 3) has τ ≤ 5/4 < 9/7
    dsimp only; rw [show hybridTableRow 7 = ((3, 0, 7), 17, 9 / 7) from rfl]; dsimp only
    have hwin := hsplit 3 0 7 (by omega) (by omega) 9 7 (by omega) (fun x y f sM sP hx hy hf h3x hyP hf0 ha0 h2 => by
      by_cases hf0' : f = 0
      · have := hf0 hf0'; omega
      · have := ha0 rfl (by omega); omega) 0 6 (by omega) (by omega) (by omega) (Or.inr (by omega)) (by norm_num)
    refine ⟨⟨by omega, by omega, by omega, by simpa using hwin.1, hwin.2.1, hwin.2.2.1,
      by simpa using hwin.2.2.2.1, by simpa using hwin.2.2.2.2⟩, fun ℓ a b hℓ hab hL => ?_⟩
    have hcases : (ℓ = 3 ∧ a = 0 ∧ b = 7) ∨ (ℓ = 2 ∧ a = 2 ∧ b = 3) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by simpa using hwin.2.2.2.2, fun hne => (hne rfl).elim⟩
    · have hcut : ∀ t, IsTough (HybridGraph 2 2 3) t → t ≤ 5 / 4 := fun t ht => by
        have := hybrid_cut_bound (ℓ := 2) (a := 2) (b := 3) (k := 0) (y := 3) (by omega) (by omega) (by omega) (Or.inl (by omega)) t ht
        norm_num at this; exact this
      exact ⟨fun t ht => (hcut t ht).trans (by norm_num), fun _ ht => by have := hcut _ ht; norm_num at this⟩
  · -- L = 8: (2, 3, 2), order 27, τ = 4/3; other candidate (3, 1, 6) has τ ≤ 9/7 < 4/3
    dsimp only; rw [show hybridTableRow 8 = ((2, 3, 2), 27, 4 / 3) from rfl]; dsimp only
    have hwin := hsplit 2 3 2 (by omega) (by omega) 4 3 (by omega) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by omega)
      0 2 (by omega) (by omega) (by omega) (Or.inl (by omega)) (by norm_num)
    refine ⟨⟨by omega, by omega, by omega, by simpa using hwin.1, hwin.2.1, hwin.2.2.1,
      by simpa using hwin.2.2.2.1, by simpa using hwin.2.2.2.2⟩, fun ℓ a b hℓ hab hL => ?_⟩
    have hcases : (ℓ = 2 ∧ a = 3 ∧ b = 2) ∨ (ℓ = 3 ∧ a = 1 ∧ b = 6) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by simpa using hwin.2.2.2.2, fun hne => (hne rfl).elim⟩
    · have hcut : ∀ t, IsTough (HybridGraph 3 1 6) t → t ≤ 9 / 7 := fun t ht => by
        have := hybrid_cut_bound (ℓ := 3) (a := 1) (b := 6) (k := 0) (y := 6) (by omega) (by omega) (by omega) (Or.inl (by omega)) t ht
        norm_num at this; exact this
      exact ⟨fun t ht => (hcut t ht).trans (by norm_num), fun _ ht => by have := hcut _ ht; norm_num at this⟩
  · -- L = 9: (2, 4, 1), order 32, τ = 3/2; others (3, 2, 5) ≤ 4/3, (4, 0, 9) ≤ 4/3
    dsimp only; rw [show hybridTableRow 9 = ((2, 4, 1), 32, 3 / 2) from rfl]; dsimp only
    have hwin := hsplit 2 4 1 (by omega) (by omega) 3 2 (by omega) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by omega)
      4 1 (by omega) (by omega) (by omega) (Or.inl (by omega)) (by norm_num)
    refine ⟨⟨by omega, by omega, by omega, by simpa using hwin.1, hwin.2.1, hwin.2.2.1,
      by simpa using hwin.2.2.2.1, by simpa using hwin.2.2.2.2⟩, fun ℓ a b hℓ hab hL => ?_⟩
    have hcases : (ℓ = 2 ∧ a = 4 ∧ b = 1) ∨ (ℓ = 3 ∧ a = 2 ∧ b = 5) ∨ (ℓ = 4 ∧ a = 0 ∧ b = 9) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by simpa using hwin.2.2.2.2, fun hne => (hne rfl).elim⟩
    · have hcut : ∀ t, IsTough (HybridGraph 3 2 5) t → t ≤ 4 / 3 := fun t ht => by
        have := hybrid_cut_bound (ℓ := 3) (a := 2) (b := 5) (k := 0) (y := 5) (by omega) (by omega) (by omega) (Or.inl (by omega)) t ht
        norm_num at this; exact this
      exact ⟨fun t ht => (hcut t ht).trans (by norm_num), fun _ ht => by have := hcut _ ht; norm_num at this⟩
    · have hcut : ∀ t, IsTough (HybridGraph 4 0 9) t → t ≤ 4 / 3 := fun t ht => by
        have := hybrid_cut_bound (ℓ := 4) (a := 0) (b := 9) (k := 0) (y := 8) (by omega) (by omega) (by omega) (Or.inr (by omega)) t ht
        norm_num at this; exact this
      exact ⟨fun t ht => (hcut t ht).trans (by norm_num), fun _ ht => by have := hcut _ ht; norm_num at this⟩
  · -- L = 10: (2, 5, 0), order 37, τ = 17/11; others (3, 3, 4) ≤ 7/5, (4, 1, 8) ≤ 4/3
    dsimp only; rw [show hybridTableRow 10 = ((2, 5, 0), 37, 17 / 11) from rfl]; dsimp only
    have hwin := hsplit 2 5 0 (by omega) (by omega) 17 11 (by omega) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by omega)
      5 0 (by omega) (by omega) (by omega) (Or.inl (by omega)) (by norm_num)
    refine ⟨⟨by omega, by omega, by omega, by simpa using hwin.1, hwin.2.1, hwin.2.2.1,
      by simpa using hwin.2.2.2.1, by simpa using hwin.2.2.2.2⟩, fun ℓ a b hℓ hab hL => ?_⟩
    have hcases : (ℓ = 2 ∧ a = 5 ∧ b = 0) ∨ (ℓ = 3 ∧ a = 3 ∧ b = 4) ∨ (ℓ = 4 ∧ a = 1 ∧ b = 8) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by simpa using hwin.2.2.2.2, fun hne => (hne rfl).elim⟩
    · have hcut : ∀ t, IsTough (HybridGraph 3 3 4) t → t ≤ 7 / 5 := fun t ht => by
        have := hybrid_cut_bound (ℓ := 3) (a := 3) (b := 4) (k := 0) (y := 4) (by omega) (by omega) (by omega) (Or.inl (by omega)) t ht
        norm_num at this; exact this
      exact ⟨fun t ht => (hcut t ht).trans (by norm_num), fun _ ht => by have := hcut _ ht; norm_num at this⟩
    · have hcut : ∀ t, IsTough (HybridGraph 4 1 8) t → t ≤ 4 / 3 := fun t ht => by
        have := hybrid_cut_bound (ℓ := 4) (a := 1) (b := 8) (k := 0) (y := 8) (by omega) (by omega) (by omega) (Or.inl (by omega)) t ht
        norm_num at this; exact this
      exact ⟨fun t ht => (hcut t ht).trans (by norm_num), fun _ ht => by have := hcut _ ht; norm_num at this⟩
  · -- L = 11: (3, 4, 3), order 37, τ = 3/2; others (4, 2, 7) ≤ 11/8, (5, 0, 11) ≤ 15/11
    dsimp only; rw [show hybridTableRow 11 = ((3, 4, 3), 37, 3 / 2) from rfl]; dsimp only
    have hwin := hsplit 3 4 3 (by omega) (by omega) 3 2 (by omega) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by omega)
      4 3 (by omega) (by omega) (by omega) (Or.inl (by omega)) (by norm_num)
    refine ⟨⟨by omega, by omega, by omega, by simpa using hwin.1, hwin.2.1, hwin.2.2.1,
      by simpa using hwin.2.2.2.1, by simpa using hwin.2.2.2.2⟩, fun ℓ a b hℓ hab hL => ?_⟩
    have hcases : (ℓ = 3 ∧ a = 4 ∧ b = 3) ∨ (ℓ = 4 ∧ a = 2 ∧ b = 7) ∨ (ℓ = 5 ∧ a = 0 ∧ b = 11) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by simpa using hwin.2.2.2.2, fun hne => (hne rfl).elim⟩
    · have hcut : ∀ t, IsTough (HybridGraph 4 2 7) t → t ≤ 11 / 8 := fun t ht => by
        have := hybrid_cut_bound (ℓ := 4) (a := 2) (b := 7) (k := 0) (y := 7) (by omega) (by omega) (by omega) (Or.inl (by omega)) t ht
        norm_num at this; exact this
      exact ⟨fun t ht => (hcut t ht).trans (by norm_num), fun _ ht => by have := hcut _ ht; norm_num at this⟩
    · have hcut : ∀ t, IsTough (HybridGraph 5 0 11) t → t ≤ 15 / 11 := fun t ht => by
        have := hybrid_cut_bound (ℓ := 5) (a := 0) (b := 11) (k := 0) (y := 10) (by omega) (by omega) (by omega) (Or.inr (by omega)) t ht
        norm_num at this; exact this
      exact ⟨fun t ht => (hcut t ht).trans (by norm_num), fun _ ht => by have := hcut _ ht; norm_num at this⟩
  · -- L = 12: (3, 5, 2), order 42, τ = 20/13; others (4, 3, 6) ≤ 10/7, (5, 1, 10) ≤ 15/11
    dsimp only; rw [show hybridTableRow 12 = ((3, 5, 2), 42, 20 / 13) from rfl]; dsimp only
    have hwin := hsplit 3 5 2 (by omega) (by omega) 20 13 (by omega) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by omega)
      5 2 (by omega) (by omega) (by omega) (Or.inl (by omega)) (by norm_num)
    refine ⟨⟨by omega, by omega, by omega, by simpa using hwin.1, hwin.2.1, hwin.2.2.1,
      by simpa using hwin.2.2.2.1, by simpa using hwin.2.2.2.2⟩, fun ℓ a b hℓ hab hL => ?_⟩
    have hcases : (ℓ = 3 ∧ a = 5 ∧ b = 2) ∨ (ℓ = 4 ∧ a = 3 ∧ b = 6) ∨ (ℓ = 5 ∧ a = 1 ∧ b = 10) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by simpa using hwin.2.2.2.2, fun hne => (hne rfl).elim⟩
    · have hcut : ∀ t, IsTough (HybridGraph 4 3 6) t → t ≤ 10 / 7 := fun t ht => by
        have := hybrid_cut_bound (ℓ := 4) (a := 3) (b := 6) (k := 0) (y := 6) (by omega) (by omega) (by omega) (Or.inl (by omega)) t ht
        norm_num at this; exact this
      exact ⟨fun t ht => (hcut t ht).trans (by norm_num), fun _ ht => by have := hcut _ ht; norm_num at this⟩
    · have hcut : ∀ t, IsTough (HybridGraph 5 1 10) t → t ≤ 15 / 11 := fun t ht => by
        have := hybrid_cut_bound (ℓ := 5) (a := 1) (b := 10) (k := 0) (y := 10) (by omega) (by omega) (by omega) (Or.inl (by omega)) t ht
        norm_num at this; exact this
      exact ⟨fun t ht => (hcut t ht).trans (by norm_num), fun _ ht => by have := hcut _ ht; norm_num at this⟩
  · -- L = 13: (3, 6, 1), order 47, τ = 11/7; others (4, 4, 5) ≤ 3/2, (5, 2, 9) ≤ 7/5, (6, 0, 13) ≤ 18/13
    dsimp only; rw [show hybridTableRow 13 = ((3, 6, 1), 47, 11 / 7) from rfl]; dsimp only
    have hwin := hsplit 3 6 1 (by omega) (by omega) 11 7 (by omega) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by omega)
      6 1 (by omega) (by omega) (by omega) (Or.inl (by omega)) (by norm_num)
    refine ⟨⟨by omega, by omega, by omega, by simpa using hwin.1, hwin.2.1, hwin.2.2.1,
      by simpa using hwin.2.2.2.1, by simpa using hwin.2.2.2.2⟩, fun ℓ a b hℓ hab hL => ?_⟩
    have hcases : (ℓ = 3 ∧ a = 6 ∧ b = 1) ∨ (ℓ = 4 ∧ a = 4 ∧ b = 5) ∨
        (ℓ = 5 ∧ a = 2 ∧ b = 9) ∨ (ℓ = 6 ∧ a = 0 ∧ b = 13) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by simpa using hwin.2.2.2.2, fun hne => (hne rfl).elim⟩
    · have hcut : ∀ t, IsTough (HybridGraph 4 4 5) t → t ≤ 3 / 2 := fun t ht => by
        have := hybrid_cut_bound (ℓ := 4) (a := 4) (b := 5) (k := 0) (y := 5) (by omega) (by omega) (by omega) (Or.inl (by omega)) t ht
        norm_num at this; exact this
      exact ⟨fun t ht => (hcut t ht).trans (by norm_num), fun _ ht => by have := hcut _ ht; norm_num at this⟩
    · have hcut : ∀ t, IsTough (HybridGraph 5 2 9) t → t ≤ 7 / 5 := fun t ht => by
        have := hybrid_cut_bound (ℓ := 5) (a := 2) (b := 9) (k := 0) (y := 9) (by omega) (by omega) (by omega) (Or.inl (by omega)) t ht
        norm_num at this; exact this
      exact ⟨fun t ht => (hcut t ht).trans (by norm_num), fun _ ht => by have := hcut _ ht; norm_num at this⟩
    · have hcut : ∀ t, IsTough (HybridGraph 6 0 13) t → t ≤ 18 / 13 := fun t ht => by
        have := hybrid_cut_bound (ℓ := 6) (a := 0) (b := 13) (k := 0) (y := 12) (by omega) (by omega) (by omega) (Or.inr (by omega)) t ht
        norm_num at this; exact this
      exact ⟨fun t ht => (hcut t ht).trans (by norm_num), fun _ ht => by have := hcut _ ht; norm_num at this⟩
  · -- L = 14: (3, 7, 0), order 52, τ = 8/5; others (4, 5, 4) ≤ 23/15, (5, 3, 8) ≤ 13/9, (6, 1, 12) ≤ 18/13
    dsimp only; rw [show hybridTableRow 14 = ((3, 7, 0), 52, 8 / 5) from rfl]; dsimp only
    have hwin := hsplit 3 7 0 (by omega) (by omega) 8 5 (by omega) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by omega)
      7 0 (by omega) (by omega) (by omega) (Or.inl (by omega)) (by norm_num)
    refine ⟨⟨by omega, by omega, by omega, by simpa using hwin.1, hwin.2.1, hwin.2.2.1,
      by simpa using hwin.2.2.2.1, by simpa using hwin.2.2.2.2⟩, fun ℓ a b hℓ hab hL => ?_⟩
    have hcases : (ℓ = 3 ∧ a = 7 ∧ b = 0) ∨ (ℓ = 4 ∧ a = 5 ∧ b = 4) ∨
        (ℓ = 5 ∧ a = 3 ∧ b = 8) ∨ (ℓ = 6 ∧ a = 1 ∧ b = 12) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by simpa using hwin.2.2.2.2, fun hne => (hne rfl).elim⟩
    · have hcut : ∀ t, IsTough (HybridGraph 4 5 4) t → t ≤ 23 / 15 := fun t ht => by
        have := hybrid_cut_bound (ℓ := 4) (a := 5) (b := 4) (k := 5) (y := 4) (by omega) (by omega) (by omega) (Or.inl (by omega)) t ht
        norm_num at this; exact this
      exact ⟨fun t ht => (hcut t ht).trans (by norm_num), fun _ ht => by have := hcut _ ht; norm_num at this⟩
    · have hcut : ∀ t, IsTough (HybridGraph 5 3 8) t → t ≤ 13 / 9 := fun t ht => by
        have := hybrid_cut_bound (ℓ := 5) (a := 3) (b := 8) (k := 0) (y := 8) (by omega) (by omega) (by omega) (Or.inl (by omega)) t ht
        norm_num at this; exact this
      exact ⟨fun t ht => (hcut t ht).trans (by norm_num), fun _ ht => by have := hcut _ ht; norm_num at this⟩
    · have hcut : ∀ t, IsTough (HybridGraph 6 1 12) t → t ≤ 18 / 13 := fun t ht => by
        have := hybrid_cut_bound (ℓ := 6) (a := 1) (b := 12) (k := 0) (y := 12) (by omega) (by omega) (by omega) (Or.inl (by omega)) t ht
        norm_num at this; exact this
      exact ⟨fun t ht => (hcut t ht).trans (by norm_num), fun _ ht => by have := hcut _ ht; norm_num at this⟩

/-- **Proposition `prop:hybridtau` (complete closed statement)**: certifies all 12 rows of
Table 1 (`3 ≤ L ≤ 14`, with strict maximality over all valid `(ℓ, a, b)`) together with the
explicit `H(2, 4, 1)` summary (`order 32`, `leafage 9`, `τ = 3/2`). -/
theorem paper_hybridtau_all :
    (∀ L : ℕ, 3 ≤ L → L ≤ 14 →
      let row := hybridTableRow L
      let ℓs := row.1.1
      let as := row.1.2.1
      let bs := row.1.2.2
      let ords := row.2.1
      let τs := row.2.2
      (1 ≤ ℓs ∧ as + bs = 2 * ℓs + 1 ∧ 2 * as + bs = L ∧
        Fintype.card (HybridVert ℓs as bs) = ords ∧
        HasPerfectEliminationOrdering (HybridGraph ℓs as bs) ∧
        ¬(HybridGraph ℓs as bs).IsHamiltonian ∧
        IsTough (HybridGraph ℓs as bs) τs ∧
        (∀ t : ℚ, IsTough (HybridGraph ℓs as bs) t → t ≤ τs)) ∧
      (∀ ℓ a b : ℕ, 1 ≤ ℓ → a + b = 2 * ℓ + 1 → 2 * a + b = L →
        (∀ t : ℚ, IsTough (HybridGraph ℓ a b) t → t ≤ τs) ∧
        ((ℓ, a, b) ≠ (ℓs, as, bs) → ¬IsTough (HybridGraph ℓ a b) τs))) ∧
    (Fintype.card (HybridVert 2 4 1) = 32 ∧
      HasPerfectEliminationOrdering (HybridGraph 2 4 1) ∧
      ¬(HybridGraph 2 4 1).IsHamiltonian ∧
      (∃ rep : TreeRep (HybridGraph 2 4 1) (HybridHostTree 4 1),
        leafCount (HybridHostTree 4 1) = 9) ∧
      (∀ (W : Type) [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
        TreeRep (HybridGraph 2 4 1) T → 9 ≤ leafCount T) ∧
      IsTough (HybridGraph 2 4 1) (3 / 2) ∧
      (∀ t : ℚ, IsTough (HybridGraph 2 4 1) t → t ≤ 3 / 2)) :=
  ⟨fun L hL3 hL14 => paper_hybrid_table_3_to_14 L hL3 hL14, paper_hybrid_2_4_1⟩

end HybridFamily

end ChvatalToughness
