/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChvatalToughness.Basic

import Mathlib.Tactic

/-!
# Prong 2: Chvátal–Erdős Envelope, 7-Vertex Gadget Barrier, & Unconditional BBV Rigidity

Formalizes **Theorems 2.1, 2.3, and 2.4** of the project's first
research report:

- **Theorem 2.1 (`chvatal_erdos_nonham_toughness_bound`, `chvatal_erdos_envelope_values_3_to_10`,
  `petersen_not_isHamiltonian`, `petersen_isTough_four_thirds`, `petersen_toughness_le_four_thirds`)**:
  Proves the Chvátal–Erdős toughness envelope
  $B_{\mathrm{CE}}(n) = \max_{1 \le k \le n - 2} \min(k/2,\, (n - k - 1)/(k + 1))$
  in `chvatal_erdos_nonham_toughness_bound` under the explicit cut-and-independent-set hypothesis
  `hce` (discharged unconditionally for non-Hamiltonian graphs by
  `chvatal_erdos_nonham_toughness_bound_uncond` in `SmallOrderCensus.lean` via the formalized
  Chvátal–Erdős theorem `chvatal_erdos_hamiltonian`), certifies its exact rational values for
  $3 \le n \le 10$, and proves unconditionally that the $10$-vertex Petersen graph is
  non-Hamiltonian with exact toughness $\tau(P) = 4/3$ (strictly below $B_{\mathrm{CE}}(10) = 3/2$).
- **Theorem 2.3 (`theorem2_3_gadget_barrier_le_5`, `theorem2_3_7vertex_gadget_barrier`)**:
  Proves unconditionally for EVERY finite simple graph $(H, u, v)$ ($u \neq v$) on
  $3 \le |V(H)| \le 7$ vertices with no Hamilton $(u, v)$-path that there exists $S_0 \subseteq V(H)$
  with $\omega'(H - S_0) \ge 1$ and $|S_0| \le 2\omega'(H - S_0) - 1$ (and $|S_0| \le \omega'(H - S_0)$
  for $3 \le |V(H)| \le 5$). Certifies BBV's 7-vertex chordal gadget `bbvGadgetM` (violating
  $|S_0| \ge 2\omega'$) and BBV's explicitly encoded 8-vertex cycle-based gadget `bbvGadgetL` (induced 4-cycle core `{2, 3, 4, 5}`, distinct from the clique-core chordal 4-sun, satisfying
  `BBVInteriorCutCond` with $\omega' \le 2$ and no Hamilton $(0, 1)$-path).
- **Theorem 2.4 (`genBBV_not_isHamiltonian`, `genBBV_cut_C1_port`, `genBBV_cut_C2_connector`,
  `genBBV_cut_C3_shared_connector`, `genBBV_cut_C4_multicopy`,
  `theorem2_4_bbv_unconditional_min_orders_25_42_59`, `bbvLGraph_attainment_25_42_59`)**:
  Constructs the full heterogeneous, connector-sharing generalized BBV graph family
  `GenBBVVert ℓ c m wSize` with unrestricted gadget orders $|V(H_i)| = |W_i| + 2 \ge 3$, proves
  non-Hamiltonicity and all four structural cuts (C1)–(C4), derives unconditionally the exact
  minimum orders **`25` ($\tau \ge 3/2$), `42` ($\tau \ge 2$), `59` ($\tau > 2$)** across ALL
  gadget orders $|V(H_i)| \ge 3$, and proves constructive attainment via toughness lower bounds
  `IsTough _ (3/2)`, `IsTough _ 2`, and `IsTough _ (31/15)` on `bbvLGraph 1 3`, `bbvLGraph 2 5`, and `bbvLGraph 3 7`.
-/

@[expose] public section

namespace ChvatalToughness

open Finset

/-- Cardinality of the subtype complement `(S : Set α)ᶜ` equals `|α| - |S|`. -/
theorem card_compl_set_finset {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) [Fintype ↑(S : Set α)ᶜ] :
    Fintype.card ↑(S : Set α)ᶜ = Fintype.card α - S.card := by
  have h : Fintype.card ↑(S : Set α)ᶜ = Sᶜ.card := by
    convert Fintype.card_ofFinset (p := (S : Set α)ᶜ) Sᶜ (by intro x; simp)
  rw [h, Finset.card_compl]

/-! ## Theorem 2.1: Chvátal–Erdős Envelope & Petersen Exact Witness -/

section ChvatalErdosAndPetersen

/-- Single-cut term $\min(k/2, (n - k - 1)/(k + 1))$ in the Chvátal–Erdős envelope. -/
def ceTerm (n k : ℕ) : ℚ :=
  min ((k : ℚ) / 2) (((n - k - 1 : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ))

/-- Universal Chvátal–Erdős toughness envelope
$B_{\mathrm{CE}}(n) := \max_{1 \le k \le n - 2} \min(k/2, (n - k - 1)/(k + 1))$. -/
def chvatalErdosEnvelope (n : ℕ) : ℚ :=
  ((List.range (n - 2)).map (fun i => ceTerm n (i + 1))).foldl max 0

private theorem foldl_max_ge_init (l : List ℚ) (a : ℚ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left a x) (ih (max a x))

private theorem mem_le_foldl_max (l : List ℚ) (a x : ℚ) (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (le_max_right a x) (foldl_max_ge_init ys (max a x))
    · exact ih (max a y) hmem

theorem chvatalErdosEnvelope_nonneg (n : ℕ) : 0 ≤ chvatalErdosEnvelope n :=
  foldl_max_ge_init _ 0

theorem ceTerm_le_chvatalErdosEnvelope {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) :
    ceTerm n k ≤ chvatalErdosEnvelope n := by
  unfold chvatalErdosEnvelope
  apply mem_le_foldl_max
  rw [List.mem_map]
  refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
  congr 1
  omega

/-- **Theorem 2.1 (Chvátal–Erdős Envelope under explicit `hce`)**:
On any graph `G` on `n = |V| ≥ 3` vertices satisfying the explicit hypothesis `hce` (either
disconnected or admitting a vertex cut `S` with `1 ≤ |S| ≤ n - 2` and an independent set `I`
with `|I| ≥ |S| + 1`), `IsTough G t → t ≤ B_CE(n)`. Discharged unconditionally for non-Hamiltonian
graphs by `chvatal_erdos_nonham_toughness_bound_uncond` in `SmallOrderCensus.lean`. -/
theorem chvatal_erdos_nonham_toughness_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : ℚ} (hn : 3 ≤ Fintype.card V)
    (hce : ¬G.Connected ∨ ∃ S I : Finset V,
      IsSeparatingSet G S ∧ 1 ≤ S.card ∧ S.card ≤ Fintype.card V - 2 ∧
      IsIndepFinset G I ∧ S.card + 1 ≤ I.card)
    (htough : IsTough G t) :
    t ≤ chvatalErdosEnvelope (Fintype.card V) := by
  rcases hce with hdisc | ⟨S, I, hsep, hk1, hkn, hI, hIge⟩
  · have hle0 : t ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      exact hdisc (htough.connected_of_pos hpos)
    exact le_trans hle0 (chvatalErdosEnvelope_nonneg _)
  · have h1 : t ≤ (S.card : ℚ) / 2 := by
      have hcut := htough S hsep
      have hc2 : (2 : ℚ) ≤ (compAfterDelete G S : ℚ) := by exact_mod_cast hsep
      by_cases ht0 : t ≤ 0
      · exact le_trans ht0 (by positivity)
      · push Not at ht0
        have : t * 2 ≤ t * (compAfterDelete G S : ℚ) :=
          mul_le_mul_of_nonneg_left hc2 ht0.le
        linarith
    have h2 : t ≤ (((Fintype.card V - S.card - 1 : ℕ) : ℚ) / ((S.card + 1 : ℕ) : ℚ)) := by
      have hI2 : 2 ≤ I.card := by omega
      have hI_le_n : I.card ≤ Fintype.card V := Finset.card_le_univ I
      have hind := htough.le_of_indepFinset hI hI2
      have hIpos : (0 : ℚ) < (I.card : ℚ) := by exact_mod_cast (by omega : 0 < I.card)
      have hk1pos : (0 : ℚ) < ((S.card + 1 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 0 < S.card + 1)
      have htle : t ≤ ((Fintype.card V - I.card : ℕ) : ℚ) / (I.card : ℚ) := by
        rw [le_div_iff₀ hIpos]
        exact hind
      refine le_trans htle ?_
      rw [div_le_div_iff₀ hIpos hk1pos]
      have hsub1 : Fintype.card V - I.card ≤ Fintype.card V - S.card - 1 := by omega
      have hmul : (Fintype.card V - I.card) * (S.card + 1) ≤
          (Fintype.card V - S.card - 1) * I.card :=
        Nat.mul_le_mul hsub1 hIge
      exact_mod_cast hmul
    have hmin : t ≤ ceTerm (Fintype.card V) S.card := le_min h1 h2
    exact le_trans hmin (ceTerm_le_chvatalErdosEnvelope hk1 hkn)

/-- Exact rational values of the Chvátal–Erdős envelope $B_{\mathrm{CE}}(n)$ for $3 \le n \le 10$. -/
theorem chvatal_erdos_envelope_values_3_to_10 :
    chvatalErdosEnvelope 3 = 1 / 2 ∧
    chvatalErdosEnvelope 4 = 1 / 2 ∧
    chvatalErdosEnvelope 5 = 2 / 3 ∧
    chvatalErdosEnvelope 6 = 1 ∧
    chvatalErdosEnvelope 7 = 1 ∧
    chvatalErdosEnvelope 8 = 1 ∧
    chvatalErdosEnvelope 9 = 5 / 4 ∧
    chvatalErdosEnvelope 10 = 3 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [chvatalErdosEnvelope, ceTerm, List.range_succ]

/-- Edge list of the 10-vertex Petersen graph (`charter_check.py`). -/
def petersenEdges : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
   (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
   (0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]

/-- The 10-vertex Petersen graph on `Fin 10`. -/
def petersenGraph : SimpleGraph (Fin 10) :=
  graphOfEdgeList 10 petersenEdges

instance instDecidableRelPetersen : DecidableRel petersenGraph.Adj :=
  instDecidableRelGraphOfEdgeList 10 petersenEdges

theorem petersen_degree_three (v : Fin 10) : petersenGraph.degree v = 3 := by
  revert v; decide

theorem petersen_card_edges : petersenGraph.edgeFinset.card = 15 := by
  decide

theorem petersen_no_triangle :
    ∀ u v w : Fin 10, petersenGraph.Adj u v → petersenGraph.Adj v w → ¬petersenGraph.Adj u w := by
  decide

theorem petersen_no_four_cycle :
    ∀ a b c d : Fin 10, a ≠ c → b ≠ d →
      petersenGraph.Adj a b → petersenGraph.Adj b c →
      petersenGraph.Adj c d → ¬petersenGraph.Adj d a := by
  decide

theorem petersen_common_neighbors_le_one :
    ∀ u v : Fin 10, u ≠ v →
      (petersenGraph.neighborFinset u ∩ petersenGraph.neighborFinset v).card ≤ 1 := by
  decide

private def petNonNbMatching : Fin 10 → (Fin 10 × Fin 10) × (Fin 10 × Fin 10) × (Fin 10 × Fin 10)
  | 0 => ((2, 3), (8, 6), (9, 7))
  | 1 => ((3, 8), (5, 7), (9, 4))
  | 2 => ((0, 4), (9, 6), (8, 5))
  | 3 => ((0, 1), (6, 9), (7, 5))
  | 4 => ((1, 2), (7, 5), (8, 6))
  | 5 => ((1, 2), (3, 4), (9, 6))
  | 6 => ((0, 4), (3, 2), (7, 5))
  | 7 => ((0, 1), (6, 8), (3, 4))
  | 8 => ((0, 1), (2, 7), (9, 4))
  | 9 => ((0, 1), (2, 3), (8, 5))

private theorem petersen_nonneighbors_three_edges_check :
    ∀ v : Fin 10,
      let ((a₁, b₁), (a₂, b₂), (a₃, b₃)) := petNonNbMatching v
      petersenGraph.Adj a₁ b₁ ∧ petersenGraph.Adj a₂ b₂ ∧ petersenGraph.Adj a₃ b₃ ∧
      ∀ x : Fin 10, x ≠ v → ¬petersenGraph.Adj v x →
        x = a₁ ∨ x = b₁ ∨ x = a₂ ∨ x = b₂ ∨ x = a₃ ∨ x = b₃ := by
  decide

private theorem petersen_nonneighbors_three_edges (v : Fin 10) :
    ∃ a₁ b₁ a₂ b₂ a₃ b₃ : Fin 10,
      petersenGraph.Adj a₁ b₁ ∧ petersenGraph.Adj a₂ b₂ ∧ petersenGraph.Adj a₃ b₃ ∧
      ∀ x : Fin 10, x ≠ v → ¬petersenGraph.Adj v x →
        x = a₁ ∨ x = b₁ ∨ x = a₂ ∨ x = b₂ ∨ x = a₃ ∨ x = b₃ := by
  have h := petersen_nonneighbors_three_edges_check v
  rcases hm : petNonNbMatching v with ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, ⟨a₃, b₃⟩⟩
  rw [hm] at h
  exact ⟨a₁, b₁, a₂, b₂, a₃, b₃, h⟩

/-- For every vertex `v` of the Petersen graph, its 6 non-neighbors partition into 3 edges,
giving an immediate proof that `α(Petersen) ≤ 4`. -/
theorem petersen_alpha_le_four (I : Finset (Fin 10)) (hI : IsIndepFinset petersenGraph I) :
    I.card ≤ 4 := by
  by_cases hne : I.Nonempty
  · obtain ⟨v, hv⟩ := hne
    obtain ⟨a₁, b₁, a₂, b₂, a₃, b₃, h1, h2, h3, hcover⟩ := petersen_nonneighbors_three_edges v
    have hsub : I ⊆ {v} ∪ ({a₁, b₁} ∩ I) ∪ ({a₂, b₂} ∩ I) ∪ ({a₃, b₃} ∩ I) := by
      intro x hx
      by_cases hxv : x = v
      · simp [hxv]
      · have hna : ¬petersenGraph.Adj v x := hI v hv x hx
        rcases hcover x hxv hna with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hx]
    have hpair : ∀ a b : Fin 10, petersenGraph.Adj a b → ({a, b} ∩ I : Finset (Fin 10)).card ≤ 1 := by
      intro a b hab
      by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
      · exact absurd hab (hI a ha b hb)
      · have : ({a, b} ∩ I : Finset (Fin 10)) = {a} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hz⟩
            · rfl
            · exact absurd hz hb
          · rintro rfl; exact ⟨Or.inl rfl, ha⟩
        rw [this]; simp
      · have : ({a, b} ∩ I : Finset (Fin 10)) = {b} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hz⟩
            · exact absurd hz ha
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, hb⟩
        rw [this]; simp
      · have : ({a, b} ∩ I : Finset (Fin 10)) = ∅ := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false]
          rintro ⟨rfl | rfl, hz⟩ <;> contradiction
        rw [this]; simp
    have c1 := hpair a₁ b₁ h1
    have c2 := hpair a₂ b₂ h2
    have c3 := hpair a₃ b₃ h3
    have hle1 := Finset.card_le_card hsub
    have hle2 := Finset.card_union_le ({v} ∪ ({a₁, b₁} ∩ I) ∪ ({a₂, b₂} ∩ I)) ({a₃, b₃} ∩ I)
    have hle3 := Finset.card_union_le ({v} ∪ ({a₁, b₁} ∩ I)) ({a₂, b₂} ∩ I)
    have hle4 := Finset.card_union_le {v} ({a₁, b₁} ∩ I)
    simp only [Finset.card_singleton] at hle4
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private theorem fin10_cycNext_ne_cycPrev (i : Fin 10) : cycNext i ≠ cycPrev i := by
  revert i; decide

private theorem fin10_ne_cycNext2 (i : Fin 10) : i ≠ cycNext (cycNext i) := by
  revert i; decide

private theorem fin10_cycNext_ne_cycNext3 (i : Fin 10) :
    cycNext i ≠ cycNext (cycNext (cycNext i)) := by
  revert i; decide

private theorem fin10_dist_4_5_6 (i j : Fin 10)
    (h0 : j ≠ i) (h1 : j ≠ cycNext i) (h9 : j ≠ cycPrev i)
    (h2 : j ≠ cycNext (cycNext i)) (h3 : j ≠ cycNext (cycNext (cycNext i)))
    (h8 : j ≠ cycPrev (cycPrev i)) (h7 : j ≠ cycPrev (cycPrev (cycPrev i))) :
    j = ⟨(i.val + 4) % 10, Nat.mod_lt _ (by decide)⟩ ∨
    j = ⟨(i.val + 5) % 10, Nat.mod_lt _ (by decide)⟩ ∨
    j = ⟨(i.val + 6) % 10, Nat.mod_lt _ (by decide)⟩ := by
  have hj := j.isLt
  fin_cases i <;>
    (simp only [Fin.ext_iff, cycNext, cycPrev] at h0 h1 h9 h2 h3 h8 h7 ⊢;
     norm_num at h0 h1 h9 h2 h3 h8 h7 ⊢; omega)

private theorem fin10_shift_ne (s a b : Fin 10) (hab : a ≠ b) :
    (⟨(s.val + a.val) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) ≠
    ⟨(s.val + b.val) % 10, Nat.mod_lt _ (by decide)⟩ := by
  revert s a b hab; decide

/-- Unconditional pure-kernel proof that the 10-vertex Petersen graph is non-Hamiltonian
via girth `≥ 5` and `3`-regularity on a hypothetical 10-cycle. -/
theorem petersen_not_isHamiltonian : ¬petersenGraph.IsHamiltonian := by
  intro hH
  obtain ⟨e, he⟩ := isHamiltonian_exists_cyclic_equiv (by decide : 3 ≤ Fintype.card (Fin 10)) hH
  have hcard10 : Fintype.card (Fin 10) = 10 := Fintype.card_fin 10
  let f : Fin 10 ≃ Fin 10 := (Fin.castOrderIso hcard10).toEquiv.symm.trans e
  have hf_adj : ∀ i : Fin 10, petersenGraph.Adj (f i) (f (cycNext i)) := fun i => he _
  have hf_prev : ∀ i : Fin 10, petersenGraph.Adj (f i) (f (cycPrev i)) := fun i => by
    have h := hf_adj (cycPrev i)
    rw [cycNext_cycPrev] at h
    exact h.symm
  have hex_ch : ∀ i : Fin 10, ∃ j : Fin 10,
      petersenGraph.Adj (f i) (f j) ∧ j ≠ cycNext i ∧ j ≠ cycPrev i := by
    intro i
    have hdeg : (petersenGraph.neighborFinset (f i)).card = 3 := petersen_degree_three (f i)
    have h2le : ({f (cycNext i), f (cycPrev i)} : Finset (Fin 10)).card ≤ 2 :=
      Finset.card_le_two
    have hnot_sub : ¬petersenGraph.neighborFinset (f i) ⊆ {f (cycNext i), f (cycPrev i)} := by
      intro hsub
      have := Finset.card_le_card hsub
      omega
    obtain ⟨w, hw_nb, hw_not⟩ := Finset.not_subset.mp hnot_sub
    refine ⟨f.symm w, ?_, ?_, ?_⟩
    · rw [f.apply_symm_apply]
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp hw_nb
    · intro h
      apply hw_not
      simp [← h, f.apply_symm_apply]
    · intro h
      apply hw_not
      simp [← h, f.apply_symm_apply]
  choose ch hch_adj hch_ne_next hch_ne_prev using hex_ch
  have hno_dist2 : ∀ i : Fin 10, ¬petersenGraph.Adj (f i) (f (cycNext (cycNext i))) := by
    intro i hadj
    exact petersen_no_triangle (f i) (f (cycNext i)) (f (cycNext (cycNext i)))
      (hf_adj i) (hf_adj (cycNext i)) hadj
  have hno_dist3 : ∀ i : Fin 10,
      ¬petersenGraph.Adj (f i) (f (cycNext (cycNext (cycNext i)))) := by
    intro i hadj
    exact petersen_no_four_cycle (f i) (f (cycNext i)) (f (cycNext (cycNext i)))
      (f (cycNext (cycNext (cycNext i))))
      (fun h => fin10_ne_cycNext2 i (f.injective h))
      (fun h => fin10_cycNext_ne_cycNext3 i (f.injective h))
      (hf_adj i) (hf_adj (cycNext i)) (hf_adj (cycNext (cycNext i))) hadj.symm
  have hch_dist : ∀ i : Fin 10,
      ch i = ⟨(i.val + 4) % 10, Nat.mod_lt _ (by decide)⟩ ∨
      ch i = ⟨(i.val + 5) % 10, Nat.mod_lt _ (by decide)⟩ ∨
      ch i = ⟨(i.val + 6) % 10, Nat.mod_lt _ (by decide)⟩ := by
    intro i
    apply fin10_dist_4_5_6 i (ch i)
    · intro h; have := hch_adj i; rw [h] at this; exact petersenGraph.loopless.irrefl _ this
    · exact hch_ne_next i
    · exact hch_ne_prev i
    · intro h; exact hno_dist2 i (h ▸ hch_adj i)
    · intro h; exact hno_dist3 i (h ▸ hch_adj i)
    · intro h
      have hadj := (h ▸ hch_adj i).symm
      have h2 : cycNext (cycNext (cycPrev (cycPrev i))) = i := by
        rw [cycNext_cycPrev, cycNext_cycPrev]
      exact hno_dist2 (cycPrev (cycPrev i)) (h2.symm ▸ hadj)
    · intro h
      have hadj := (h ▸ hch_adj i).symm
      have h3 : cycNext (cycNext (cycNext (cycPrev (cycPrev (cycPrev i))))) = i := by
        rw [cycNext_cycPrev, cycNext_cycPrev, cycNext_cycPrev]
      exact hno_dist3 (cycPrev (cycPrev (cycPrev i))) (h3.symm ▸ hadj)
  have hch_unique : ∀ i j : Fin 10,
      petersenGraph.Adj (f i) (f j) → j ≠ cycNext i → j ≠ cycPrev i → j = ch i := by
    intro i j hadj h1 h2
    by_contra hne
    have h4 : ({f (cycNext i), f (cycPrev i), f (ch i), f j} : Finset (Fin 10)).card = 4 := by
      have hnp := fin10_cycNext_ne_cycPrev i
      have hne_cn := hch_ne_next i
      have hne_cp := hch_ne_prev i
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [f.injective.eq_iff, Ne.symm hne]
      · simp [f.injective.eq_iff, Ne.symm hne_cp, Ne.symm h2]
      · simp [f.injective.eq_iff, hnp, Ne.symm hne_cn, Ne.symm h1]
    have hsub : {f (cycNext i), f (cycPrev i), f (ch i), f j} ⊆
        petersenGraph.neighborFinset (f i) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [SimpleGraph.mem_neighborFinset]
      rcases hx with rfl | rfl | rfl | rfl
      · exact hf_adj i
      · exact hf_prev i
      · exact hch_adj i
      · exact hadj
    have hcard := Finset.card_le_card hsub
    rw [h4, SimpleGraph.card_neighborFinset_eq_degree, petersen_degree_three] at hcard
    omega
  have hch_invol : ∀ i : Fin 10, ch (ch i) = i := by
    intro i
    have h1 : i ≠ cycNext (ch i) := fun h => by
      have := congrArg cycPrev h
      rw [cycPrev_cycNext] at this
      exact hch_ne_prev i this.symm
    have h2 : i ≠ cycPrev (ch i) := fun h => by
      have := congrArg cycNext h
      rw [cycNext_cycPrev] at this
      exact hch_ne_next i this.symm
    exact (hch_unique (ch i) i (hch_adj i).symm h1 h2).symm
  let sh : Fin 10 → ℕ → Fin 10 := fun s k => ⟨(s.val + k) % 10, Nat.mod_lt _ (by decide)⟩
  have hsh_next : ∀ s k : ℕ, (hs : s < 10) →
      cycNext (sh ⟨s, hs⟩ k) = sh ⟨s, hs⟩ (k + 1) := by
    intro s k hs
    ext
    change ((s + k) % 10 + 1) % 10 = (s + (k + 1)) % 10
    rw [Nat.mod_add_mod, Nat.add_assoc]
  have hsh_adj : ∀ (s : Fin 10) (k : ℕ), petersenGraph.Adj (f (sh s k)) (f (sh s (k + 1))) := by
    intro s k
    have h := hf_adj (sh s k)
    rwa [hsh_next s.val k s.isLt] at h
  have hex_dist4 : ∃ s : Fin 10, ch s = sh s 4 := by
    rcases hch_dist 0 with h4 | h5 | h6
    · exact ⟨0, h4⟩
    · rcases hch_dist 1 with h14 | h15 | h16
      · exact ⟨1, h14⟩
      · exfalso
        have h5' : ch 0 = 5 := h5
        have h15' : ch 1 = 6 := h15
        have h_01 : petersenGraph.Adj (f 0) (f 1) := hf_adj 0
        have h_56 : petersenGraph.Adj (f 5) (f 6) := hf_adj 5
        have h_05 : petersenGraph.Adj (f 0) (f 5) := h5' ▸ hch_adj 0
        have h_16 : petersenGraph.Adj (f 1) (f 6) := h15' ▸ hch_adj 1
        exact petersen_no_four_cycle (f 0) (f 1) (f 6) (f 5)
          (fun h => absurd (f.injective h) (by decide))
          (fun h => absurd (f.injective h) (by decide))
          h_01 h_16 h_56.symm h_05.symm
      · refine ⟨7, ?_⟩
        have h16' : ch 1 = 7 := h16
        have h71 : ch 7 = 1 := by
          have := hch_invol 1
          rwa [h16'] at this
        rw [h71]; rfl
    · refine ⟨6, ?_⟩
      have h6' : ch 0 = 6 := h6
      have h60 : ch 6 = 0 := by
        have := hch_invol 0
        rwa [h6'] at this
      rw [h60]; rfl
  obtain ⟨s, hs4⟩ := hex_dist4
  have hsh_ne : ∀ a b : Fin 10, a ≠ b → f (sh s a.val) ≠ f (sh s b.val) :=
    fun a b hab heq => fin10_shift_ne s a b hab (f.injective heq)
  have hsh_add : ∀ a b : ℕ,
      (⟨((sh s a).val + b) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) = sh s (a + b) := by
    intro a b
    ext
    change ((s.val + a) % 10 + b) % 10 = (s.val + (a + b)) % 10
    rw [Nat.mod_add_mod, Nat.add_assoc]
  have h0_eq : sh s 0 = s := by ext; simp [sh, Nat.mod_eq_of_lt s.isLt]
  have h_04 : petersenGraph.Adj (f (sh s 0)) (f (sh s 4)) := by
    rw [h0_eq, ← hs4]; exact hch_adj s
  have hno_15 : ch (sh s 1) ≠ sh s 5 := by
    intro h15
    have hadj : petersenGraph.Adj (f (sh s 1)) (f (sh s 5)) := h15 ▸ hch_adj (sh s 1)
    exact petersen_no_four_cycle (f (sh s 0)) (f (sh s 1)) (f (sh s 5)) (f (sh s 4))
      (hsh_ne 0 5 (by decide)) (hsh_ne 1 4 (by decide))
      (hsh_adj s 0) hadj (hsh_adj s 4).symm h_04.symm
  have hno_59 : ch (sh s 5) ≠ sh s 9 := by
    intro h59
    have hadj : petersenGraph.Adj (f (sh s 5)) (f (sh s 9)) := h59 ▸ hch_adj (sh s 5)
    have h90 : petersenGraph.Adj (f (sh s 9)) (f (sh s 0)) := by
      have h := hsh_adj s 9
      have h10 : sh s 10 = sh s 0 := by ext; simp [sh]
      rwa [h10] at h
    exact petersen_no_four_cycle (f (sh s 4)) (f (sh s 5)) (f (sh s 9)) (f (sh s 0))
      (hsh_ne 4 9 (by decide)) (hsh_ne 5 0 (by decide))
      (hsh_adj s 4) hadj h90 h_04
  have h5_opts : ch (sh s 5) = sh s 9 ∨ ch (sh s 5) = sh s 0 ∨ ch (sh s 5) = sh s 1 := by
    have h := hch_dist (sh s 5)
    simp only [hsh_add] at h
    have h10 : sh s 10 = sh s 0 := by ext; simp [sh]
    have h11 : sh s 11 = sh s 1 := by ext; simp [sh, Nat.add_mod]
    simpa [h10, h11] using h
  rcases h5_opts with h59 | h50 | h51
  · exact hno_59 h59
  · have := hch_invol (sh s 5)
    rw [h50, h0_eq, hs4] at this
    exact hsh_ne 4 5 (by decide) (congrArg f this)
  · have := hch_invol (sh s 5)
    rw [h51] at this
    exact hno_15 this

private theorem petersen_cut4_lbl_invariant :
    ∀ a b : Fin 10, a ∉ ({1, 3, 5, 9} : Finset (Fin 10)) →
      b ∉ ({1, 3, 5, 9} : Finset (Fin 10)) → petersenGraph.Adj a b →
      (if a = 0 ∨ a = 4 then (0 : Fin 3) else if a = 2 ∨ a = 7 then 1 else 2) =
      (if b = 0 ∨ b = 4 then (0 : Fin 3) else if b = 2 ∨ b = 7 then 1 else 2) := by
  decide

/-- Explicit 4-cut `S = {1, 3, 5, 9}` on the Petersen graph leaving 3 components
`{0, 4}`, `{2, 7}`, `{6, 8}`, proving `τ(Petersen) ≤ 4/3`. -/
theorem petersen_toughness_le_four_thirds {t : ℚ} (hT : IsTough petersenGraph t) :
    t ≤ 4 / 3 := by
  let S : Finset (Fin 10) := {1, 3, 5, 9}
  have hcardS : S.card = 4 := by decide
  let lbl : ↑(S : Set (Fin 10))ᶜ → Fin 3 := fun v =>
    if v.1 = 0 ∨ v.1 = 4 then 0
    else if v.1 = 2 ∨ v.1 = 7 then 1
    else 2
  have hcomp_ge3 : 3 ≤ compAfterDelete petersenGraph S := by
    unfold compAfterDelete
    refine card_le_numComponents_of_adj_eq lbl (fun u v hadj =>
      petersen_cut4_lbl_invariant u.1 v.1 u.2 v.2 hadj) Finset.univ (fun b _ => ?_)
    fin_cases b
    · exact ⟨⟨0, by decide⟩, by decide⟩
    · exact ⟨⟨2, by decide⟩, by decide⟩
    · exact ⟨⟨6, by decide⟩, by decide⟩
  have hsep : IsSeparatingSet petersenGraph S := by
    unfold IsSeparatingSet; omega
  have h := hT S hsep
  rw [hcardS] at h
  have hc3 : (3 : ℚ) ≤ (compAfterDelete petersenGraph S : ℚ) := by exact_mod_cast hcomp_ge3
  push_cast at h
  by_cases ht0 : t ≤ 0
  · linarith
  · push Not at ht0
    have : t * 3 ≤ t * (compAfterDelete petersenGraph S : ℚ) :=
      mul_le_mul_of_nonneg_left hc3 ht0.le
    linarith

/-- Explicit computable witness of 3 internally vertex-disjoint paths `(u-w0-v)`, `(u-u1-v1-v)`,
`(u-u2-v2-v)` between any two non-adjacent vertices `u, v` of the Petersen graph. -/
private def petNbs (u : Fin 10) : List (Fin 10) :=
  (List.finRange 10).filter (fun z => edgeListAdjBool petersenEdges u.val z.val)

private def petCommon (u v : Fin 10) : Fin 10 :=
  ((petNbs u).find? (fun w => edgeListAdjBool petersenEdges w.val v.val)).getD 0

private def petOtherNbs (u w : Fin 10) : List (Fin 10) :=
  (petNbs u).filter (fun z => z != w)

private def petMatchNb (x v : Fin 10) : Fin 10 :=
  ((petNbs v).find? (fun y => edgeListAdjBool petersenEdges x.val y.val)).getD 0

private theorem petersen_three_disjoint_paths :
    ∀ u v : Fin 10, u ≠ v → ¬petersenGraph.Adj u v →
      let w0 := petCommon u v
      let us := petOtherNbs u w0
      let u1 := us.getD 0 0
      let u2 := us.getD 1 0
      let v1 := petMatchNb u1 v
      let v2 := petMatchNb u2 v
      petersenGraph.Adj u w0 ∧ petersenGraph.Adj w0 v ∧
      petersenGraph.Adj u u1 ∧ petersenGraph.Adj u1 v1 ∧ petersenGraph.Adj v1 v ∧
      petersenGraph.Adj u u2 ∧ petersenGraph.Adj u2 v2 ∧ petersenGraph.Adj v2 v ∧
      w0 ≠ u1 ∧ w0 ≠ v1 ∧ w0 ≠ u2 ∧ w0 ≠ v2 ∧
      u1 ≠ u2 ∧ u1 ≠ v2 ∧ v1 ≠ u2 ∧ v1 ≠ v2 := by
  decide

/-- Petersen graph is 3-connected: deleting any `≤ 2` vertices leaves a connected graph
(certified via 3 explicit internally vertex-disjoint paths between every non-adjacent pair). -/
theorem petersen_three_connected (S : Finset (Fin 10)) (hS : S.card ≤ 2) :
    (petersenGraph.induce (S : Set (Fin 10))ᶜ).Connected := by
  have hne : Nonempty ↑(S : Set (Fin 10))ᶜ := by
    have hlt : S.card < (Finset.univ : Finset (Fin 10)).card := by simp; omega
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨⟨v, hv⟩⟩
  refine ⟨fun u v => ?_⟩
  by_cases huv : u = v
  · rw [huv]
  · by_cases hadj : petersenGraph.Adj u.1 v.1
    · exact SimpleGraph.Adj.reachable hadj
    · have hp := petersen_three_disjoint_paths u.1 v.1 (fun h => huv (Subtype.ext h)) hadj
      dsimp only at hp
      rcases hp with ⟨h1, h2, h3, h4, h5, h6, h7, h8,
        hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8⟩
      set w0 := petCommon u.1 v.1
      set u1 := (petOtherNbs u.1 w0).getD 0 0
      set u2 := (petOtherNbs u.1 w0).getD 1 0
      set v1 := petMatchNb u1 v.1
      set v2 := petMatchNb u2 v.1
      by_cases hw0 : w0 ∉ S
      · exact (SimpleGraph.Adj.reachable (v := (⟨w0, hw0⟩ : ↑(S : Set (Fin 10))ᶜ)) h1).trans
          (SimpleGraph.Adj.reachable h2)
      · push Not at hw0
        by_cases hp1 : u1 ∉ S ∧ v1 ∉ S
        · exact ((SimpleGraph.Adj.reachable (v := (⟨u1, hp1.1⟩ : ↑(S : Set (Fin 10))ᶜ)) h3).trans
            (SimpleGraph.Adj.reachable (v := (⟨v1, hp1.2⟩ : ↑(S : Set (Fin 10))ᶜ)) h4)).trans
            (SimpleGraph.Adj.reachable h5)
        · by_cases hp2 : u2 ∉ S ∧ v2 ∉ S
          · exact ((SimpleGraph.Adj.reachable (v := (⟨u2, hp2.1⟩ : ↑(S : Set (Fin 10))ᶜ)) h6).trans
              (SimpleGraph.Adj.reachable (v := (⟨v2, hp2.2⟩ : ↑(S : Set (Fin 10))ᶜ)) h7)).trans
              (SimpleGraph.Adj.reachable h8)
          · -- All three internally disjoint paths hit S ⇒ S contains 3 distinct vertices, contradicting |S| ≤ 2!
            exfalso
            have hex1 : ∃ x ∈ ({u1, v1} : Finset (Fin 10)), x ∈ S := by
              by_cases hu1 : u1 ∈ S
              · exact ⟨u1, by simp, hu1⟩
              · by_cases hv1 : v1 ∈ S
                · exact ⟨v1, by simp, hv1⟩
                · exact absurd ⟨hu1, hv1⟩ hp1
            have hex2 : ∃ y ∈ ({u2, v2} : Finset (Fin 10)), y ∈ S := by
              by_cases hu2 : u2 ∈ S
              · exact ⟨u2, by simp, hu2⟩
              · by_cases hv2 : v2 ∈ S
                · exact ⟨v2, by simp, hv2⟩
                · exact absurd ⟨hu2, hv2⟩ hp2
            obtain ⟨x, hx1, hxS⟩ := hex1
            obtain ⟨y, hy2, hyS⟩ := hex2
            have hwx : w0 ≠ x := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
              rcases hx1 with rfl | rfl <;> assumption
            have hwy : w0 ≠ y := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy2
              rcases hy2 with rfl | rfl <;> assumption
            have hxy : x ≠ y := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hy2
              rcases hx1 with rfl | rfl <;> rcases hy2 with rfl | rfl <;> assumption
            have hsub : {w0, x, y} ⊆ S := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            have h3 : ({w0, x, y} : Finset (Fin 10)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hxy]
              · simp [hwx, hwy]
            have := Finset.card_le_card hsub
            omega

/-- Computable 3-step witness for connectedness of `V \ ({v₀} ∪ N(v₀)) ≅ C_6` in Petersen. -/
private def petNonNbStep (v₀ x y : Fin 10) : List (Fin 10) :=
  let nonNbs := (List.finRange 10).filter (fun z =>
    z != v₀ && !edgeListAdjBool petersenEdges v₀.val z.val)
  match nonNbs.find? (fun z => edgeListAdjBool petersenEdges x.val z.val &&
      edgeListAdjBool petersenEdges z.val y.val) with
  | some z => [z]
  | none =>
    match nonNbs.find? (fun z₁ => edgeListAdjBool petersenEdges x.val z₁.val &&
        nonNbs.any (fun z₂ => edgeListAdjBool petersenEdges z₁.val z₂.val &&
          edgeListAdjBool petersenEdges z₂.val y.val)) with
    | some z₁ =>
      match nonNbs.find? (fun z₂ => edgeListAdjBool petersenEdges z₁.val z₂.val &&
          edgeListAdjBool petersenEdges z₂.val y.val) with
      | some z₂ => [z₁, z₂]
      | none => []
    | none => []

private def petC6ValidBool (v₀ x y : Fin 10) : Bool :=
  (x == y) || edgeListAdjBool petersenEdges x.val y.val ||
  match petNonNbStep v₀ x y with
  | [z] => (z != v₀) && !edgeListAdjBool petersenEdges v₀.val z.val &&
      edgeListAdjBool petersenEdges x.val z.val && edgeListAdjBool petersenEdges z.val y.val
  | [z₁, z₂] => (z₁ != v₀) && !edgeListAdjBool petersenEdges v₀.val z₁.val &&
      (z₂ != v₀) && !edgeListAdjBool petersenEdges v₀.val z₂.val &&
      edgeListAdjBool petersenEdges x.val z₁.val &&
      edgeListAdjBool petersenEdges z₁.val z₂.val &&
      edgeListAdjBool petersenEdges z₂.val y.val
  | _ => false

private theorem petersen_c6_conn_bool :
    ∀ v₀ x y : Fin 10,
      x ≠ v₀ → y ≠ v₀ → !edgeListAdjBool petersenEdges v₀.val x.val →
      !edgeListAdjBool petersenEdges v₀.val y.val →
      petC6ValidBool v₀ x y = true := by
  decide

private theorem petersen_c6_conn (v₀ x y : Fin 10)
    (hx0 : x ≠ v₀) (hy0 : y ≠ v₀) (hxna : ¬petersenGraph.Adj v₀ x) (hyna : ¬petersenGraph.Adj v₀ y) :
    x = y ∨ petersenGraph.Adj x y ∨
    (match petNonNbStep v₀ x y with
     | [z] => z ≠ v₀ ∧ ¬petersenGraph.Adj v₀ z ∧ petersenGraph.Adj x z ∧ petersenGraph.Adj z y
     | [z₁, z₂] => z₁ ≠ v₀ ∧ ¬petersenGraph.Adj v₀ z₁ ∧ z₂ ≠ v₀ ∧ ¬petersenGraph.Adj v₀ z₂ ∧
         petersenGraph.Adj x z₁ ∧ petersenGraph.Adj z₁ z₂ ∧ petersenGraph.Adj z₂ y
     | _ => False) := by
  have hxb : !edgeListAdjBool petersenEdges v₀.val x.val = true := by
    cases h : edgeListAdjBool petersenEdges v₀.val x.val
    · rfl
    · exact absurd (by simpa [petersenGraph, graphOfEdgeList, hx0.symm] using h) hxna
  have hyb : !edgeListAdjBool petersenEdges v₀.val y.val = true := by
    cases h : edgeListAdjBool petersenEdges v₀.val y.val
    · rfl
    · exact absurd (by simpa [petersenGraph, graphOfEdgeList, hy0.symm] using h) hyna
  have hv := petersen_c6_conn_bool v₀ x y hx0 hy0 hxb hyb
  have hadj_iff : ∀ a b : Fin 10, edgeListAdjBool petersenEdges a.val b.val = true ↔
      petersenGraph.Adj a b := fun _ _ => Iff.rfl
  dsimp only [petC6ValidBool] at hv
  simp only [Bool.or_eq_true, beq_iff_eq] at hv
  rcases hv with (rfl | hadj) | hstep
  · left; rfl
  · right; left; exact (hadj_iff x y).mp hadj
  · right; right
    cases hs : petNonNbStep v₀ x y with
    | nil => rw [hs] at hstep; cases hstep
    | cons z rest =>
      cases rest with
      | nil =>
        rw [hs] at hstep
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hstep
        refine ⟨hstep.1.1.1, fun ha => ?_, (hadj_iff x z).mp hstep.1.2, (hadj_iff z y).mp hstep.2⟩
        have := (hadj_iff v₀ z).mpr ha; rw [hstep.1.1.2] at this; cases this
      | cons z₂ rest2 =>
        cases rest2 with
        | nil =>
          rw [hs] at hstep
          simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hstep
          refine ⟨hstep.1.1.1.1.1.1, fun ha => ?_, hstep.1.1.1.1.2, fun hb => ?_,
            (hadj_iff x z).mp hstep.1.1.2, (hadj_iff z z₂).mp hstep.1.2, (hadj_iff z₂ y).mp hstep.2⟩
          · have := (hadj_iff v₀ z).mpr ha; rw [hstep.1.1.1.1.1.2] at this; cases this
          · have := (hadj_iff v₀ z₂).mpr hb; rw [hstep.1.1.1.2] at this; cases this
        | cons _ _ => rw [hs] at hstep; cases hstep

/-- **Theorem 2.1 (Petersen Exact Toughness)**: The 10-vertex Petersen graph is `(4/3)`-tough
(proved structurally from 3-regularity, girth `≥ 5`, `α ≤ 4`, and 3-connectivity). -/
theorem petersen_isTough_four_thirds : IsTough petersenGraph (4 / 3) := by
  intro S hS
  have hc_le_alpha : compAfterDelete petersenGraph S ≤ 4 := by
    obtain ⟨Isub, hIsub, hIcard⟩ :=
      exists_indepFinset_card_eq_numComponents (petersenGraph.induce (S : Set (Fin 10))ᶜ)
    let I : Finset (Fin 10) := Isub.map ⟨Subtype.val, Subtype.val_injective⟩
    have hI : IsIndepFinset petersenGraph I := by
      intro u hu v hv hadj
      rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
      rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
      exact hIsub u' hu' v' hv' hadj
    have h4 := petersen_alpha_le_four I hI
    rw [Finset.card_map] at h4
    rw [compAfterDelete, ← hIcard]
    exact h4
  suffices hnat : 4 * compAfterDelete petersenGraph S ≤ 3 * S.card by
    have hq : (4 : ℚ) * (compAfterDelete petersenGraph S : ℚ) ≤ 3 * (S.card : ℚ) := by
      exact_mod_cast hnat
    linarith
  by_cases h6 : 6 ≤ S.card
  · omega
  have hnb_edge : ∀ u v : Fin 10, petersenGraph.Adj u v →
      ((petersenGraph.neighborFinset u ∪ petersenGraph.neighborFinset v) \ {u, v}).card = 4 := by
    decide
  have hnb_pair_nonadj : ∀ u v : Fin 10, u ≠ v → ¬petersenGraph.Adj u v →
      5 ≤ (petersenGraph.neighborFinset u ∪ petersenGraph.neighborFinset v).card := by
    decide
  have hnb_triple_nonadj : ∀ u v w : Fin 10, u ≠ v → u ≠ w → v ≠ w →
      ¬petersenGraph.Adj u v → ¬petersenGraph.Adj u w → ¬petersenGraph.Adj v w →
      6 ≤ (petersenGraph.neighborFinset u ∪ petersenGraph.neighborFinset v ∪
        petersenGraph.neighborFinset w).card := by
    decide
  have hisol_nb : ∀ (c : (petersenGraph.induce (S : Set (Fin 10))ᶜ).ConnectedComponent)
      (v : Fin 10), (∀ x : ↑(S : Set (Fin 10))ᶜ, x ∈ c → x.1 = v) →
      petersenGraph.neighborFinset v ⊆ S := by
    intro c v hv w hw
    by_contra hwS
    have hadj : petersenGraph.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    obtain ⟨u0, hu0⟩ := c.nonempty_supp
    have hu0_eq : u0.1 = v := hv u0 hu0
    have hreach : (petersenGraph.induce (S : Set (Fin 10))ᶜ).Reachable u0 ⟨w, hwS⟩ :=
      SimpleGraph.Adj.reachable (by change petersenGraph.Adj u0.1 w; rw [hu0_eq]; exact hadj)
    have hmem : (⟨w, hwS⟩ : ↑(S : Set (Fin 10))ᶜ) ∈ c := by
      change (petersenGraph.induce (S : Set (Fin 10))ᶜ).connectedComponentMk ⟨w, hwS⟩ = c
      rw [← hu0]
      exact (SimpleGraph.ConnectedComponent.sound hreach).symm
    have hwv := hv ⟨w, hwS⟩ hmem
    exact petersenGraph.loopless.irrefl v (hwv ▸ hadj)
  have hS_ge3 : 3 ≤ S.card := by
    by_contra hlt3
    have hconn := petersen_three_connected S (by omega)
    have h1 := numComponents_eq_one_of_connected hconn
    unfold IsSeparatingSet compAfterDelete at hS
    omega
  classical
  let H := petersenGraph.induce (S : Set (Fin 10))ᶜ
  have hcomp_eq : compAfterDelete petersenGraph S = Fintype.card H.ConnectedComponent := by
    unfold compAfterDelete; exact numComponents_eq_fintype_card H
  have hsum_comp : ∑ c : H.ConnectedComponent, Fintype.card ↥c = 10 - S.card := by
    let e : (Σ c : H.ConnectedComponent, ↥c) ≃ ↑(S : Set (Fin 10))ᶜ :=
      { toFun := fun p => p.2.1
        invFun := fun v => ⟨H.connectedComponentMk v, ⟨v, rfl⟩⟩
        left_inv := by rintro ⟨c, ⟨v, hv⟩⟩; have hc : H.connectedComponentMk v = c := hv; subst hc; rfl
        right_inv := fun _ => rfl }
    have h1 := Fintype.card_congr e
    rw [Fintype.card_sigma] at h1
    have h2 : Fintype.card ↑(S : Set (Fin 10))ᶜ = 10 - S.card := by
      simpa using card_compl_set_finset S
    omega
  let c1Set := Finset.univ.filter (fun c : H.ConnectedComponent => Fintype.card ↥c = 1)
  have hcomp_pos : ∀ c : H.ConnectedComponent, 1 ≤ Fintype.card ↥c := fun c => by
    obtain ⟨v, hv⟩ := c.nonempty_supp
    exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
  have hsum_lb : c1Set.card + 2 * (Fintype.card H.ConnectedComponent - c1Set.card) ≤ 10 - S.card := by
    have hpart : ∀ c : H.ConnectedComponent,
        (if Fintype.card ↥c = 1 then 1 else 2) ≤ Fintype.card ↥c := by
      intro c; have := hcomp_pos c; split_ifs <;> omega
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset H.ConnectedComponent))
      fun c _ => hpart c
    rw [hsum_comp] at hsum
    have hsplit : ∑ c : H.ConnectedComponent, (if Fintype.card ↥c = 1 then 1 else 2) =
        c1Set.card + 2 * (Fintype.card H.ConnectedComponent - c1Set.card) := by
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
    omega
  have hisol_vert : ∀ c ∈ c1Set, ∃ v : Fin 10,
      v ∉ S ∧ petersenGraph.neighborFinset v ⊆ S ∧
      ∀ x : ↑(S : Set (Fin 10))ᶜ, x ∈ c ↔ x.1 = v := by
    intro c hc
    simp only [c1Set, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp hc
    refine ⟨u.1.1, u.1.2, ?_, fun x => ?_⟩
    · refine hisol_nb c u.1.1 (fun x hx => congrArg Subtype.val (congrArg Subtype.val (hu ⟨x, hx⟩)))
    · constructor
      · intro hx; exact congrArg Subtype.val (congrArg Subtype.val (hu ⟨x, hx⟩))
      · intro heq; have hx : x = u.1 := Subtype.ext heq; rw [hx]; exact u.2
  by_cases hS3 : S.card = 3
  · suffices hle2 : Fintype.card H.ConnectedComponent ≤ 2 by rw [hcomp_eq]; omega
    by_contra hge3
    push Not at hge3
    by_cases hc1 : 1 ≤ c1Set.card
    · obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < c1Set.card)
      obtain ⟨v, hvS, hNsub, _⟩ := hisol_vert c₀ hc₀
      have hSeq : S = petersenGraph.neighborFinset v := by
        refine (Finset.eq_of_subset_of_card_le hNsub ?_).symm
        rw [SimpleGraph.card_neighborFinset_eq_degree, petersen_degree_three, hS3]
      have hmemS_iff : ∀ z : Fin 10, z ∈ S ↔ petersenGraph.Adj v z := fun z => by
        rw [hSeq, SimpleGraph.mem_neighborFinset]
      have hnonv_ne : ∃ w₀ : ↑(S : Set (Fin 10))ᶜ, w₀.1 ≠ v := by
        have hlt : ({v} ∪ S : Finset (Fin 10)).card < 10 := by
          have := Finset.card_union_le {v} S
          rw [Finset.card_singleton, hS3] at this
          omega
        have hlt' : ({v} ∪ S : Finset (Fin 10)).card < (Finset.univ : Finset (Fin 10)).card := by
          simpa using hlt
        obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
        simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hw
        exact ⟨⟨w, hw.2⟩, hw.1⟩
      obtain ⟨w₀, hw₀_ne⟩ := hnonv_ne
      have hcover : ∀ x : ↑(S : Set (Fin 10))ᶜ,
          ∃ t ∈ ({⟨v, hvS⟩, w₀} : Finset ↑(S : Set (Fin 10))ᶜ), H.Reachable x t := by
        intro x
        by_cases hxv : x.1 = v
        · have hx_eq : x = ⟨v, hvS⟩ := Subtype.ext hxv
          exact ⟨⟨v, hvS⟩, by simp, hx_eq ▸ SimpleGraph.Reachable.refl _⟩
        · refine ⟨w₀, by simp, ?_⟩
          have hxna : ¬petersenGraph.Adj v x.1 := fun h => x.2 ((hmemS_iff x.1).mpr h)
          have hwna : ¬petersenGraph.Adj v w₀.1 := fun h => w₀.2 ((hmemS_iff w₀.1).mpr h)
          have hc6 := petersen_c6_conn v x.1 w₀.1 hxv hw₀_ne hxna hwna
          rcases hc6 with heq | hadj | hstep
          · exact (Subtype.ext heq) ▸ SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable hadj
          · cases hs : petNonNbStep v x.1 w₀.1 with
            | nil => rw [hs] at hstep; exact hstep.elim
            | cons z rest =>
              cases rest with
              | nil =>
                rw [hs] at hstep
                have hzS : z ∉ S := fun hz => hstep.2.1 ((hmemS_iff z).mp hz)
                exact (SimpleGraph.Adj.reachable (v := (⟨z, hzS⟩ : ↑(S : Set (Fin 10))ᶜ)) hstep.2.2.1).trans
                  (SimpleGraph.Adj.reachable hstep.2.2.2)
              | cons z₂ rest2 =>
                cases rest2 with
                | nil =>
                  rw [hs] at hstep
                  have hz1S : z ∉ S := fun hz => hstep.2.1 ((hmemS_iff z).mp hz)
                  have hz2S : z₂ ∉ S := fun hz => hstep.2.2.2.1 ((hmemS_iff z₂).mp hz)
                  exact ((SimpleGraph.Adj.reachable (v := (⟨z, hz1S⟩ : ↑(S : Set (Fin 10))ᶜ)) hstep.2.2.2.2.1).trans
                    (SimpleGraph.Adj.reachable (v := (⟨z₂, hz2S⟩ : ↑(S : Set (Fin 10))ᶜ)) hstep.2.2.2.2.2.1)).trans
                    (SimpleGraph.Adj.reachable hstep.2.2.2.2.2.2)
                | cons _ _ => rw [hs] at hstep; exact hstep.elim
      have hle := numComponents_le_card_of_cover (G := H) {⟨v, hvS⟩, w₀} hcover
      rw [numComponents_eq_fintype_card] at hle
      have h2 := Finset.card_le_two (a := (⟨v, hvS⟩ : ↑(S : Set (Fin 10))ᶜ)) (b := w₀)
      omega
    · have hex_c2 : ∃ c : H.ConnectedComponent, Fintype.card ↥c = 2 := by
        by_contra hall
        push Not at hall
        have hge3_each : ∀ c : H.ConnectedComponent, 3 ≤ Fintype.card ↥c := by
          intro c
          have h1 := hcomp_pos c
          have hne1 : Fintype.card ↥c ≠ 1 := by
            intro h
            have : c ∈ c1Set := by simp [c1Set, h]
            have := Finset.card_pos.mpr ⟨c, this⟩
            omega
          have hne2 := hall c
          omega
        have hsum3 : 3 * Fintype.card H.ConnectedComponent ≤ ∑ c : H.ConnectedComponent, Fintype.card ↥c := by
          calc 3 * Fintype.card H.ConnectedComponent
              = ∑ _c : H.ConnectedComponent, 3 := by simp [mul_comm]
            _ ≤ ∑ c : H.ConnectedComponent, Fintype.card ↥c := Finset.sum_le_sum fun c _ => hge3_each c
        omega
      obtain ⟨c₂, hc₂⟩ := hex_c2
      have hcard_univ2 : (Finset.univ : Finset ↥c₂).card = 2 := by rw [Finset.card_univ]; exact hc₂
      obtain ⟨a, b, hab_ne, huniv2⟩ := Finset.card_eq_two.mp hcard_univ2
      have hcelem : ∀ x : ↥c₂, x = a ∨ x = b := fun x => by
        have hx : x ∈ ({a, b} : Finset ↥c₂) := by rw [← huniv2]; exact Finset.mem_univ x
        simpa using hx
      have hab_adj : petersenGraph.Adj a.1.1 b.1.1 := by
        have hreach : H.Reachable a.1 b.1 :=
          SimpleGraph.ConnectedComponent.exact (a.2.trans b.2.symm)
        obtain ⟨p⟩ := hreach
        have hne : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne (fun h => hab_ne (Subtype.ext h))
        have hsnd_mem : p.snd ∈ c₂ := by
          change H.connectedComponentMk p.snd = c₂
          exact (SimpleGraph.ConnectedComponent.sound (p.adj_snd hne).reachable).symm.trans a.2
        rcases hcelem ⟨p.snd, hsnd_mem⟩ with h1 | h2
        · have : p.snd = a.1 := congrArg Subtype.val h1
          exact absurd (this ▸ p.adj_snd hne) (H.loopless.irrefl _)
        · have : p.snd = b.1 := congrArg Subtype.val h2
          exact this ▸ p.adj_snd hne
      have hnb_sub : (petersenGraph.neighborFinset a.1.1 ∪ petersenGraph.neighborFinset b.1.1) \
          {a.1.1, b.1.1} ⊆ S := by
        intro w hw
        simp only [Finset.mem_sdiff, Finset.mem_union, SimpleGraph.mem_neighborFinset,
          Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        by_contra hwS
        have hreach : H.Reachable a.1 ⟨w, hwS⟩ ∨ H.Reachable b.1 ⟨w, hwS⟩ := by
          rcases hw.1 with ha | hb
          · exact Or.inl (SimpleGraph.Adj.reachable ha)
          · exact Or.inr (SimpleGraph.Adj.reachable hb)
        have hw_mem : (⟨w, hwS⟩ : ↑(S : Set (Fin 10))ᶜ) ∈ c₂ := by
          change H.connectedComponentMk ⟨w, hwS⟩ = c₂
          rcases hreach with hr | hr
          · rw [← a.2]; exact (SimpleGraph.ConnectedComponent.sound hr).symm
          · rw [← b.2]; exact (SimpleGraph.ConnectedComponent.sound hr).symm
        rcases hcelem ⟨⟨w, hwS⟩, hw_mem⟩ with h1 | h2
        · exact hw.2.1 (congrArg Subtype.val (congrArg Subtype.val h1))
        · exact hw.2.2 (congrArg Subtype.val (congrArg Subtype.val h2))
      have h4 := hnb_edge a.1.1 b.1.1 hab_adj
      have hle := Finset.card_le_card hnb_sub
      omega
  · suffices hle3 : Fintype.card H.ConnectedComponent ≤ 3 by rw [hcomp_eq]; omega
    by_contra hge4
    push Not at hge4
    have hcomp4 : Fintype.card H.ConnectedComponent = 4 := by rw [← hcomp_eq]; omega
    by_cases hS4 : S.card = 4
    · have hc1_ge2 : 2 ≤ c1Set.card := by omega
      obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ := Finset.one_lt_card.mp (by omega : 1 < c1Set.card)
      obtain ⟨u, huS, huN, hu_iff⟩ := hisol_vert c₁ hc₁
      obtain ⟨v, hvS, hvN, hv_iff⟩ := hisol_vert c₂ hc₂
      have huv_ne : u ≠ v := by
        intro heq
        have h1 : (⟨u, huS⟩ : ↑(S : Set (Fin 10))ᶜ) ∈ c₁ := (hu_iff _).mpr rfl
        have h2 : (⟨u, huS⟩ : ↑(S : Set (Fin 10))ᶜ) ∈ c₂ := (hv_iff _).mpr heq
        exact hcne (h1.symm.trans h2)
      have huv_na : ¬petersenGraph.Adj u v := fun hadj =>
        hvS (huN ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj))
      have h5 := hnb_pair_nonadj u v huv_ne huv_na
      have hsub : petersenGraph.neighborFinset u ∪ petersenGraph.neighborFinset v ⊆ S :=
        Finset.union_subset huN hvN
      have hle := Finset.card_le_card hsub
      omega
    · have hS5 : S.card = 5 := by omega
      have hc1_ge3 : 3 ≤ c1Set.card := by omega
      obtain ⟨c₁, hc₁, c₂, hc₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < c1Set.card)
      have hrem_pos : 0 < (c1Set \ {c₁, c₂}).card := by
        have hle2 : ({c₁, c₂} : Finset H.ConnectedComponent).card ≤ 2 := Finset.card_le_two
        have := Finset.card_sdiff_add_card_inter c1Set {c₁, c₂}
        have hinter : (c1Set ∩ {c₁, c₂}).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans hle2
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
      have hna_uv : ¬petersenGraph.Adj u v := fun h => hvS (huN ((SimpleGraph.mem_neighborFinset _ _ _).mpr h))
      have hna_uw : ¬petersenGraph.Adj u w := fun h => hwS (huN ((SimpleGraph.mem_neighborFinset _ _ _).mpr h))
      have hna_vw : ¬petersenGraph.Adj v w := fun h => hwS (hvN ((SimpleGraph.mem_neighborFinset _ _ _).mpr h))
      have h6 := hnb_triple_nonadj u v w hne_uv hne_uw hne_vw hna_uv hna_uw hna_vw
      have hsub : petersenGraph.neighborFinset u ∪ petersenGraph.neighborFinset v ∪
          petersenGraph.neighborFinset w ⊆ S :=
        Finset.union_subset (Finset.union_subset huN hvN) hwN
      have hle := Finset.card_le_card hsub
      omega

end ChvatalErdosAndPetersen

/-! ## Theorem 2.3: Unconditional 7-Vertex Gadget Barrier & BBV Gadgets `M`, `L` -/

section GadgetBarrier

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of connected components of `H - S₀` that avoid both port vertices `u` and `v`. -/
noncomputable def omegaPrime (H : SimpleGraph V) (u v : V) (S₀ : Finset V) : ℕ :=
  Nat.card {c : (H.induce (S₀ : Set V)ᶜ).ConnectedComponent |
    ∀ x : ↑(S₀ : Set V)ᶜ, x ∈ c → x.1 ≠ u ∧ x.1 ≠ v}

/-- BBV's interior toughness condition on a two-port gadget `(H, u, v)`: every cut `S₀` creating
`ω' ≥ 1` interior components satisfies `|S₀| ≥ 2 * ω'`. -/
def BBVInteriorCutCond (H : SimpleGraph V) (u v : V) : Prop :=
  ∀ S₀ : Finset V, 1 ≤ omegaPrime H u v S₀ → 2 * omegaPrime H u v S₀ ≤ S₀.card

/-- Universal lower bound on `omegaPrime H u v S₀`: any edge-invariant labeling `f : S₀ᶜ → β`
that sends `u, v` (if surviving) outside `T : Finset β` and hits every `b ∈ T` certifies
`T.card ≤ omegaPrime H u v S₀`. -/
theorem card_le_omegaPrime_of_adj_eq {β : Type*} [DecidableEq β]
    {H : SimpleGraph V} {u v : V} {S₀ : Finset V}
    (f : ↑(S₀ : Set V)ᶜ → β)
    (hf : ∀ x y, (H.induce (S₀ : Set V)ᶜ).Adj x y → f x = f y)
    (T : Finset β)
    (havoid : ∀ x : ↑(S₀ : Set V)ᶜ, (x.1 = u ∨ x.1 = v) → f x ∉ T)
    (hT : ∀ b ∈ T, ∃ x : ↑(S₀ : Set V)ᶜ, f x = b) :
    T.card ≤ omegaPrime H u v S₀ := by
  classical
  let H' := H.induce (S₀ : Set V)ᶜ
  let goodSet := Finset.univ.filter (fun c : H'.ConnectedComponent =>
    ∀ x : ↑(S₀ : Set V)ᶜ, x ∈ c → x.1 ≠ u ∧ x.1 ≠ v)
  have hom_eq : omegaPrime H u v S₀ = goodSet.card := by
    unfold omegaPrime
    rw [Nat.card_eq_fintype_card]
    convert Fintype.card_ofFinset
      (p := {c : H'.ConnectedComponent | ∀ x : ↑(S₀ : Set V)ᶜ, x ∈ c → x.1 ≠ u ∧ x.1 ≠ v})
      goodSet (by intro c; simp [goodSet])
  rw [hom_eq]
  let g : H'.ConnectedComponent → β :=
    SimpleGraph.ConnectedComponent.lift f (fun _ _ w _ => eq_of_reachable_of_adj_eq f hf ⟨w⟩)
  have hsub : T ⊆ goodSet.image g := by
    intro b hb
    obtain ⟨x, hfx⟩ := hT b hb
    refine Finset.mem_image.mpr ⟨H'.connectedComponentMk x, ?_, hfx⟩
    simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and]
    intro y hy
    have hreach : H'.Reachable y x := SimpleGraph.ConnectedComponent.exact hy
    have hfy : f y = b := (eq_of_reachable_of_adj_eq f hf hreach).trans hfx
    exact ⟨fun hyu => havoid y (Or.inl hyu) (hfy ▸ hb),
           fun hyv => havoid y (Or.inr hyv) (hfy ▸ hb)⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Bound `omegaPrime H u v S₀ + S₀.card ≤ Fintype.card V`. -/
theorem omegaPrime_add_card_le (H : SimpleGraph V) (u v : V) (S₀ : Finset V) :
    omegaPrime H u v S₀ + S₀.card ≤ Fintype.card V := by
  classical
  let H' := H.induce (S₀ : Set V)ᶜ
  let goodSet := Finset.univ.filter (fun c : H'.ConnectedComponent =>
    ∀ x : ↑(S₀ : Set V)ᶜ, x ∈ c → x.1 ≠ u ∧ x.1 ≠ v)
  have hom_eq : omegaPrime H u v S₀ = goodSet.card := by
    unfold omegaPrime
    rw [Nat.card_eq_fintype_card]
    convert Fintype.card_ofFinset
      (p := {c : H'.ConnectedComponent | ∀ x : ↑(S₀ : Set V)ᶜ, x ∈ c → x.1 ≠ u ∧ x.1 ≠ v})
      goodSet (by intro c; simp [goodSet])
  rw [hom_eq]
  have h1 : goodSet.card ≤ Fintype.card H'.ConnectedComponent := by
    simpa [goodSet] using Finset.card_filter_le (Finset.univ : Finset H'.ConnectedComponent) _
  have h2 : Fintype.card H'.ConnectedComponent ≤ Fintype.card ↑(S₀ : Set V)ᶜ := by
    rw [← numComponents_eq_fintype_card]
    have hcov := numComponents_le_card_of_cover (G := H') Finset.univ
      (fun x => ⟨x, Finset.mem_univ x, SimpleGraph.Reachable.refl x⟩)
    simpa using hcov
  have h3 : Fintype.card ↑(S₀ : Set V)ᶜ = Fintype.card V - S₀.card := card_compl_set_finset S₀
  have hS_le : S₀.card ≤ Fintype.card V := Finset.card_le_univ S₀
  omega

omit [Fintype V] [DecidableEq V] in
/-- Transport `omegaPrime` across a graph isomorphism `e : H₁ ≃g H₂`. -/
theorem omegaPrime_iso {W : Type*} [Fintype W] [DecidableEq W]
    {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (e : H₁ ≃g H₂)
    (u v : V) (S₀ : Finset V) :
    omegaPrime H₂ (e u) (e v) (S₀.map e.toEquiv.toEmbedding) = omegaPrime H₁ u v S₀ := by
  classical
  let S₂ := S₀.map e.toEquiv.toEmbedding
  have he_mem : ∀ x : V, e x ∉ S₂ ↔ x ∉ S₀ := fun x => by
    simp only [S₂, Finset.mem_map, Equiv.coe_toEmbedding, not_exists, not_and]
    exact ⟨fun h hx => h x hx rfl, fun h x' hx' heq => h (e.injective heq ▸ hx')⟩
  have he_mem_symm : ∀ y : W, y ∉ S₂ ↔ e.symm y ∉ S₀ := fun y => by
    rw [← he_mem (e.symm y), e.apply_symm_apply]
  let e' : H₁.induce (S₀ : Set V)ᶜ ≃g H₂.induce (S₂ : Set W)ᶜ :=
    { toFun := fun x => ⟨e x.1, (he_mem x.1).mpr x.2⟩
      invFun := fun y => ⟨e.symm y.1, (he_mem_symm y.1).mp y.2⟩
      left_inv := fun ⟨x, _⟩ => by ext; exact e.symm_apply_apply x
      right_inv := fun ⟨y, _⟩ => by ext; exact e.apply_symm_apply y
      map_rel_iff' := fun {x y} => e.map_rel_iff }
  unfold omegaPrime
  let ceq := e'.connectedComponentEquiv
  refine Nat.card_congr
    { toFun := fun ⟨c₂, hc₂⟩ => ⟨ceq.symm c₂, fun x hx => ?_⟩
      invFun := fun ⟨c₁, hc₁⟩ => ⟨ceq c₁, fun y hy => ?_⟩
      left_inv := fun ⟨c₂, _⟩ => Subtype.ext (ceq.apply_symm_apply c₂)
      right_inv := fun ⟨c₁, _⟩ => Subtype.ext (ceq.symm_apply_apply c₁) }
  · have hmem : e' x ∈ c₂ := by
      have : ceq ((H₁.induce (S₀ : Set V)ᶜ).connectedComponentMk x) =
          (H₂.induce (S₂ : Set W)ᶜ).connectedComponentMk (e' x) := rfl
      change (H₂.induce (S₂ : Set W)ᶜ).connectedComponentMk (e' x) = c₂
      rw [← this]
      have hx' : (H₁.induce (S₀ : Set V)ᶜ).connectedComponentMk x = ceq.symm c₂ := hx
      rw [hx', ceq.apply_symm_apply]
    have ⟨h1, h2⟩ := hc₂ (e' x) hmem
    exact ⟨fun h => h1 (congrArg e h), fun h => h2 (congrArg e h)⟩
  · have hmem : e'.symm y ∈ c₁ := by
      have : ceq ((H₁.induce (S₀ : Set V)ᶜ).connectedComponentMk (e'.symm y)) =
          (H₂.induce (S₂ : Set W)ᶜ).connectedComponentMk (e' (e'.symm y)) := rfl
      rw [e'.apply_symm_apply] at this
      have hy' : (H₂.induce (S₂ : Set W)ᶜ).connectedComponentMk y = ceq c₁ := hy
      exact ceq.injective (this.trans hy')
    have ⟨h1, h2⟩ := hc₁ (e'.symm y) hmem
    refine ⟨fun h => h1 ?_, fun h => h2 ?_⟩
    · change e.symm y.1 = u; rw [h, e.symm_apply_apply]
    · change e.symm y.1 = v; rw [h, e.symm_apply_apply]

/-! ### Closed Finite Helpers for Theorem 2.3 Case Analysis -/

private theorem hasHamPath_of_chain3 {H : SimpleGraph (Fin 3)}
    (h02 : H.Adj 0 2) (h21 : H.Adj 2 1) : HasHamiltonianPathBetween H 0 1 := by
  refine ⟨.cons h02 (.cons h21 .nil), ?_⟩
  rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨SimpleGraph.Walk.IsPath.mk' ?_, rfl⟩
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
  decide

private theorem hasHamPath_of_chain4 {H : SimpleGraph (Fin 4)} {a b : Fin 4}
    (hnd : [0, a, b, 1].Nodup) (h1 : H.Adj 0 a) (h2 : H.Adj a b) (h3 : H.Adj b 1) :
    HasHamiltonianPathBetween H 0 1 := by
  refine ⟨.cons h1 (.cons h2 (.cons h3 .nil)), ?_⟩
  rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq]
  exact ⟨SimpleGraph.Walk.IsPath.mk' hnd, rfl⟩

private theorem hasHamPath_of_chain5 {H : SimpleGraph (Fin 5)} {a b c : Fin 5}
    (hnd : [0, a, b, c, 1].Nodup)
    (h1 : H.Adj 0 a) (h2 : H.Adj a b) (h3 : H.Adj b c) (h4 : H.Adj c 1) :
    HasHamiltonianPathBetween H 0 1 := by
  refine ⟨.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))), ?_⟩
  rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq]
  exact ⟨SimpleGraph.Walk.IsPath.mk' hnd, rfl⟩

private theorem hasHamPath_of_chain6 {H : SimpleGraph (Fin 6)} {a b c d : Fin 6}
    (hnd : [0, a, b, c, d, 1].Nodup)
    (h1 : H.Adj 0 a) (h2 : H.Adj a b) (h3 : H.Adj b c) (h4 : H.Adj c d) (h5 : H.Adj d 1) :
    HasHamiltonianPathBetween H 0 1 := by
  refine ⟨.cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 .nil)))), ?_⟩
  rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq]
  exact ⟨SimpleGraph.Walk.IsPath.mk' hnd, rfl⟩

private theorem hasHamPath_of_chain7 {H : SimpleGraph (Fin 7)} {a b c d e : Fin 7}
    (hnd : [0, a, b, c, d, e, 1].Nodup)
    (h1 : H.Adj 0 a) (h2 : H.Adj a b) (h3 : H.Adj b c)
    (h4 : H.Adj c d) (h5 : H.Adj d e) (h6 : H.Adj e 1) :
    HasHamiltonianPathBetween H 0 1 := by
  refine ⟨.cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 .nil))))), ?_⟩
  rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq]
  exact ⟨SimpleGraph.Walk.IsPath.mk' hnd, rfl⟩

/-- Polymorphic single-component isolation helper: certifies `1 ≤ omegaPrime H u v S₀`. -/
private theorem one_le_omegaPrime_of_isolated {H : SimpleGraph V} {u v : V} {S₀ : Finset V}
    (A : Finset V) (hAne : A.Nonempty) (hAdisj : Disjoint A S₀)
    (hA01 : u ∉ A ∧ v ∉ A)
    (hsep : ∀ a ∈ A, ∀ b : V, b ∉ S₀ → H.Adj a b → b ∈ A) :
    1 ≤ omegaPrime H u v S₀ := by
  let f : ↑(S₀ : Set V)ᶜ → Bool := fun x => decide (x.1 ∈ A)
  have hf : ∀ x y, (H.induce (S₀ : Set V)ᶜ).Adj x y → f x = f y := by
    intro x y hadj
    change H.Adj x.1 y.1 at hadj
    dsimp only [f]
    by_cases hx : x.1 ∈ A
    · have hy : y.1 ∈ A := hsep x.1 hx y.1 y.2 hadj
      simp [hx, hy]
    · by_cases hy : y.1 ∈ A
      · exact absurd (hsep y.1 hy x.1 x.2 hadj.symm) hx
      · simp [hx, hy]
  have hle := card_le_omegaPrime_of_adj_eq (H := H) (u := u) (v := v) (S₀ := S₀)
    f hf {true}
    (fun x hx hmem => by
      simp only [Finset.mem_singleton, f, decide_eq_true_eq] at hmem
      rcases hx with h0 | h1
      · exact hA01.1 (h0 ▸ hmem)
      · exact hA01.2 (h1 ▸ hmem))
    (fun b hb => by
      rw [Finset.mem_singleton.mp hb]
      obtain ⟨a, ha⟩ := hAne
      have haS : a ∉ S₀ := Finset.disjoint_left.mp hAdisj ha
      exact ⟨⟨a, haS⟩, by simp [f, ha]⟩)
  simpa using hle

/-- Polymorphic two-component isolation helper: certifies `2 ≤ omegaPrime H u v S₀`. -/
private theorem two_le_omegaPrime_of_two_isolated {H : SimpleGraph V} {u v : V} {S₀ : Finset V}
    (A B : Finset V) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAB : Disjoint A B) (hAS : Disjoint A S₀) (hBS : Disjoint B S₀)
    (hA01 : u ∉ A ∧ v ∉ A) (hB01 : u ∉ B ∧ v ∉ B)
    (hsepA : ∀ a ∈ A, ∀ y : V, y ∉ S₀ → H.Adj a y → y ∈ A)
    (hsepB : ∀ b ∈ B, ∀ y : V, y ∉ S₀ → H.Adj b y → y ∈ B) :
    2 ≤ omegaPrime H u v S₀ := by
  let f : ↑(S₀ : Set V)ᶜ → Fin 3 := fun x =>
    if x.1 ∈ A then 0 else if x.1 ∈ B then 1 else 2
  have hf : ∀ x y, (H.induce (S₀ : Set V)ᶜ).Adj x y → f x = f y := by
    intro x y hadj
    change H.Adj x.1 y.1 at hadj
    dsimp only [f]
    by_cases hxA : x.1 ∈ A
    · have hyA : y.1 ∈ A := hsepA x.1 hxA y.1 y.2 hadj
      simp [hxA, hyA]
    · by_cases hyA : y.1 ∈ A
      · exact absurd (hsepA y.1 hyA x.1 x.2 hadj.symm) hxA
      · by_cases hxB : x.1 ∈ B
        · have hyB : y.1 ∈ B := hsepB x.1 hxB y.1 y.2 hadj
          simp [hxA, hyA, hxB, hyB]
        · by_cases hyB : y.1 ∈ B
          · exact absurd (hsepB y.1 hyB x.1 x.2 hadj.symm) hxB
          · simp [hxA, hyA, hxB, hyB]
  have hle := card_le_omegaPrime_of_adj_eq (H := H) (u := u) (v := v) (S₀ := S₀)
    f hf {0, 1}
    (fun x hx hmem => by
      simp only [Finset.mem_insert, Finset.mem_singleton, f] at hmem
      rcases hx with h0 | h1
      · have h0A : x.1 ∉ A := h0 ▸ hA01.1
        have h0B : x.1 ∉ B := h0 ▸ hB01.1
        simp [h0A, h0B] at hmem
      · have h1A : x.1 ∉ A := h1 ▸ hA01.2
        have h1B : x.1 ∉ B := h1 ▸ hB01.2
        simp [h1A, h1B] at hmem)
    (fun b hb => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · obtain ⟨a, ha⟩ := hAne
        exact ⟨⟨a, Finset.disjoint_left.mp hAS ha⟩, by simp [f, ha]⟩
      · obtain ⟨b', hb'⟩ := hBne
        have hbA : b' ∉ A := Finset.disjoint_right.mp hAB hb'
        exact ⟨⟨b', Finset.disjoint_left.mp hBS hb'⟩, by simp [f, hbA, hb']⟩)
  simpa using hle

omit [DecidableEq V] in
/-- Transport any `V` of card `n ≥ 2` with `u ≠ v` to `Fin n` sending `u ↦ 0, v ↦ 1`. -/
private theorem exists_equiv_fin_ports {n : ℕ} (hn : 2 ≤ n) (hcard : Fintype.card V = n)
    {u v : V} (huv : u ≠ v) :
    ∃ e : V ≃ Fin n, e u = ⟨0, by omega⟩ ∧ e v = ⟨1, by omega⟩ := by
  let e0 : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap (e0 u) p0
  let e1 : V ≃ Fin n := e0.trans σ₁
  have he1u : e1 u = p0 := by simp [e1, σ₁]
  have he1v_ne : e1 v ≠ p0 := by
    rw [← he1u]; exact fun h => huv (e1.injective h.symm)
  have hp1_ne : p1 ≠ p0 := by
    intro h; have := congrArg Fin.val h; simp [p0, p1] at this
  let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (e1 v) p1
  refine ⟨e1.trans σ₂, ?_, ?_⟩
  · simp only [Equiv.trans_apply, he1u, σ₂]
    exact Equiv.swap_apply_of_ne_of_ne he1v_ne.symm hp1_ne.symm
  · simp only [Equiv.trans_apply, σ₂, Equiv.swap_apply_left]; rfl

-- Closed finite combinatorics helpers for Fin 5, Fin 6, Fin 7 nodup/membership checks:
private theorem fin5_W_exhaust (x y z : Fin 5)
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (w : Fin 5) :
    w = 0 ∨ w = 1 ∨ w = x ∨ w = y ∨ w = z := by
  revert x y z hx0 hx1 hy0 hy1 hz0 hz1 hxy hxz hyz w; decide

private theorem fin5_K3_third (x y : Fin 5) (hx : x ∈ ({2, 3, 4} : Finset (Fin 5)))
    (hy : y ∈ ({2, 3, 4} : Finset (Fin 5))) (hxy : x ≠ y) :
    ∃ z ∈ ({2, 3, 4} : Finset (Fin 5)), [0, x, z, y, 1].Nodup ∧ z ≠ x ∧ z ≠ y := by
  revert x y hx hy hxy; decide

private theorem fin5_sdiff_card (x : Fin 5) (hx : x ∈ ({2, 3, 4} : Finset (Fin 5))) :
    (({2, 3, 4} : Finset (Fin 5)) \ {x}).card = 2 ∧
    (0 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5)) \ {x} ∧
    (1 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5)) \ {x} := by
  revert x hx; decide

private theorem fin6_mem_W (w : Fin 6) :
    w ∈ ({2, 3, 4, 5} : Finset (Fin 6)) ↔ w ≠ 0 ∧ w ≠ 1 := by
  revert w; decide

private theorem fin6_nodup_perms (a b c d : Fin 6) (h : [0, a, b, c, d, 1].Nodup) :
    [0, b, c, d, a, 1].Nodup ∧ [0, c, d, a, b, 1].Nodup ∧ [0, d, a, b, c, 1].Nodup ∧
    [0, a, d, c, b, 1].Nodup ∧ [0, b, a, d, c, 1].Nodup ∧ [0, d, a, b, c, 1].Nodup ∧
    [0, a, b, d, c, 1].Nodup ∧ [0, c, d, b, a, 1].Nodup ∧
    Disjoint ({b} : Finset (Fin 6)) {d} ∧
    Disjoint ({b} : Finset (Fin 6)) {a, c} ∧ Disjoint ({d} : Finset (Fin 6)) {a, c} ∧
    ((0 : Fin 6) ∉ ({b} : Finset (Fin 6)) ∧ (1 : Fin 6) ∉ ({b} : Finset (Fin 6))) ∧
    ((0 : Fin 6) ∉ ({d} : Finset (Fin 6)) ∧ (1 : Fin 6) ∉ ({d} : Finset (Fin 6))) ∧
    Disjoint ({b, c, d} : Finset (Fin 6)) {a} ∧
    ((0 : Fin 6) ∉ ({b, c, d} : Finset (Fin 6)) ∧ (1 : Fin 6) ∉ ({b, c, d} : Finset (Fin 6))) ∧
    ((0 : Fin 6) ∉ ({a, b, c, d} : Finset (Fin 6)) ∧ (1 : Fin 6) ∉ ({a, b, c, d} : Finset (Fin 6))) ∧
    (∀ z : Fin 6, z = 0 ∨ z = 1 ∨ z = a ∨ z = b ∨ z = c ∨ z = d) := by
  revert a b c d h; decide

private theorem fin7_mem_W (w : Fin 7) :
    w ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)) ↔ w ≠ 0 ∧ w ≠ 1 := by
  revert w; decide

private theorem fin7_W_other (w : Fin 7) (hw : w ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7))) :
    ∃ x ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), x ≠ w := by
  revert w hw; decide

private theorem fin7_W_sdiff2_card (w x : Fin 7)
    (hw : w ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)))
    (hx : x ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7))) (hxw : x ≠ w) :
    ((({2, 3, 4, 5, 6} : Finset (Fin 7)) \ {x}) \ {w}).card = 3 := by
  revert w x hw hx hxw; decide

private theorem fin7_nodup_cover (a b c d e : Fin 7) (h : [0, a, b, c, d, e, 1].Nodup) :
    ∀ z : Fin 7, z = 0 ∨ z = 1 ∨ z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rcases h with ⟨⟨h0a, h0b, h0c, h0d, h0e, h01⟩, ⟨hab, hac, had, hae, ha1⟩,
    ⟨hbc, hbd, hbe, hb1⟩, ⟨hcd, hce, hc1⟩, ⟨hde, hd1⟩, he1, _⟩
  let f : Fin 7 → Fin 7 := fun k => match k.1 with
    | 0 => 0 | 1 => 1 | 2 => a | 3 => b | 4 => c | 5 => d | _ => e
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij <;>
      first | rfl | exact absurd hij ‹_› | exact absurd hij.symm ‹_›
  intro z
  obtain ⟨k, rfl⟩ := (Finite.injective_iff_surjective.mp hinj) z
  fin_cases k <;> dsimp only [f] <;> simp

private theorem fin7_nodup_c4_helpers (a b c d e : Fin 7) (h : [0, a, b, c, d, e, 1].Nodup) :
    a ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)) ∧ b ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)) ∧
    c ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)) ∧ d ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)) ∧
    e ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)) ∧
    [0, a, e, b, c, d, 1].Nodup ∧ [0, a, b, e, c, d, 1].Nodup ∧
    [0, a, b, c, e, d, 1].Nodup ∧ [0, a, b, d, c, e, 1].Nodup ∧
    [0, b, c, a, d, e, 1].Nodup ∧ [a, b, c, d].Nodup ∧
    b ≠ d ∧ b ≠ e ∧ d ≠ e ∧ a ≠ c ∧ a ≠ e ∧ c ≠ e ∧
    (∀ z ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e) := by
  have hall := fin7_nodup_cover a b c d e h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rcases h with ⟨⟨h0a, h0b, h0c, h0d, h0e, _⟩, ⟨hab, hac, had, hae, ha1⟩,
    ⟨hbc, hbd, hbe, hb1⟩, ⟨hcd, hce, hc1⟩, ⟨hde, hd1⟩, he1, _⟩
  have hmem : ∀ x : Fin 7, 0 ≠ x → x ≠ 1 → x ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)) :=
    fun x h0 h1 => (fin7_mem_W x).mpr ⟨Ne.symm h0, h1⟩
  refine ⟨hmem a h0a ha1, hmem b h0b hb1, hmem c h0c hc1, hmem d h0d hd1, hmem e h0e he1,
    ?_, ?_, ?_, ?_, ?_, ?_, hbd, hbe, hde, hac, hae, hce, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    grind
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    grind
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    grind
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    grind
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    grind
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    grind
  · intro z hz
    have ⟨hz0, hz1⟩ := (fin7_mem_W z).mp hz
    rcases hall z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hz0
    · exact absurd rfl hz1
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private theorem fin7_nb2_helpers (u₁ u₂ v₁ v₂ : Fin 7) (h : [0, 2, u₁, u₂, v₁, v₂, 1].Nodup) :
    u₁ ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)) ∧ u₂ ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)) ∧
    v₁ ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)) ∧ v₂ ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)) ∧
    u₁ ≠ v₁ ∧ u₁ ≠ v₂ ∧ u₂ ≠ v₁ ∧ u₂ ≠ v₂ ∧ v₁ ≠ v₂ ∧
    [0, 2, u₁, v₁, u₂, v₂, 1].Nodup ∧ [0, 2, u₁, v₂, u₂, v₁, 1].Nodup ∧
    [0, 2, v₁, v₂, u₁, u₂, 1].Nodup ∧ [0, 2, v₂, v₁, u₁, u₂, 1].Nodup ∧
    [0, 2, u₁, v₁, v₂, u₂, 1].Nodup ∧ [0, 2, v₁, u₁, u₂, v₂, 1].Nodup ∧
    [0, 2, u₂, v₁, v₂, u₁, 1].Nodup ∧ [0, 2, v₂, u₁, u₂, v₁, 1].Nodup ∧
    [0, 2, v₁, v₂, u₂, u₁, 1].Nodup ∧ [0, 2, v₂, v₁, u₂, u₁, 1].Nodup ∧
    Disjoint ({v₁, v₂} : Finset (Fin 7)) {2, u₂} ∧
    ({v₁, v₂} : Finset (Fin 7)) ∪ {2, u₂} = ({2, 3, 4, 5, 6} : Finset (Fin 7)) \ {u₁} ∧
    Disjoint ({v₁, v₂} : Finset (Fin 7)) {2, u₁} ∧
    ({v₁, v₂} : Finset (Fin 7)) ∪ {2, u₁} = ({2, 3, 4, 5, 6} : Finset (Fin 7)) \ {u₂} ∧
    Disjoint ({u₁, v₁} : Finset (Fin 7)) {u₂, v₂} ∧
    ({u₁, v₁} : Finset (Fin 7)) ∪ {u₂, v₂} = ({2, 3, 4, 5, 6} : Finset (Fin 7)) \ {2} ∧
    Disjoint ({u₁, v₂} : Finset (Fin 7)) {u₂, v₁} ∧
    ({u₁, v₂} : Finset (Fin 7)) ∪ {u₂, v₁} = ({2, 3, 4, 5, 6} : Finset (Fin 7)) \ {2} ∧
    Disjoint ({v₁, v₂} : Finset (Fin 7)) {u₁, u₂} ∧
    ({v₁, v₂} : Finset (Fin 7)) ∪ {u₁, u₂} = ({2, 3, 4, 5, 6} : Finset (Fin 7)) \ {2} ∧
    (∀ z ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), z = 2 ∨ z = u₁ ∨ z = u₂ ∨ z = v₁ ∨ z = v₂) := by
  have hall := fin7_nodup_cover 2 u₁ u₂ v₁ v₂ h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rcases h with ⟨⟨_, h0u1, h0u2, h0v1, h0v2, _⟩, ⟨h2u1, h2u2, h2v1, h2v2, _⟩,
    ⟨hu12, hu1v1, hu1v2, hu11⟩, ⟨hu2v1, hu2v2, hu21⟩, ⟨hv1v2, hv11⟩, hv21, _⟩
  have hmem : ∀ x : Fin 7, 0 ≠ x → x ≠ 1 → x ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)) :=
    fun x h0 h1 => (fin7_mem_W x).mpr ⟨Ne.symm h0, h1⟩
  let W7 : Finset (Fin 7) := {2, 3, 4, 5, 6}
  have h2W : (2 : Fin 7) ∈ W7 := by decide
  have hu1W : u₁ ∈ W7 := hmem u₁ h0u1 hu11
  have hu2W : u₂ ∈ W7 := hmem u₂ h0u2 hu21
  have hv1W : v₁ ∈ W7 := hmem v₁ h0v1 hv11
  have hv2W : v₂ ∈ W7 := hmem v₂ h0v2 hv21
  have hcovW : ∀ z ∈ W7, z = 2 ∨ z = u₁ ∨ z = u₂ ∨ z = v₁ ∨ z = v₂ := by
    intro z hz
    have ⟨hz0, hz1⟩ := (fin7_mem_W z).mp hz
    rcases hall z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hz0
    · exact absurd rfl hz1
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  refine ⟨hu1W, hu2W, hv1W, hv2W, hu1v1, hu1v2, hu2v1, hu2v2, hv1v2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcovW⟩
  all_goals first
    | (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
    | (rw [Finset.disjoint_left]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; grind)
    | (change _ = W7 \ _; ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton];
       constructor
       · rintro ((rfl | rfl) | (rfl | rfl)) <;> refine ⟨by assumption, by grind⟩
       · rintro ⟨hzW, hzN⟩; rcases hcovW z hzW with rfl | rfl | rfl | rfl | rfl <;> grind)

private theorem fin7_c5_rotations (w0 w1 w2 w3 w4 : Fin 7) (h : [0, w0, w1, w2, w3, w4, 1].Nodup) :
    [0, w1, w2, w3, w4, w0, 1].Nodup ∧ [0, w2, w3, w4, w0, w1, 1].Nodup ∧
    [0, w3, w4, w0, w1, w2, 1].Nodup ∧ [0, w4, w0, w1, w2, w3, 1].Nodup ∧
    Disjoint ({w0, w1, w2, w3, w4} : Finset (Fin 7)) {0} ∧
    Disjoint ({w0, w1, w2, w3, w4} : Finset (Fin 7)) {1} ∧
    ((0 : Fin 7) ∉ ({w0, w1, w2, w3, w4} : Finset (Fin 7)) ∧
     (1 : Fin 7) ∉ ({w0, w1, w2, w3, w4} : Finset (Fin 7))) ∧
    (∀ z : Fin 7, z = 0 ∨ z = 1 ∨ z = w0 ∨ z = w1 ∨ z = w2 ∨ z = w3 ∨ z = w4) := by
  have hall := fin7_nodup_cover w0 w1 w2 w3 w4 h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rcases h with ⟨⟨h00, h01, h02, h03, h04, _⟩, ⟨h0w1, h0w2, h0w3, h0w4, hw01⟩,
    ⟨h1w2, h1w3, h1w4, hw11⟩, ⟨h2w3, h2w4, hw21⟩, ⟨h3w4, hw31⟩, hw41, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, hall⟩
  all_goals first
    | (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
    | (rw [Finset.disjoint_left]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; grind)
    | (simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; grind)

private theorem fin7_c5_paths_and_cuts (y0 y1 y2 y3 y4 : Fin 7)
    (h : [0, y0, y1, y2, y3, y4, 1].Nodup) :
    [0, y0, y4, y3, y2, y1, 1].Nodup ∧ [0, y1, y0, y4, y3, y2, 1].Nodup ∧
    [0, y3, y4, y0, y1, y2, 1].Nodup ∧ [0, y0, y4, y3, y1, y2, 1].Nodup ∧
    [0, y0, y1, y4, y3, y2, 1].Nodup ∧ [0, y4, y0, y1, y2, y3, 1].Nodup ∧
    [0, y2, y1, y0, y4, y3, 1].Nodup ∧ [0, y0, y1, y2, y4, y3, 1].Nodup ∧
    [0, y0, y4, y1, y2, y3, 1].Nodup ∧ [0, y1, y2, y3, y4, y0, 1].Nodup ∧
    [0, y4, y3, y2, y1, y0, 1].Nodup ∧ [0, y2, y1, y3, y4, y0, 1].Nodup ∧
    [0, y2, y3, y4, y1, y0, 1].Nodup ∧ [0, y3, y2, y1, y4, y0, 1].Nodup ∧
    [0, y3, y4, y2, y1, y0, 1].Nodup ∧
    Disjoint ({y1} : Finset (Fin 7)) {y3} ∧ Disjoint ({y1} : Finset (Fin 7)) {y4} ∧
    Disjoint ({y4} : Finset (Fin 7)) {y2} ∧ Disjoint ({y1} : Finset (Fin 7)) {y3, y4} ∧
    Disjoint ({y4} : Finset (Fin 7)) {y1, y2} ∧
    Disjoint ({y1} : Finset (Fin 7)) {y0, y2, y4} ∧ Disjoint ({y3} : Finset (Fin 7)) {y0, y2, y4} ∧
    Disjoint ({y1} : Finset (Fin 7)) {y0, y2, y3} ∧ Disjoint ({y4} : Finset (Fin 7)) {y0, y2, y3} ∧
    Disjoint ({y1} : Finset (Fin 7)) {y0, y2} ∧ Disjoint ({y3, y4} : Finset (Fin 7)) {y0, y2} ∧
    Disjoint ({y4} : Finset (Fin 7)) {y0, y3, y1} ∧ Disjoint ({y2} : Finset (Fin 7)) {y0, y3, y1} ∧
    Disjoint ({y4} : Finset (Fin 7)) {y0, y3} ∧ Disjoint ({y1, y2} : Finset (Fin 7)) {y0, y3} ∧
    Disjoint ({y1, y2, y3, y4} : Finset (Fin 7)) {y0} ∧
    ((0 : Fin 7) ∉ ({y1} : Finset (Fin 7)) ∧ (1 : Fin 7) ∉ ({y1} : Finset (Fin 7))) ∧
    ((0 : Fin 7) ∉ ({y2} : Finset (Fin 7)) ∧ (1 : Fin 7) ∉ ({y2} : Finset (Fin 7))) ∧
    ((0 : Fin 7) ∉ ({y3} : Finset (Fin 7)) ∧ (1 : Fin 7) ∉ ({y3} : Finset (Fin 7))) ∧
    ((0 : Fin 7) ∉ ({y4} : Finset (Fin 7)) ∧ (1 : Fin 7) ∉ ({y4} : Finset (Fin 7))) ∧
    ((0 : Fin 7) ∉ ({y3, y4} : Finset (Fin 7)) ∧ (1 : Fin 7) ∉ ({y3, y4} : Finset (Fin 7))) ∧
    ((0 : Fin 7) ∉ ({y1, y2} : Finset (Fin 7)) ∧ (1 : Fin 7) ∉ ({y1, y2} : Finset (Fin 7))) ∧
    ((0 : Fin 7) ∉ ({y1, y2, y3, y4} : Finset (Fin 7)) ∧
     (1 : Fin 7) ∉ ({y1, y2, y3, y4} : Finset (Fin 7))) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rcases h with ⟨⟨h00, h01, h02, h03, h04, _⟩, ⟨h0y1, h0y2, h0y3, h0y4, hy01⟩,
    ⟨h1y2, h1y3, h1y4, hy11⟩, ⟨h2y3, h2y4, hy21⟩, ⟨h3y4, hy31⟩, hy41, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals first
    | (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; grind)
    | (rw [Finset.disjoint_left]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; grind)
    | (simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; grind)

/-- **Theorem 2.3 (Small-Order Gadget Barrier, `3 ≤ |V(H)| ≤ 5`)**:
Every finite simple graph `(H, u, v)` (`u ≠ v`) on `3 ≤ |V(H)| ≤ 5` vertices with no Hamilton
`(u, v)`-path admits a cut `S₀` with `1 ≤ omegaPrime H u v S₀` and `S₀.card ≤ omegaPrime H u v S₀`. -/
theorem theorem2_3_gadget_barrier_le_5 {H : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hlo : 3 ≤ Fintype.card V) (hhi : Fintype.card V ≤ 5)
    (hno : ¬HasHamiltonianPathBetween H u v) :
    ∃ S₀ : Finset V, 1 ≤ omegaPrime H u v S₀ ∧ S₀.card ≤ omegaPrime H u v S₀ := by
  classical
  suffices hfin : ∀ (n : ℕ) (hlo' : 3 ≤ n) (_ : n ≤ 5)
      (G : SimpleGraph (Fin n)),
      ¬HasHamiltonianPathBetween G ⟨0, by omega⟩ ⟨1, by omega⟩ →
      ∃ S₀ : Finset (Fin n),
        1 ≤ omegaPrime G ⟨0, by omega⟩ ⟨1, by omega⟩ S₀ ∧
        S₀.card ≤ omegaPrime G ⟨0, by omega⟩ ⟨1, by omega⟩ S₀ by
    obtain ⟨e, heu, hev⟩ := exists_equiv_fin_ports (n := Fintype.card V) (by omega) rfl huv
    let G : SimpleGraph (Fin (Fintype.card V)) := H.map e.toEmbedding
    let iso : H ≃g G := SimpleGraph.Iso.map e H
    have hnoG : ¬HasHamiltonianPathBetween G ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rintro ⟨p, hp⟩
      have h1 : iso.symm ⟨0, by omega⟩ = u := by
        apply e.injective; exact (e.apply_symm_apply _).trans heu.symm
      have h2 : iso.symm ⟨1, by omega⟩ = v := by
        apply e.injective; exact (e.apply_symm_apply _).trans hev.symm
      refine hno ⟨(p.map iso.symm.toHom).copy h1 h2, ?_⟩
      rw [SimpleGraph.Walk.isHamiltonian_copy]
      exact hp.map iso.symm.bijective
    obtain ⟨S₀, h1, h2⟩ := hfin (Fintype.card V) hlo hhi G hnoG
    let S_V : Finset V := S₀.map iso.symm.toEquiv.toEmbedding
    have hom := omegaPrime_iso iso.symm ⟨0, by omega⟩ ⟨1, by omega⟩ S₀
    have h1' : iso.symm ⟨0, by omega⟩ = u := by
      apply e.injective; exact (e.apply_symm_apply _).trans heu.symm
    have h2' : iso.symm ⟨1, by omega⟩ = v := by
      apply e.injective; exact (e.apply_symm_apply _).trans hev.symm
    rw [h1', h2'] at hom
    refine ⟨S_V, ?_, ?_⟩
    · rw [hom]; exact h1
    · rw [hom, Finset.card_map]; exact h2
  intro n hlo' hhi' G hnoG
  have hcases : n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hcases with rfl | rfl | rfl
  · -- n = 3: W = {2}.
    change ¬HasHamiltonianPathBetween G 0 1 at hnoG
    change ∃ S₀ : Finset (Fin 3), 1 ≤ omegaPrime G 0 1 S₀ ∧ S₀.card ≤ omegaPrime G 0 1 S₀
    by_cases h02 : G.Adj 0 2
    · by_cases h12 : G.Adj 1 2
      · exact absurd (hasHamPath_of_chain3 h02 h12.symm) hnoG
      · have h1 : 1 ≤ omegaPrime G 0 1 {0} :=
          one_le_omegaPrime_of_isolated {2} (by simp) (by decide) (by decide)
            (fun a ha b hb hadj => by
              rw [Finset.mem_singleton.mp ha] at hadj
              fin_cases b
              · exact absurd (by simp) hb
              · exact absurd hadj.symm h12
              · simp)
        exact ⟨{0}, h1, by simpa using h1⟩
    · have h1 : 1 ≤ omegaPrime G 0 1 {1} :=
        one_le_omegaPrime_of_isolated {2} (by simp) (by decide) (by decide)
          (fun a ha b hb hadj => by
            rw [Finset.mem_singleton.mp ha] at hadj
            fin_cases b
            · exact absurd hadj.symm h02
            · exact absurd (by simp) hb
            · simp)
      exact ⟨{1}, h1, by simpa using h1⟩
  · -- n = 4: W = {2, 3}.
    change ¬HasHamiltonianPathBetween G 0 1 at hnoG
    change ∃ S₀ : Finset (Fin 4), 1 ≤ omegaPrime G 0 1 S₀ ∧ S₀.card ≤ omegaPrime G 0 1 S₀
    by_cases h23 : G.Adj 2 3
    · by_cases h02 : G.Adj 0 2
      · by_cases h13 : G.Adj 1 3
        · exact absurd (hasHamPath_of_chain4 (by decide) h02 h23 h13.symm) hnoG
        · by_cases h03 : G.Adj 0 3
          · by_cases h12 : G.Adj 1 2
            · exact absurd (hasHamPath_of_chain4 (by decide) h03 h23.symm h12.symm) hnoG
            · have h1 : 1 ≤ omegaPrime G 0 1 {0} :=
                one_le_omegaPrime_of_isolated {2, 3} (by simp) (by decide) (by decide)
                  (fun a ha b hb hadj => by
                    fin_cases a <;> simp at ha
                    · fin_cases b
                      · exact absurd (by simp) hb
                      · exact absurd hadj.symm h12
                      · simp
                      · simp
                    · fin_cases b
                      · exact absurd (by simp) hb
                      · exact absurd hadj.symm h13
                      · simp
                      · simp)
              exact ⟨{0}, h1, by simpa using h1⟩
          · have h1 : 1 ≤ omegaPrime G 0 1 {2} :=
              one_le_omegaPrime_of_isolated {3} (by simp) (by decide) (by decide)
                (fun a ha b hb hadj => by
                  rw [Finset.mem_singleton.mp ha] at hadj
                  fin_cases b
                  · exact absurd hadj.symm h03
                  · exact absurd hadj.symm h13
                  · exact absurd (by simp) hb
                  · simp)
            exact ⟨{2}, h1, by simpa using h1⟩
      · by_cases h03 : G.Adj 0 3
        · by_cases h12 : G.Adj 1 2
          · exact absurd (hasHamPath_of_chain4 (by decide) h03 h23.symm h12.symm) hnoG
          · have h1 : 1 ≤ omegaPrime G 0 1 {3} :=
              one_le_omegaPrime_of_isolated {2} (by simp) (by decide) (by decide)
                (fun a ha b hb hadj => by
                  rw [Finset.mem_singleton.mp ha] at hadj
                  fin_cases b
                  · exact absurd hadj.symm h02
                  · exact absurd hadj.symm h12
                  · simp
                  · exact absurd (by simp) hb)
            exact ⟨{3}, h1, by simpa using h1⟩
        · have h1 : 1 ≤ omegaPrime G 0 1 {1} :=
            one_le_omegaPrime_of_isolated {2, 3} (by simp) (by decide) (by decide)
              (fun a ha b hb hadj => by
                fin_cases a <;> simp at ha
                · fin_cases b
                  · exact absurd hadj.symm h02
                  · exact absurd (by simp) hb
                  · simp
                  · simp
                · fin_cases b
                  · exact absurd hadj.symm h03
                  · exact absurd (by simp) hb
                  · simp
                  · simp)
          exact ⟨{1}, h1, by simpa using h1⟩
    · have h2 : 2 ≤ omegaPrime G 0 1 {0, 1} :=
        two_le_omegaPrime_of_two_isolated {2} {3} (by simp) (by simp) (by decide)
          (by decide) (by decide) (by decide) (by decide)
          (fun a ha y hy hadj => by
            rw [Finset.mem_singleton.mp ha] at hadj
            fin_cases y
            · exact absurd (by simp) hy
            · exact absurd (by simp) hy
            · simp
            · exact absurd hadj h23)
          (fun b hb y hy hadj => by
            rw [Finset.mem_singleton.mp hb] at hadj
            fin_cases y
            · exact absurd (by simp) hy
            · exact absurd (by simp) hy
            · exact absurd hadj.symm h23
            · simp)
      have hc : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
      exact ⟨{0, 1}, by omega, by omega⟩
  · -- n = 5: W = {2, 3, 4}.
    change ¬HasHamiltonianPathBetween G 0 1 at hnoG
    change ∃ S₀ : Finset (Fin 5), 1 ≤ omegaPrime G 0 1 S₀ ∧ S₀.card ≤ omegaPrime G 0 1 S₀
    have hdisconn : ∀ A B : Finset (Fin 5),
        A.Nonempty → B.Nonempty → Disjoint A B →
        (0 : Fin 5) ∉ A → (1 : Fin 5) ∉ A → (0 : Fin 5) ∉ B → (1 : Fin 5) ∉ B →
        A ∪ B = {2, 3, 4} → (∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) →
        ∃ S₀ : Finset (Fin 5), 1 ≤ omegaPrime G 0 1 S₀ ∧ S₀.card ≤ omegaPrime G 0 1 S₀ := by
      intro A B hA hB hAB hA0 hA1 hB0 hB1 hunion hnoE
      have hAS : Disjoint A {0, 1} := by
        rw [Finset.disjoint_right]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have hBS : Disjoint B {0, 1} := by
        rw [Finset.disjoint_right]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have h2 := two_le_omegaPrime_of_two_isolated (H := G) (u := 0) (v := 1) (S₀ := {0, 1})
        A B hA hB hAB hAS hBS ⟨hA0, hA1⟩ ⟨hB0, hB1⟩
        (fun a ha y hy hadj => by
          have hyW : y ∈ A ∪ B := by
            rw [hunion]; fin_cases y
            · exact absurd (by simp) hy
            · exact absurd (by simp) hy
            · simp
            · simp
            · simp
          rcases Finset.mem_union.mp hyW with hyA | hyB
          · exact hyA
          · exact absurd hadj (hnoE a ha y hyB))
        (fun b hb y hy hadj => by
          have hyW : y ∈ A ∪ B := by
            rw [hunion]; fin_cases y
            · exact absurd (by simp) hy
            · exact absurd (by simp) hy
            · simp
            · simp
            · simp
          rcases Finset.mem_union.mp hyW with hyA | hyB
          · exact absurd hadj.symm (hnoE y hyA b hb)
          · exact hyB)
      have hc2 : ({0, 1} : Finset (Fin 5)).card = 2 := by decide
      exact ⟨{0, 1}, by omega, by omega⟩
    have hp3 : ∀ x y z : Fin 5,
        x ≠ 0 → x ≠ 1 → y ≠ 0 → y ≠ 1 → z ≠ 0 → z ≠ 1 →
        x ≠ y → x ≠ z → y ≠ z →
        G.Adj x y → G.Adj y z → ¬G.Adj x z →
        ∃ S₀ : Finset (Fin 5), 1 ≤ omegaPrime G 0 1 S₀ ∧ S₀.card ≤ omegaPrime G 0 1 S₀ := by
      intro x y z hx0 hx1 hy0 hy1 hz0 hz1 hxy hxz hyz h1 h2 hno_xz
      have hW := fin5_W_exhaust x y z hx0 hx1 hy0 hy1 hz0 hz1 hxy hxz hyz
      have hnd_xyz : [0, x, y, z, 1].Nodup := by
        simp [hx0.symm, hy0.symm, hz0.symm, hxy, hxz, hyz, hx1, hy1, hz1]
      have hnd_zyx : [0, z, y, x, 1].Nodup := by
        simp [hx0.symm, hy0.symm, hz0.symm, hxy.symm, hxz.symm, hyz.symm, hx1, hy1, hz1]
      by_cases hx_01 : G.Adj 0 x ∨ G.Adj 1 x
      · by_cases hz_01 : G.Adj 0 z ∨ G.Adj 1 z
        · have hno_0x_1z : ¬(G.Adj 0 x ∧ G.Adj 1 z) := fun ⟨a, b⟩ =>
            hnoG (hasHamPath_of_chain5 hnd_xyz a h1 h2 b.symm)
          have hno_1x_0z : ¬(G.Adj 1 x ∧ G.Adj 0 z) := fun ⟨a, b⟩ =>
            hnoG (hasHamPath_of_chain5 hnd_zyx b h2.symm h1.symm a.symm)
          by_cases h0x : G.Adj 0 x
          · have h1z : ¬G.Adj 1 z := fun h => hno_0x_1z ⟨h0x, h⟩
            have h0z : G.Adj 0 z := hz_01.resolve_right h1z
            have h1x : ¬G.Adj 1 x := fun h => hno_1x_0z ⟨h, h0z⟩
            have h2 := two_le_omegaPrime_of_two_isolated (H := G) (u := 0) (v := 1) (S₀ := {0, y})
              {x} {z} (by simp) (by simp) (by simp [hxz])
              (by simp [hx0, hxy]) (by simp [hz0, hyz.symm])
              ⟨by simp [hx0.symm], by simp [hx1.symm]⟩ ⟨by simp [hz0.symm], by simp [hz1.symm]⟩
              (fun a ha w hw hadj => by
                rw [Finset.mem_singleton.mp ha] at hadj
                rcases hW w with rfl | rfl | rfl | rfl | rfl
                · exact absurd (by simp) hw
                · exact absurd hadj.symm h1x
                · simp
                · exact absurd (by simp) hw
                · exact absurd hadj hno_xz)
              (fun b hb w hw hadj => by
                rw [Finset.mem_singleton.mp hb] at hadj
                rcases hW w with rfl | rfl | rfl | rfl | rfl
                · exact absurd (by simp) hw
                · exact absurd hadj.symm h1z
                · exact absurd hadj.symm hno_xz
                · exact absurd (by simp) hw
                · simp)
            exact ⟨{0, y}, by omega, le_trans Finset.card_le_two h2⟩
          · have h1x : G.Adj 1 x := hx_01.resolve_left h0x
            have h0z : ¬G.Adj 0 z := fun h => hno_1x_0z ⟨h1x, h⟩
            have h2 := two_le_omegaPrime_of_two_isolated (H := G) (u := 0) (v := 1) (S₀ := {1, y})
              {x} {z} (by simp) (by simp) (by simp [hxz])
              (by simp [hx1, hxy]) (by simp [hz1, hyz.symm])
              ⟨by simp [hx0.symm], by simp [hx1.symm]⟩ ⟨by simp [hz0.symm], by simp [hz1.symm]⟩
              (fun a ha w hw hadj => by
                rw [Finset.mem_singleton.mp ha] at hadj
                rcases hW w with rfl | rfl | rfl | rfl | rfl
                · exact absurd hadj.symm h0x
                · exact absurd (by simp) hw
                · simp
                · exact absurd (by simp) hw
                · exact absurd hadj hno_xz)
              (fun b hb w hw hadj => by
                rw [Finset.mem_singleton.mp hb] at hadj
                rcases hW w with rfl | rfl | rfl | rfl | rfl
                · exact absurd hadj.symm h0z
                · exact absurd (by simp) hw
                · exact absurd hadj.symm hno_xz
                · exact absurd (by simp) hw
                · simp)
            exact ⟨{1, y}, by omega, le_trans Finset.card_le_two h2⟩
        · push Not at hz_01
          have h1 := one_le_omegaPrime_of_isolated (H := G) (u := 0) (v := 1) (S₀ := {y}) {z}
            (by simp) (by simp [hyz.symm]) ⟨by simp [hz0.symm], by simp [hz1.symm]⟩
            (fun a ha w hw hadj => by
              rw [Finset.mem_singleton.mp ha] at hadj
              rcases hW w with rfl | rfl | rfl | rfl | rfl
              · exact absurd hadj.symm hz_01.1
              · exact absurd hadj.symm hz_01.2
              · exact absurd hadj.symm hno_xz
              · exact absurd (by simp) hw
              · simp)
          exact ⟨{y}, h1, by simpa using h1⟩
      · push Not at hx_01
        have h1 := one_le_omegaPrime_of_isolated (H := G) (u := 0) (v := 1) (S₀ := {y}) {x}
          (by simp) (by simp [hxy]) ⟨by simp [hx0.symm], by simp [hx1.symm]⟩
          (fun a ha w hw hadj => by
            rw [Finset.mem_singleton.mp ha] at hadj
            rcases hW w with rfl | rfl | rfl | rfl | rfl
            · exact absurd hadj.symm hx_01.1
            · exact absurd hadj.symm hx_01.2
            · simp
            · exact absurd (by simp) hw
            · exact absurd hadj hno_xz)
        exact ⟨{y}, h1, by simpa using h1⟩
    by_cases h23 : G.Adj 2 3 <;> by_cases h34 : G.Adj 3 4 <;> by_cases h24 : G.Adj 2 4
    · have hno_dist : ∀ x y : Fin 5, x ∈ ({2, 3, 4} : Finset (Fin 5)) →
          y ∈ ({2, 3, 4} : Finset (Fin 5)) → x ≠ y → ¬(G.Adj 0 x ∧ G.Adj 1 y) := by
        intro x y hx hy hxy ⟨h0x, h1y⟩
        have htri : ∀ a b : Fin 5, a ∈ ({2, 3, 4} : Finset (Fin 5)) →
            b ∈ ({2, 3, 4} : Finset (Fin 5)) → a ≠ b → G.Adj a b := by
          intro a b ha hb hab
          fin_cases a <;> fin_cases b <;> simp at ha hb hab ⊢ <;>
            first | assumption | exact h23.symm | exact h34.symm | exact h24.symm
        obtain ⟨z, hz, hndz, hzx, hzy⟩ := fin5_K3_third x y hx hy hxy
        exact hnoG (hasHamPath_of_chain5 hndz h0x (htri x z hx hz hzx.symm)
          (htri z y hz hy hzy) h1y.symm)
      by_cases h0W : ∃ x ∈ ({2, 3, 4} : Finset (Fin 5)), G.Adj 0 x
      · obtain ⟨x, hxW, h0x⟩ := h0W
        have h1_other : ∀ y ∈ ({2, 3, 4} : Finset (Fin 5)), y ≠ x → ¬G.Adj 1 y :=
          fun y hy hyx h1y => hno_dist x y hxW hy hyx.symm ⟨h0x, h1y⟩
        by_cases h1x : G.Adj 1 x
        · have h0_other : ∀ y ∈ ({2, 3, 4} : Finset (Fin 5)), y ≠ x → ¬G.Adj 0 y :=
            fun y hy hyx h0y => hno_dist y x hy hxW hyx ⟨h0y, h1x⟩
          let A : Finset (Fin 5) := ({2, 3, 4} : Finset (Fin 5)) \ {x}
          have ⟨hAcard, hA0, hA1⟩ := fin5_sdiff_card x hxW
          have hAne : A.Nonempty := Finset.card_pos.mp (by dsimp only [A]; omega)
          have h1 := one_le_omegaPrime_of_isolated (H := G) (u := 0) (v := 1) (S₀ := {x}) A hAne
            (by simp [A]) ⟨hA0, hA1⟩ (fun a ha w hw hadj => by
              have haW : a ∈ ({2, 3, 4} : Finset (Fin 5)) := (Finset.mem_sdiff.mp ha).1
              have hax : a ≠ x := by simpa using (Finset.mem_sdiff.mp ha).2
              fin_cases w
              · exact absurd hadj.symm (h0_other a haW hax)
              · exact absurd hadj.symm (h1_other a haW hax)
              · exact Finset.mem_sdiff.mpr ⟨by simp, by simpa using hw⟩
              · exact Finset.mem_sdiff.mpr ⟨by simp, by simpa using hw⟩
              · exact Finset.mem_sdiff.mpr ⟨by simp, by simpa using hw⟩)
          exact ⟨{x}, h1, by simpa using h1⟩
        · have h1 := one_le_omegaPrime_of_isolated (H := G) (u := 0) (v := 1) (S₀ := {0}) {2, 3, 4}
            (by decide) (by decide) (by decide) (fun a ha w hw hadj => by
              fin_cases w
              · exact absurd (by simp) hw
              · by_cases hax : a = x
                · exact absurd (hax ▸ hadj.symm) h1x
                · exact absurd hadj.symm (h1_other a ha hax)
              · simp
              · simp
              · simp)
          exact ⟨{0}, h1, by simpa using h1⟩
      · push Not at h0W
        have h1 := one_le_omegaPrime_of_isolated (H := G) (u := 0) (v := 1) (S₀ := {1}) {2, 3, 4}
          (by decide) (by decide) (by decide) (fun a ha w hw hadj => by
            fin_cases w
            · exact absurd hadj.symm (h0W a ha)
            · exact absurd (by simp) hw
            · simp
            · simp
            · simp)
        exact ⟨{1}, h1, by simpa using h1⟩
    · exact hp3 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h23 h34 h24
    · exact hp3 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h23.symm h24 h34
    · exact hdisconn {2, 3} {4} (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (fun a ha b hb => by
          fin_cases a <;> fin_cases b <;> simp at ha hb <;> assumption)
    · exact hp3 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h24 h34.symm h23
    · exact hdisconn {2} {3, 4} (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (fun a ha b hb => by
          fin_cases a <;> fin_cases b <;> simp at ha hb <;> assumption)
    · exact hdisconn {3} {2, 4} (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (fun a ha b hb => by
          fin_cases a <;> fin_cases b <;> simp at ha hb
          · exact fun h => h23 h.symm
          · exact h34)
    · exact hdisconn {2} {3, 4} (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (fun a ha b hb => by
          fin_cases a <;> fin_cases b <;> simp at ha hb <;> assumption)

private theorem gadget_barrier_n7_c5 (G : SimpleGraph (Fin 7))
    (hnoG : ¬HasHamiltonianPathBetween G 0 1)
    (hBBV : ∀ S₀ : Finset (Fin 7), 1 ≤ omegaPrime G 0 1 S₀ → 2 * omegaPrime G 0 1 S₀ ≤ S₀.card)
    (w0 w1 w2 w3 w4 : Fin 7) (hnd5 : [0, w0, w1, w2, w3, w4, 1].Nodup)
    (h01 : G.Adj w0 w1) (h12 : G.Adj w1 w2) (h23 : G.Adj w2 w3)
    (h34 : G.Adj w3 w4) (h40 : G.Adj w4 w0) : False := by
  classical
  have hr5 := fin7_c5_rotations w0 w1 w2 w3 w4 hnd5
  have h0W : ∃ x ∈ ({w0, w1, w2, w3, w4} : Finset (Fin 7)), G.Adj 0 x := by
    by_contra hno0
    push Not at hno0
    have h1 := one_le_omegaPrime_of_isolated (H := G) (u := 0) (v := 1) (S₀ := {1})
      {w0, w1, w2, w3, w4} (by simp) hr5.2.2.2.2.2.1 hr5.2.2.2.2.2.2.1
      (fun a ha y hy hadj => by
        rcases hr5.2.2.2.2.2.2.2 y with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hadj.symm (hno0 a ha)
        · exact absurd (by simp) hy
        · simp
        · simp
        · simp
        · simp
        · simp)
    have := hBBV {1} h1; simp only [Finset.card_singleton] at this; omega
  have h1W : ∃ x ∈ ({w0, w1, w2, w3, w4} : Finset (Fin 7)), G.Adj 1 x := by
    by_contra hno1
    push Not at hno1
    have h1 := one_le_omegaPrime_of_isolated (H := G) (u := 0) (v := 1) (S₀ := {0})
      {w0, w1, w2, w3, w4} (by simp) hr5.2.2.2.2.1 hr5.2.2.2.2.2.2.1
      (fun a ha y hy hadj => by
        rcases hr5.2.2.2.2.2.2.2 y with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (by simp) hy
        · exact absurd hadj.symm (hno1 a ha)
        · simp
        · simp
        · simp
        · simp
        · simp)
    have := hBBV {0} h1; simp only [Finset.card_singleton] at this; omega
  have hrot5 : ∃ y0 y1 y2 y3 y4 : Fin 7,
      [0, y0, y1, y2, y3, y4, 1].Nodup ∧
      G.Adj y0 y1 ∧ G.Adj y1 y2 ∧ G.Adj y2 y3 ∧ G.Adj y3 y4 ∧ G.Adj y4 y0 ∧
      G.Adj 0 y0 ∧ ∃ x ∈ ({y0, y1, y2, y3, y4} : Finset (Fin 7)), G.Adj 1 x := by
    obtain ⟨x, hx, h0x⟩ := h0W
    obtain ⟨z, hz, h1z⟩ := h1W
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hz
    rcases hx with hx | hx | hx | hx | hx <;> rw [hx] at h0x
    · exact ⟨w0, w1, w2, w3, w4, hnd5, h01, h12, h23, h34, h40, h0x,
        ⟨z, by simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp, h1z⟩⟩
    · exact ⟨w1, w2, w3, w4, w0, hr5.1, h12, h23, h34, h40, h01, h0x,
        ⟨z, by simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp, h1z⟩⟩
    · exact ⟨w2, w3, w4, w0, w1, hr5.2.1, h23, h34, h40, h01, h12, h0x,
        ⟨z, by simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp, h1z⟩⟩
    · exact ⟨w3, w4, w0, w1, w2, hr5.2.2.1, h34, h40, h01, h12, h23, h0x,
        ⟨z, by simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp, h1z⟩⟩
    · exact ⟨w4, w0, w1, w2, w3, hr5.2.2.2.1, h40, h01, h12, h23, h34, h0x,
        ⟨z, by simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp, h1z⟩⟩
  obtain ⟨y0, y1, y2, y3, y4, hnd', e01, e12, e23, e34, e40, h0_y0, h1W'⟩ := hrot5
  have hall' := (fin7_c5_rotations y0 y1 y2 y3 y4 hnd').2.2.2.2.2.2.2
  have hc5 := fin7_c5_paths_and_cuts y0 y1 y2 y3 y4 hnd'
  rcases hc5 with ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15,
    hd_13, hd_14, hd_42, hd_1_34, hd_4_12,
    hd_1_024, hd_3_024, hd_1_023, hd_4_023, hd_1_02, hd_34_02,
    hd_4_031, hd_2_031, hd_4_03, hd_12_03, hd_1234_0,
    h01_y1, h01_y2, h01_y3, h01_y4, h01_y34, h01_y12, h01_y1234⟩
  have h1_y1 : ¬G.Adj 1 y1 := fun h =>
    hnoG (hasHamPath_of_chain7 hp1 h0_y0 e40.symm e34.symm e23.symm e12.symm h.symm)
  have h1_y4 : ¬G.Adj 1 y4 := fun h =>
    hnoG (hasHamPath_of_chain7 hnd' h0_y0 e01 e12 e23 e34 h.symm)
  have hcontra_02 : G.Adj 1 y2 → False := by
    intro h1_y2
    have h0_y1 : ¬G.Adj 0 y1 := fun h =>
      hnoG (hasHamPath_of_chain7 hp2 h e01.symm e40.symm e34.symm e23.symm h1_y2.symm)
    have h0_y3 : ¬G.Adj 0 y3 := fun h =>
      hnoG (hasHamPath_of_chain7 hp3 h e34 e40 e01 e12 h1_y2.symm)
    have h_y1y3 : ¬G.Adj y1 y3 := fun h =>
      hnoG (hasHamPath_of_chain7 hp4 h0_y0 e40.symm e34.symm h.symm e12 h1_y2.symm)
    have h_y1y4 : ¬G.Adj y1 y4 := fun h =>
      hnoG (hasHamPath_of_chain7 hp5 h0_y0 e01 h e34.symm e23.symm h1_y2.symm)
    by_cases h0_y4 : G.Adj 0 y4
    · have h1_y3 : ¬G.Adj 1 y3 := fun h =>
        hnoG (hasHamPath_of_chain7 hp6 h0_y4 e40 e01 e12 e23 h.symm)
      have h2 := two_le_omegaPrime_of_two_isolated (H := G) (u := 0) (v := 1) (S₀ := {y0, y2, y4})
        {y1} {y3} (by simp) (by simp) hd_13 hd_1_024 hd_3_024 h01_y1 h01_y3
        (fun a ha z hz hadj => by
          rw [Finset.mem_singleton.mp ha] at hadj
          rcases hall' z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hadj.symm h0_y1
          · exact absurd hadj.symm h1_y1
          · exact absurd (by simp) hz
          · simp
          · exact absurd (by simp) hz
          · exact absurd hadj h_y1y3
          · exact absurd (by simp) hz)
        (fun b hb z hz hadj => by
          rw [Finset.mem_singleton.mp hb] at hadj
          rcases hall' z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hadj.symm h0_y3
          · exact absurd hadj.symm h1_y3
          · exact absurd (by simp) hz
          · exact absurd hadj.symm h_y1y3
          · exact absurd (by simp) hz
          · simp
          · exact absurd (by simp) hz)
      have hS3 : ({y0, y2, y4} : Finset (Fin 7)).card ≤ 3 := Finset.card_le_three
      have := hBBV {y0, y2, y4} (by omega)
      omega
    · by_cases h1_y3 : G.Adj 1 y3
      · have h2 := two_le_omegaPrime_of_two_isolated (H := G) (u := 0) (v := 1) (S₀ := {y0, y2, y3})
          {y1} {y4} (by simp) (by simp) hd_14 hd_1_023 hd_4_023 h01_y1 h01_y4
          (fun a ha z hz hadj => by
            rw [Finset.mem_singleton.mp ha] at hadj
            rcases hall' z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hadj.symm h0_y1
            · exact absurd hadj.symm h1_y1
            · exact absurd (by simp) hz
            · simp
            · exact absurd (by simp) hz
            · exact absurd (by simp) hz
            · exact absurd hadj h_y1y4)
          (fun b hb z hz hadj => by
            rw [Finset.mem_singleton.mp hb] at hadj
            rcases hall' z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hadj.symm h0_y4
            · exact absurd hadj.symm h1_y4
            · exact absurd (by simp) hz
            · exact absurd hadj.symm h_y1y4
            · exact absurd (by simp) hz
            · exact absurd (by simp) hz
            · simp)
        have hS3 : ({y0, y2, y3} : Finset (Fin 7)).card ≤ 3 := Finset.card_le_three
        have := hBBV {y0, y2, y3} (by omega)
        omega
      · have h2 := two_le_omegaPrime_of_two_isolated (H := G) (u := 0) (v := 1) (S₀ := {y0, y2})
          {y1} {y3, y4} (by simp) (by simp) hd_1_34 hd_1_02 hd_34_02 h01_y1 h01_y34
          (fun a ha z hz hadj => by
            rw [Finset.mem_singleton.mp ha] at hadj
            rcases hall' z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hadj.symm h0_y1
            · exact absurd hadj.symm h1_y1
            · exact absurd (by simp) hz
            · simp
            · exact absurd (by simp) hz
            · exact absurd hadj h_y1y3
            · exact absurd hadj h_y1y4)
          (fun b hb z hz hadj => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hall' z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rcases hb with rfl | rfl
              · exact absurd hadj.symm h0_y3
              · exact absurd hadj.symm h0_y4
            · rcases hb with rfl | rfl
              · exact absurd hadj.symm h1_y3
              · exact absurd hadj.symm h1_y4
            · exact absurd (by simp) hz
            · rcases hb with rfl | rfl
              · exact absurd hadj.symm h_y1y3
              · exact absurd hadj.symm h_y1y4
            · exact absurd (by simp) hz
            · simp
            · simp)
        have hS2 : ({y0, y2} : Finset (Fin 7)).card ≤ 2 := Finset.card_le_two
        have := hBBV {y0, y2} (by omega)
        omega
  have hcontra_03 : G.Adj 1 y3 → False := by
    intro h1_y3
    have h0_y4 : ¬G.Adj 0 y4 := fun h =>
      hnoG (hasHamPath_of_chain7 hp6 h e40 e01 e12 e23 h1_y3.symm)
    have h0_y2 : ¬G.Adj 0 y2 := fun h =>
      hnoG (hasHamPath_of_chain7 hp7 h e12.symm e01.symm e40.symm e34.symm h1_y3.symm)
    have h_y4y2 : ¬G.Adj y4 y2 := fun h =>
      hnoG (hasHamPath_of_chain7 hp8 h0_y0 e01 e12 h.symm e34.symm h1_y3.symm)
    have h_y4y1 : ¬G.Adj y4 y1 := fun h =>
      hnoG (hasHamPath_of_chain7 hp9 h0_y0 e40.symm h e12 e23 h1_y3.symm)
    by_cases h0_y1 : G.Adj 0 y1
    · have h1_y2 : ¬G.Adj 1 y2 := hcontra_02
      have h2 := two_le_omegaPrime_of_two_isolated (H := G) (u := 0) (v := 1) (S₀ := {y0, y3, y1})
        {y4} {y2} (by simp) (by simp) hd_42 hd_4_031 hd_2_031 h01_y4 h01_y2
        (fun a ha z hz hadj => by
          rw [Finset.mem_singleton.mp ha] at hadj
          rcases hall' z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hadj.symm h0_y4
          · exact absurd hadj.symm h1_y4
          · exact absurd (by simp) hz
          · exact absurd (by simp) hz
          · exact absurd hadj h_y4y2
          · exact absurd (by simp) hz
          · simp)
        (fun b hb z hz hadj => by
          rw [Finset.mem_singleton.mp hb] at hadj
          rcases hall' z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hadj.symm h0_y2
          · exact absurd hadj.symm h1_y2
          · exact absurd (by simp) hz
          · exact absurd (by simp) hz
          · simp
          · exact absurd (by simp) hz
          · exact absurd hadj.symm h_y4y2)
      have hS3 : ({y0, y3, y1} : Finset (Fin 7)).card ≤ 3 := Finset.card_le_three
      have := hBBV {y0, y3, y1} (by omega)
      omega
    · have h1_y2 : ¬G.Adj 1 y2 := hcontra_02
      have h2 := two_le_omegaPrime_of_two_isolated (H := G) (u := 0) (v := 1) (S₀ := {y0, y3})
        {y4} {y1, y2} (by simp) (by simp) hd_4_12 hd_4_03 hd_12_03 h01_y4 h01_y12
        (fun a ha z hz hadj => by
          rw [Finset.mem_singleton.mp ha] at hadj
          rcases hall' z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hadj.symm h0_y4
          · exact absurd hadj.symm h1_y4
          · exact absurd (by simp) hz
          · exact absurd hadj h_y4y1
          · exact absurd hadj h_y4y2
          · exact absurd (by simp) hz
          · simp)
        (fun b hb z hz hadj => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hall' z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rcases hb with rfl | rfl
            · exact absurd hadj.symm h0_y1
            · exact absurd hadj.symm h0_y2
          · rcases hb with rfl | rfl
            · exact absurd hadj.symm h1_y1
            · exact absurd hadj.symm h1_y2
          · exact absurd (by simp) hz
          · simp
          · simp
          · exact absurd (by simp) hz
          · rcases hb with rfl | rfl
            · exact absurd hadj.symm h_y4y1
            · exact absurd hadj.symm h_y4y2)
      have hS2 : ({y0, y3} : Finset (Fin 7)).card ≤ 2 := Finset.card_le_two
      have := hBBV {y0, y3} (by omega)
      omega
  have h1_y0 : G.Adj 1 y0 := by
    obtain ⟨x, hx, h1x⟩ := h1W'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact h1x
    · exact absurd h1x h1_y1
    · exact absurd h1x hcontra_02
    · exact absurd h1x hcontra_03
    · exact absurd h1x h1_y4
  have h0_y1 : ¬G.Adj 0 y1 := fun h =>
    hnoG (hasHamPath_of_chain7 hp10 h e12 e23 e34 e40 h1_y0.symm)
  have h0_y4 : ¬G.Adj 0 y4 := fun h =>
    hnoG (hasHamPath_of_chain7 hp11 h e34.symm e23.symm e12.symm e01.symm h1_y0.symm)
  by_cases h0_y2 : G.Adj 0 y2
  · have h_y1y3 : ¬G.Adj y1 y3 := fun h =>
      hnoG (hasHamPath_of_chain7 hp12 h0_y2 e12.symm h e34 e40 h1_y0.symm)
    have h_y1y4 : ¬G.Adj y1 y4 := fun h =>
      hnoG (hasHamPath_of_chain7 hp13 h0_y2 e23 e34 h.symm e01.symm h1_y0.symm)
    by_cases h0_y3 : G.Adj 0 y3
    · have h2 := two_le_omegaPrime_of_two_isolated (H := G) (u := 0) (v := 1) (S₀ := {y0, y2, y3})
        {y1} {y4} (by simp) (by simp) hd_14 hd_1_023 hd_4_023 h01_y1 h01_y4
        (fun a ha z hz hadj => by
          rw [Finset.mem_singleton.mp ha] at hadj
          rcases hall' z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hadj.symm h0_y1
          · exact absurd hadj.symm h1_y1
          · exact absurd (by simp) hz
          · simp
          · exact absurd (by simp) hz
          · exact absurd (by simp) hz
          · exact absurd hadj h_y1y4)
        (fun b hb z hz hadj => by
          rw [Finset.mem_singleton.mp hb] at hadj
          rcases hall' z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hadj.symm h0_y4
          · exact absurd hadj.symm h1_y4
          · exact absurd (by simp) hz
          · exact absurd hadj.symm h_y1y4
          · exact absurd (by simp) hz
          · exact absurd (by simp) hz
          · simp)
      have hS3 : ({y0, y2, y3} : Finset (Fin 7)).card ≤ 3 := Finset.card_le_three
      have := hBBV {y0, y2, y3} (by omega)
      omega
    · have h2 := two_le_omegaPrime_of_two_isolated (H := G) (u := 0) (v := 1) (S₀ := {y0, y2})
        {y1} {y3, y4} (by simp) (by simp) hd_1_34 hd_1_02 hd_34_02 h01_y1 h01_y34
        (fun a ha z hz hadj => by
          rw [Finset.mem_singleton.mp ha] at hadj
          rcases hall' z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hadj.symm h0_y1
          · exact absurd hadj.symm h1_y1
          · exact absurd (by simp) hz
          · simp
          · exact absurd (by simp) hz
          · exact absurd hadj h_y1y3
          · exact absurd hadj h_y1y4)
        (fun b hb z hz hadj => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hall' z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rcases hb with rfl | rfl
            · exact absurd hadj.symm h0_y3
            · exact absurd hadj.symm h0_y4
          · rcases hb with rfl | rfl
            · exact absurd hadj.symm hcontra_03
            · exact absurd hadj.symm h1_y4
          · exact absurd (by simp) hz
          · rcases hb with rfl | rfl
            · exact absurd hadj.symm h_y1y3
            · exact absurd hadj.symm h_y1y4
          · exact absurd (by simp) hz
          · simp
          · simp)
      have hS2 : ({y0, y2} : Finset (Fin 7)).card ≤ 2 := Finset.card_le_two
      have := hBBV {y0, y2} (by omega)
      omega
  · by_cases h0_y3 : G.Adj 0 y3
    · have h_y4y1 : ¬G.Adj y4 y1 := fun h =>
        hnoG (hasHamPath_of_chain7 hp14 h0_y3 e23.symm e12.symm h.symm e40 h1_y0.symm)
      have h_y4y2 : ¬G.Adj y4 y2 := fun h =>
        hnoG (hasHamPath_of_chain7 hp15 h0_y3 e34 h e12.symm e01.symm h1_y0.symm)
      have h2 := two_le_omegaPrime_of_two_isolated (H := G) (u := 0) (v := 1) (S₀ := {y0, y3})
        {y4} {y1, y2} (by simp) (by simp) hd_4_12 hd_4_03 hd_12_03 h01_y4 h01_y12
        (fun a ha z hz hadj => by
          rw [Finset.mem_singleton.mp ha] at hadj
          rcases hall' z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hadj.symm h0_y4
          · exact absurd hadj.symm h1_y4
          · exact absurd (by simp) hz
          · exact absurd hadj h_y4y1
          · exact absurd hadj h_y4y2
          · exact absurd (by simp) hz
          · simp)
        (fun b hb z hz hadj => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hall' z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rcases hb with rfl | rfl
            · exact absurd hadj.symm h0_y1
            · exact absurd hadj.symm h0_y2
          · rcases hb with rfl | rfl
            · exact absurd hadj.symm h1_y1
            · exact absurd hadj.symm hcontra_02
          · exact absurd (by simp) hz
          · simp
          · simp
          · exact absurd (by simp) hz
          · rcases hb with rfl | rfl
            · exact absurd hadj.symm h_y4y1
            · exact absurd hadj.symm h_y4y2)
      have hS2 : ({y0, y3} : Finset (Fin 7)).card ≤ 2 := Finset.card_le_two
      have := hBBV {y0, y3} (by omega)
      omega
    · have h1 := one_le_omegaPrime_of_isolated (H := G) (u := 0) (v := 1) (S₀ := {y0})
        {y1, y2, y3, y4} (by simp) hd_1234_0 h01_y1234
        (fun a ha z hz hadj => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases hall' z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rcases ha with rfl | rfl | rfl | rfl
            · exact absurd hadj.symm h0_y1
            · exact absurd hadj.symm h0_y2
            · exact absurd hadj.symm h0_y3
            · exact absurd hadj.symm h0_y4
          · rcases ha with rfl | rfl | rfl | rfl
            · exact absurd hadj.symm h1_y1
            · exact absurd hadj.symm hcontra_02
            · exact absurd hadj.symm hcontra_03
            · exact absurd hadj.symm h1_y4
          · exact absurd (by simp) hz
          · simp
          · simp
          · simp
          · simp)
      have := hBBV {y0} h1; simp only [Finset.card_singleton] at this; omega

/-- **Theorem 2.3 (Unconditional 7-Vertex Gadget Barrier)**:
Every finite simple graph `(H, u, v)` (`u ≠ v`) on `3 ≤ |V(H)| ≤ 7` vertices with no Hamilton
`(u, v)`-path admits a subset `S₀ ⊆ V(H)` with `ω'(H - S₀) ≥ 1` and `|S₀| ≤ 2 * ω'(H - S₀) - 1`. -/
theorem theorem2_3_7vertex_gadget_barrier {H : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hlo : 3 ≤ Fintype.card V) (hhi : Fintype.card V ≤ 7)
    (hno : ¬HasHamiltonianPathBetween H u v) :
    ∃ S₀ : Finset V, 1 ≤ omegaPrime H u v S₀ ∧ S₀.card + 1 ≤ 2 * omegaPrime H u v S₀ := by
  classical
  by_cases hle5 : Fintype.card V ≤ 5
  · obtain ⟨S₀, h1, h2⟩ := theorem2_3_gadget_barrier_le_5 huv hlo hle5 hno
    exact ⟨S₀, h1, by omega⟩
  suffices hfin : ∀ (n : ℕ) (hn : n = 6 ∨ n = 7)
      (G : SimpleGraph (Fin n)),
      ¬HasHamiltonianPathBetween G ⟨0, by omega⟩ ⟨1, by omega⟩ →
      ∃ S₀ : Finset (Fin n),
        1 ≤ omegaPrime G ⟨0, by omega⟩ ⟨1, by omega⟩ S₀ ∧
        S₀.card + 1 ≤ 2 * omegaPrime G ⟨0, by omega⟩ ⟨1, by omega⟩ S₀ by
    obtain ⟨e, heu, hev⟩ := exists_equiv_fin_ports (n := Fintype.card V) (by omega) rfl huv
    let G : SimpleGraph (Fin (Fintype.card V)) := H.map e.toEmbedding
    let iso : H ≃g G := SimpleGraph.Iso.map e H
    have hnoG : ¬HasHamiltonianPathBetween G ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rintro ⟨p, hp⟩
      have h1 : iso.symm ⟨0, by omega⟩ = u := by
        apply e.injective; exact (e.apply_symm_apply _).trans heu.symm
      have h2 : iso.symm ⟨1, by omega⟩ = v := by
        apply e.injective; exact (e.apply_symm_apply _).trans hev.symm
      refine hno ⟨(p.map iso.symm.toHom).copy h1 h2, ?_⟩
      rw [SimpleGraph.Walk.isHamiltonian_copy]
      exact hp.map iso.symm.bijective
    obtain ⟨S₀, h1, h2⟩ := hfin (Fintype.card V) (by omega) G hnoG
    let S_V : Finset V := S₀.map iso.symm.toEquiv.toEmbedding
    have hom := omegaPrime_iso iso.symm ⟨0, by omega⟩ ⟨1, by omega⟩ S₀
    have h1' : iso.symm ⟨0, by omega⟩ = u := by
      apply e.injective; exact (e.apply_symm_apply _).trans heu.symm
    have h2' : iso.symm ⟨1, by omega⟩ = v := by
      apply e.injective; exact (e.apply_symm_apply _).trans hev.symm
    rw [h1', h2'] at hom
    refine ⟨S_V, ?_, ?_⟩
    · rw [hom]; exact h1
    · rw [hom, Finset.card_map]; exact h2
  intro n hn G hnoG
  by_contra hcond
  push Not at hcond
  have hBBV : ∀ S₀ : Finset (Fin n),
      1 ≤ omegaPrime G ⟨0, by omega⟩ ⟨1, by omega⟩ S₀ →
      2 * omegaPrime G ⟨0, by omega⟩ ⟨1, by omega⟩ S₀ ≤ S₀.card := fun S₀ h => by
    have := hcond S₀ h; omega
  rcases hn with rfl | rfl
  · -- n = 6: W = {2, 3, 4, 5}.
    change ¬HasHamiltonianPathBetween G 0 1 at hnoG
    have hBBV : ∀ S₀ : Finset (Fin 6), 1 ≤ omegaPrime G 0 1 S₀ → 2 * omegaPrime G 0 1 S₀ ≤ S₀.card := hBBV
    have hdegW : ∀ w ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
        2 ≤ (({2, 3, 4, 5} : Finset (Fin 6)).filter (fun z => G.Adj w z)).card := by
      intro w hw
      by_contra hlt2
      let nw := ({2, 3, 4, 5} : Finset (Fin 6)).filter (fun z => G.Adj w z)
      have hnw_le1 : nw.card ≤ 1 := by dsimp only [nw]; omega
      let S₀ : Finset (Fin 6) := {0, 1} ∪ nw
      let B : Finset (Fin 6) := ({2, 3, 4, 5} : Finset (Fin 6)) \ ({w} ∪ nw)
      have hBne : B.Nonempty := by
        have h1 : ({w} ∪ nw).card ≤ 2 := (Finset.card_union_le _ _).trans (by simp; omega)
        have hsub : {w} ∪ nw ⊆ ({2, 3, 4, 5} : Finset (Fin 6)) :=
          Finset.union_subset (Finset.singleton_subset_iff.mpr hw) (Finset.filter_subset _ _)
        have hc := Finset.card_sdiff_add_card_eq_card hsub
        have h4 : ({2, 3, 4, 5} : Finset (Fin 6)).card = 4 := by decide
        have hBcard : B.card = ({2, 3, 4, 5} \ ({w} ∪ nw)).card := rfl
        exact Finset.card_pos.mp (by omega)
      have hw_not_nw : w ∉ nw := fun h => G.loopless.irrefl w (Finset.mem_filter.mp h).2
      have h01_not_nw : (0 : Fin 6) ∉ nw ∧ (1 : Fin 6) ∉ nw := by
        constructor <;> (intro h; have := (Finset.mem_filter.mp h).1; simp at this)
      have hw01 : w ≠ 0 ∧ w ≠ 1 := (fin6_mem_W w).mp hw
      have h2 := two_le_omegaPrime_of_two_isolated (H := G) (u := 0) (v := 1) (S₀ := S₀) {w} B
        (by simp) hBne
        (by rw [Finset.disjoint_left]; intro x hx; rw [Finset.mem_singleton.mp hx]; simp [B])
        (by simp [S₀, hw01.1, hw01.2, hw_not_nw])
        (by rw [Finset.disjoint_left]; intro x hx hxS
            simp only [B, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, not_or] at hx
            simp only [S₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxS
            rcases hxS with (rfl | rfl) | hnw
            · exact ((fin6_mem_W 0).mp hx.1).1 rfl
            · exact ((fin6_mem_W 1).mp hx.1).2 rfl
            · exact hx.2.2 hnw)
        ⟨by simp [hw01.1.symm], by simp [hw01.2.symm]⟩
        ⟨fun h => ((fin6_mem_W 0).mp (Finset.mem_sdiff.mp h).1).1 rfl,
         fun h => ((fin6_mem_W 1).mp (Finset.mem_sdiff.mp h).1).2 rfl⟩
        (fun a ha y hy hadj => by
          rw [Finset.mem_singleton.mp ha] at hadj
          have hy0 : y ≠ 0 := fun h => hy (by simp [S₀, h])
          have hy1 : y ≠ 1 := fun h => hy (by simp [S₀, h])
          have hyW : y ∈ ({2, 3, 4, 5} : Finset (Fin 6)) := (fin6_mem_W y).mpr ⟨hy0, hy1⟩
          have hynw : y ∈ nw := Finset.mem_filter.mpr ⟨hyW, hadj⟩
          exact absurd (Finset.mem_union_right _ hynw) hy)
        (fun b hb y hy hadj => by
          have hy0 : y ≠ 0 := fun h => hy (by simp [S₀, h])
          have hy1 : y ≠ 1 := fun h => hy (by simp [S₀, h])
          have hyW : y ∈ ({2, 3, 4, 5} : Finset (Fin 6)) := (fin6_mem_W y).mpr ⟨hy0, hy1⟩
          have hy_nw : y ∉ nw := fun h => hy (Finset.mem_union_right _ h)
          have hy_ne_w : y ≠ w := by
            rintro rfl
            have hbW := (Finset.mem_sdiff.mp hb).1
            have hbnw : b ∈ nw := Finset.mem_filter.mpr ⟨hbW, hadj.symm⟩
            exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_right _ hbnw)
          exact Finset.mem_sdiff.mpr ⟨hyW, by simp [hy_ne_w, hy_nw]⟩)
      have hc01 : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
      have hS_le3 : S₀.card ≤ 3 :=
        (Finset.card_union_le _ _).trans (by omega)
      have := hBBV S₀ (by omega)
      omega
    have hex_c4 : ∃ a b c d : Fin 6,
        [0, a, b, c, d, 1].Nodup ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
      by_cases h23 : G.Adj 2 3 <;> by_cases h24 : G.Adj 2 4 <;> by_cases h25 : G.Adj 2 5
      · by_cases h34 : G.Adj 3 4
        · by_cases h45 : G.Adj 4 5
          · exact ⟨2, 3, 4, 5, by decide, h23, h34, h45, h25.symm⟩
          · have h35 : G.Adj 3 5 := by
              by_contra h35
              have hle : (({2, 3, 4, 5} : Finset (Fin 6)).filter (fun z => G.Adj 5 z)).card ≤ 1 := by
                refine (Finset.card_le_card (t := {2}) ?_).trans (by simp)
                intro z hz; rw [Finset.mem_filter] at hz
                fin_cases z <;> simp at hz ⊢
                · exact absurd hz.symm h35
                · exact absurd hz.symm h45
              have := hdegW 5 (by decide); omega
            exact ⟨2, 4, 3, 5, by decide, h24, h34.symm, h35, h25.symm⟩
        · have h35 : G.Adj 3 5 := by
            by_contra h35
            have hle : (({2, 3, 4, 5} : Finset (Fin 6)).filter (fun z => G.Adj 3 z)).card ≤ 1 := by
              refine (Finset.card_le_card (t := {2}) ?_).trans (by simp)
              intro z hz; rw [Finset.mem_filter] at hz
              fin_cases z <;> simp at hz ⊢
              · exact absurd hz h34
              · exact absurd hz h35
            have := hdegW 3 (by decide); omega
          have h45 : G.Adj 4 5 := by
            by_contra h45
            have hle : (({2, 3, 4, 5} : Finset (Fin 6)).filter (fun z => G.Adj 4 z)).card ≤ 1 := by
              refine (Finset.card_le_card (t := {2}) ?_).trans (by simp)
              intro z hz; rw [Finset.mem_filter] at hz
              fin_cases z <;> simp at hz ⊢
              · exact absurd hz.symm h34
              · exact absurd hz h45
            have := hdegW 4 (by decide); omega
          exact ⟨2, 3, 5, 4, by decide, h23, h35, h45.symm, h24.symm⟩
      · have h53 : G.Adj 5 3 := by
          by_contra h53
          have hle : (({2, 3, 4, 5} : Finset (Fin 6)).filter (fun z => G.Adj 5 z)).card ≤ 1 := by
            refine (Finset.card_le_card (t := {4}) ?_).trans (by simp)
            intro z hz; rw [Finset.mem_filter] at hz
            fin_cases z <;> simp at hz ⊢
            · exact absurd hz.symm h25
            · exact absurd hz h53
          have := hdegW 5 (by decide); omega
        have h54 : G.Adj 5 4 := by
          by_contra h54
          have hle : (({2, 3, 4, 5} : Finset (Fin 6)).filter (fun z => G.Adj 5 z)).card ≤ 1 := by
            refine (Finset.card_le_card (t := {3}) ?_).trans (by simp)
            intro z hz; rw [Finset.mem_filter] at hz
            fin_cases z <;> simp at hz ⊢
            · exact absurd hz.symm h25
            · exact absurd hz h54
          have := hdegW 5 (by decide); omega
        exact ⟨2, 3, 5, 4, by decide, h23, h53.symm, h54, h24.symm⟩
      · have h43 : G.Adj 4 3 := by
          by_contra h43
          have hle : (({2, 3, 4, 5} : Finset (Fin 6)).filter (fun z => G.Adj 4 z)).card ≤ 1 := by
            refine (Finset.card_le_card (t := {5}) ?_).trans (by simp)
            intro z hz; rw [Finset.mem_filter] at hz
            fin_cases z <;> simp at hz ⊢
            · exact absurd hz.symm h24
            · exact absurd hz h43
          have := hdegW 4 (by decide); omega
        have h45 : G.Adj 4 5 := by
          by_contra h45
          have hle : (({2, 3, 4, 5} : Finset (Fin 6)).filter (fun z => G.Adj 4 z)).card ≤ 1 := by
            refine (Finset.card_le_card (t := {3}) ?_).trans (by simp)
            intro z hz; rw [Finset.mem_filter] at hz
            fin_cases z <;> simp at hz ⊢
            · exact absurd hz.symm h24
            · exact absurd hz h45
          have := hdegW 4 (by decide); omega
        exact ⟨2, 3, 4, 5, by decide, h23, h43.symm, h45, h25.symm⟩
      · exfalso
        have hle : (({2, 3, 4, 5} : Finset (Fin 6)).filter (fun z => G.Adj 2 z)).card ≤ 1 := by
          refine (Finset.card_le_card (t := {3}) ?_).trans (by simp)
          intro z hz; rw [Finset.mem_filter] at hz
          fin_cases z <;> simp at hz ⊢
          · exact absurd hz h24
          · exact absurd hz h25
        have := hdegW 2 (by decide); omega
      · have h34 : G.Adj 3 4 := by
          by_contra h34
          have hle : (({2, 3, 4, 5} : Finset (Fin 6)).filter (fun z => G.Adj 3 z)).card ≤ 1 := by
            refine (Finset.card_le_card (t := {5}) ?_).trans (by simp)
            intro z hz; rw [Finset.mem_filter] at hz
            fin_cases z <;> simp at hz ⊢
            · exact absurd hz.symm h23
            · exact absurd hz h34
          have := hdegW 3 (by decide); omega
        have h35 : G.Adj 3 5 := by
          by_contra h35
          have hle : (({2, 3, 4, 5} : Finset (Fin 6)).filter (fun z => G.Adj 3 z)).card ≤ 1 := by
            refine (Finset.card_le_card (t := {4}) ?_).trans (by simp)
            intro z hz; rw [Finset.mem_filter] at hz
            fin_cases z <;> simp at hz ⊢
            · exact absurd hz.symm h23
            · exact absurd hz h35
          have := hdegW 3 (by decide); omega
        exact ⟨2, 4, 3, 5, by decide, h24, h34.symm, h35, h25.symm⟩
      · exfalso
        have hle : (({2, 3, 4, 5} : Finset (Fin 6)).filter (fun z => G.Adj 2 z)).card ≤ 1 := by
          refine (Finset.card_le_card (t := {4}) ?_).trans (by simp)
          intro z hz; rw [Finset.mem_filter] at hz
          fin_cases z <;> simp at hz ⊢
          · exact absurd hz h23
          · exact absurd hz h25
        have := hdegW 2 (by decide); omega
      · exfalso
        have hle : (({2, 3, 4, 5} : Finset (Fin 6)).filter (fun z => G.Adj 2 z)).card ≤ 1 := by
          refine (Finset.card_le_card (t := {5}) ?_).trans (by simp)
          intro z hz; rw [Finset.mem_filter] at hz
          fin_cases z <;> simp at hz ⊢
          · exact absurd hz h23
          · exact absurd hz h24
        have := hdegW 2 (by decide); omega
      · exfalso
        have hle : (({2, 3, 4, 5} : Finset (Fin 6)).filter (fun z => G.Adj 2 z)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z hz
          fin_cases z <;> simp at hz ⊢
          · exact h23
          · exact h24
          · exact h25
        have := hdegW 2 (by decide); omega
    obtain ⟨a, b, c, d, hnd, hab, hbc, hcd, hda⟩ := hex_c4
    have hp := fin6_nodup_perms a b c d hnd
    have h0W : ∃ x : Fin 6, (x = a ∨ x = b ∨ x = c ∨ x = d) ∧ G.Adj 0 x := by
      by_contra hno0
      push Not at hno0
      have h1 := one_le_omegaPrime_of_isolated (H := G) (u := 0) (v := 1) (S₀ := {1}) {a, b, c, d}
        (by simp) (by simp [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2])
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (fun x hx y hy hadj => by
          rcases hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 y with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hadj.symm (hno0 x (by simpa using hx))
          · exact absurd (by simp) hy
          · simp
          · simp
          · simp
          · simp)
      have := hBBV {1} h1; simp only [Finset.card_singleton] at this; omega
    have h1W : ∃ x : Fin 6, (x = a ∨ x = b ∨ x = c ∨ x = d) ∧ G.Adj 1 x := by
      by_contra hno1
      push Not at hno1
      have h1 := one_le_omegaPrime_of_isolated (H := G) (u := 0) (v := 1) (S₀ := {0}) {a, b, c, d}
        (by simp) (by simp [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1])
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (fun x hx y hy hadj => by
          rcases hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 y with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (by simp) hy
          · exact absurd hadj.symm (hno1 x (by simpa using hx))
          · simp
          · simp
          · simp
          · simp)
      have := hBBV {0} h1; simp only [Finset.card_singleton] at this; omega
    have hrot : ∃ a' b' c' d' : Fin 6,
        [0, a', b', c', d', 1].Nodup ∧
        G.Adj a' b' ∧ G.Adj b' c' ∧ G.Adj c' d' ∧ G.Adj d' a' ∧ G.Adj 0 a' ∧
        ∃ y : Fin 6, (y = a' ∨ y = b' ∨ y = c' ∨ y = d') ∧ G.Adj 1 y := by
      rcases h0W with ⟨x, hx | hx | hx | hx, h0x⟩
      · rw [hx] at h0x; exact ⟨a, b, c, d, hnd, hab, hbc, hcd, hda, h0x, h1W⟩
      · rw [hx] at h0x; exact ⟨b, c, d, a, hp.1, hbc, hcd, hda, hab, h0x, by
          rcases h1W with ⟨y, hy, h1y⟩; exact ⟨y, by tauto, h1y⟩⟩
      · rw [hx] at h0x; exact ⟨c, d, a, b, hp.2.1, hcd, hda, hab, hbc, h0x, by
          rcases h1W with ⟨y, hy, h1y⟩; exact ⟨y, by tauto, h1y⟩⟩
      · rw [hx] at h0x; exact ⟨d, a, b, c, hp.2.2.1, hda, hab, hbc, hcd, h0x, by
          rcases h1W with ⟨y, hy, h1y⟩; exact ⟨y, by tauto, h1y⟩⟩
    obtain ⟨x0, x1, x2, x3, hnd', h01, h12, h23, h30, h0_x0, h1W'⟩ := hrot
    have hp' := fin6_nodup_perms x0 x1 x2 x3 hnd'
    have hall6 := hp'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h1_x1 : ¬G.Adj 1 x1 := fun h =>
      hnoG (hasHamPath_of_chain6 hp'.2.2.2.1 h0_x0 h30.symm h23.symm h12.symm h.symm)
    have h1_x3 : ¬G.Adj 1 x3 := fun h =>
      hnoG (hasHamPath_of_chain6 hnd' h0_x0 h01 h12 h23 h.symm)
    by_cases h1_x2 : G.Adj 1 x2
    · have h0_x1 : ¬G.Adj 0 x1 := fun h =>
        hnoG (hasHamPath_of_chain6 hp'.2.2.2.2.1 h h01.symm h30.symm h23.symm h1_x2.symm)
      have h0_x3 : ¬G.Adj 0 x3 := fun h =>
        hnoG (hasHamPath_of_chain6 hp'.2.2.2.2.2.1 h h30 h01 h12 h1_x2.symm)
      have h_x1x3 : ¬G.Adj x1 x3 := fun h =>
        hnoG (hasHamPath_of_chain6 hp'.2.2.2.2.2.2.1 h0_x0 h01 h h23.symm h1_x2.symm)
      have h2 := two_le_omegaPrime_of_two_isolated (H := G) (u := 0) (v := 1) (S₀ := {x0, x2})
        {x1} {x3} (by simp) (by simp)
        hp'.2.2.2.2.2.2.2.2.1
        hp'.2.2.2.2.2.2.2.2.2.1
        hp'.2.2.2.2.2.2.2.2.2.2.1
        hp'.2.2.2.2.2.2.2.2.2.2.2.1
        hp'.2.2.2.2.2.2.2.2.2.2.2.2.1
        (fun a ha y hy hadj => by
          rw [Finset.mem_singleton.mp ha] at hadj
          rcases hall6 y with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hadj.symm h0_x1
          · exact absurd hadj.symm h1_x1
          · exact absurd (by simp) hy
          · simp
          · exact absurd (by simp) hy
          · exact absurd hadj h_x1x3)
        (fun b hb y hy hadj => by
          rw [Finset.mem_singleton.mp hb] at hadj
          rcases hall6 y with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hadj.symm h0_x3
          · exact absurd hadj.symm h1_x3
          · exact absurd (by simp) hy
          · exact absurd hadj.symm h_x1x3
          · exact absurd (by simp) hy
          · simp)
      have hS2 : ({x0, x2} : Finset (Fin 6)).card ≤ 2 := Finset.card_le_two
      have := hBBV {x0, x2} (by omega)
      omega
    · have h1_x0 : G.Adj 1 x0 := by
        obtain ⟨y, hyW, h1y⟩ := h1W'
        rcases hyW with rfl | rfl | rfl | rfl
        · exact h1y
        · exact absurd h1y h1_x1
        · exact absurd h1y h1_x2
        · exact absurd h1y h1_x3
      have h0_x1 : ¬G.Adj 0 x1 := fun h =>
        hnoG (hasHamPath_of_chain6 hp'.1 h h12 h23 h30 h1_x0.symm)
      have hnd_rev : [0, x3, x2, x1, x0, 1].Nodup := by
        have h := hnd'
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at h ⊢
        grind
      have h0_x3 : ¬G.Adj 0 x3 := fun h =>
        hnoG (hasHamPath_of_chain6 hnd_rev h h23.symm h12.symm h01.symm h1_x0.symm)
      by_cases h0_x2 : G.Adj 0 x2
      · have h_x1x3 : ¬G.Adj x1 x3 := fun h =>
          hnoG (hasHamPath_of_chain6 hp'.2.2.2.2.2.2.2.1 h0_x2 h23 h.symm h01.symm h1_x0.symm)
        have h2 := two_le_omegaPrime_of_two_isolated (H := G) (u := 0) (v := 1) (S₀ := {x0, x2})
          {x1} {x3} (by simp) (by simp)
          hp'.2.2.2.2.2.2.2.2.1
          hp'.2.2.2.2.2.2.2.2.2.1
          hp'.2.2.2.2.2.2.2.2.2.2.1
          hp'.2.2.2.2.2.2.2.2.2.2.2.1
          hp'.2.2.2.2.2.2.2.2.2.2.2.2.1
          (fun a ha y hy hadj => by
            rw [Finset.mem_singleton.mp ha] at hadj
            rcases hall6 y with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hadj.symm h0_x1
            · exact absurd hadj.symm h1_x1
            · exact absurd (by simp) hy
            · simp
            · exact absurd (by simp) hy
            · exact absurd hadj h_x1x3)
          (fun b hb y hy hadj => by
            rw [Finset.mem_singleton.mp hb] at hadj
            rcases hall6 y with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hadj.symm h0_x3
            · exact absurd hadj.symm h1_x3
            · exact absurd (by simp) hy
            · exact absurd hadj.symm h_x1x3
            · exact absurd (by simp) hy
            · simp)
        have hS2 : ({x0, x2} : Finset (Fin 6)).card ≤ 2 := Finset.card_le_two
        have := hBBV {x0, x2} (by omega)
        omega
      · have h1 := one_le_omegaPrime_of_isolated (H := G) (u := 0) (v := 1) (S₀ := {x0})
          {x1, x2, x3} (by simp)
          hp'.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hp'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (fun a ha y hy hadj => by
            rcases hall6 y with rfl | rfl | rfl | rfl | rfl | rfl
            · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl | rfl
              · exact absurd hadj.symm h0_x1
              · exact absurd hadj.symm h0_x2
              · exact absurd hadj.symm h0_x3
            · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl | rfl
              · exact absurd hadj.symm h1_x1
              · exact absurd hadj.symm h1_x2
              · exact absurd hadj.symm h1_x3
            · exact absurd (by simp) hy
            · simp
            · simp
            · simp)
        have := hBBV {x0} h1; simp only [Finset.card_singleton] at this; omega
  · -- n = 7: W = {2, 3, 4, 5, 6}.
    change ¬HasHamiltonianPathBetween G 0 1 at hnoG
    have hBBV : ∀ S₀ : Finset (Fin 7), 1 ≤ omegaPrime G 0 1 S₀ → 2 * omegaPrime G 0 1 S₀ ≤ S₀.card := hBBV
    let Wset : Finset (Fin 7) := {2, 3, 4, 5, 6}
    have hW_mem := fin7_mem_W
    have halphaW : ∀ a b c : Fin 7, a ∈ Wset → b ∈ Wset → c ∈ Wset →
        a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c := by
      intro a b c ha hb hc hab hac hbc
      by_contra hnoE
      push Not at hnoE
      let S₀ : Finset (Fin 7) := ({a, b, c} : Finset (Fin 7))ᶜ
      have hcard3 : ({a, b, c} : Finset (Fin 7)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hbc]
        · simp [hab, hac]
      have hcardS : S₀.card = 4 := by
        rw [Finset.card_compl, Fintype.card_fin]; omega
      have h3 : ({a, b, c} : Finset (Fin 7)).card ≤ omegaPrime G 0 1 S₀ := by
        refine card_le_omegaPrime_of_adj_eq (H := G) (u := 0) (v := 1) (S₀ := S₀)
          (fun x => x.1) (fun x y hadj => ?_) {a, b, c}
          (fun x hx hmem => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hx with h0 | h1 <;> rcases hmem with h | h | h
            · exact ((hW_mem a).mp ha).1 (h.symm.trans h0)
            · exact ((hW_mem b).mp hb).1 (h.symm.trans h0)
            · exact ((hW_mem c).mp hc).1 (h.symm.trans h0)
            · exact ((hW_mem a).mp ha).2 (h.symm.trans h1)
            · exact ((hW_mem b).mp hb).2 (h.symm.trans h1)
            · exact ((hW_mem c).mp hc).2 (h.symm.trans h1))
          (fun z hz => ⟨⟨z, by simp only [S₀, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_compl, not_not]; exact hz⟩, rfl⟩)
        · have hx : x.1 ∈ ({a, b, c} : Finset (Fin 7)) := by
            have := x.2
            simp only [S₀, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_compl, not_not] at this
            exact this
          have hy : y.1 ∈ ({a, b, c} : Finset (Fin 7)) := by
            have := y.2
            simp only [S₀, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_compl, not_not] at this
            exact this
          change G.Adj x.1 y.1 at hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with hxa | hxb | hxc <;> rcases hy with hya | hyb | hyc
          · rw [hxa, hya] at hadj; exact absurd hadj (G.loopless.irrefl _)
          · rw [hxa, hyb] at hadj; exact absurd hadj hnoE.1
          · rw [hxa, hyc] at hadj; exact absurd hadj hnoE.2.1
          · rw [hxb, hya] at hadj; exact absurd hadj.symm hnoE.1
          · rw [hxb, hyb] at hadj; exact absurd hadj (G.loopless.irrefl _)
          · rw [hxb, hyc] at hadj; exact absurd hadj hnoE.2.2
          · rw [hxc, hya] at hadj; exact absurd hadj.symm hnoE.2.1
          · rw [hxc, hyb] at hadj; exact absurd hadj.symm hnoE.2.2
          · rw [hxc, hyc] at hadj; exact absurd hadj (G.loopless.irrefl _)
      rw [hcard3] at h3
      have := hBBV S₀ (by omega)
      omega
    have h2connW : ∀ x ∈ Wset, ∀ A B : Finset (Fin 7),
        A.Nonempty → B.Nonempty → Disjoint A B → A ∪ B = Wset \ {x} →
        ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
      intro x hx A B hA hB hAB hAB_eq
      by_contra hnoE
      push Not at hnoE
      let S₀ : Finset (Fin 7) := {0, 1, x}
      have hAsub : A ⊆ Wset \ {x} := hAB_eq ▸ Finset.subset_union_left
      have hBsub : B ⊆ Wset \ {x} := hAB_eq ▸ Finset.subset_union_right
      have h2 := two_le_omegaPrime_of_two_isolated (H := G) (u := 0) (v := 1) (S₀ := S₀)
        A B hA hB hAB
        (by rw [Finset.disjoint_left]; intro z hz hzS
            have hz' := Finset.mem_sdiff.mp (hAsub hz)
            simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hzS
            rcases hzS with rfl | rfl | rfl
            · exact ((hW_mem 0).mp hz'.1).1 rfl
            · exact ((hW_mem 1).mp hz'.1).2 rfl
            · exact hz'.2 (by simp))
        (by rw [Finset.disjoint_left]; intro z hz hzS
            have hz' := Finset.mem_sdiff.mp (hBsub hz)
            simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hzS
            rcases hzS with rfl | rfl | rfl
            · exact ((hW_mem 0).mp hz'.1).1 rfl
            · exact ((hW_mem 1).mp hz'.1).2 rfl
            · exact hz'.2 (by simp))
        ⟨fun h => ((hW_mem 0).mp (Finset.mem_sdiff.mp (hAsub h)).1).1 rfl,
         fun h => ((hW_mem 1).mp (Finset.mem_sdiff.mp (hAsub h)).1).2 rfl⟩
        ⟨fun h => ((hW_mem 0).mp (Finset.mem_sdiff.mp (hBsub h)).1).1 rfl,
         fun h => ((hW_mem 1).mp (Finset.mem_sdiff.mp (hBsub h)).1).2 rfl⟩
        (fun a ha y hy hadj => by
          have hyW : y ∈ A ∪ B := by
            rw [hAB_eq, Finset.mem_sdiff, Finset.mem_singleton]
            refine ⟨(hW_mem y).mpr ⟨fun h => hy (by simp [S₀, h]), fun h => hy (by simp [S₀, h])⟩,
              fun h => hy (by simp [S₀, h])⟩
          rcases Finset.mem_union.mp hyW with hyA | hyB
          · exact hyA
          · exact absurd hadj (hnoE a ha y hyB))
        (fun b hb y hy hadj => by
          have hyW : y ∈ A ∪ B := by
            rw [hAB_eq, Finset.mem_sdiff, Finset.mem_singleton]
            refine ⟨(hW_mem y).mpr ⟨fun h => hy (by simp [S₀, h]), fun h => hy (by simp [S₀, h])⟩,
              fun h => hy (by simp [S₀, h])⟩
          rcases Finset.mem_union.mp hyW with hyA | hyB
          · exact absurd hadj.symm (hnoE y hyA b hb)
          · exact hyB)
      have hS3 : S₀.card ≤ 3 := Finset.card_le_three
      have := hBBV S₀ (by omega)
      omega
    have hex_c5 : ∃ a b c d e : Fin 7,
        [0, a, b, c, d, e, 1].Nodup ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a := by
      have hdegW5 : ∀ w ∈ Wset, 2 ≤ (Wset.filter (fun z => G.Adj w z)).card := by
        intro w hw
        by_contra hlt2
        let nw := Wset.filter (fun z => G.Adj w z)
        have hle1 : nw.card ≤ 1 := by dsimp only [nw]; omega
        have hex_x : ∃ x ∈ Wset, x ≠ w ∧ nw ⊆ {x} := by
          by_cases hne : nw.Nonempty
          · have h1 : nw.card = 1 := by have := hne.card_pos; omega
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
            have hx_mem : x ∈ nw := by rw [hx]; simp
            exact ⟨x, (Finset.mem_filter.mp hx_mem).1,
              fun h => G.loopless.irrefl w (h ▸ (Finset.mem_filter.mp hx_mem).2), by rw [hx]⟩
          · have h0 : nw = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
            obtain ⟨x, hxW, hxw⟩ := fin7_W_other w hw
            exact ⟨x, hxW, hxw, by simp [h0]⟩
        obtain ⟨x, hxW, hxw, hnw_sub⟩ := hex_x
        let B := (Wset \ {x}) \ {w}
        have hBne : B.Nonempty := Finset.card_pos.mp (by
          rw [fin7_W_sdiff2_card w x hw hxW hxw]; decide)
        obtain ⟨a, ha, b, hb, hadj⟩ := h2connW x hxW {w} B (by simp) hBne (by simp [B])
          (by ext z; simp only [B, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff]
              by_cases hzw : z = w
              · subst hzw; simp [hw, Ne.symm hxw]
              · simp [hzw])
        rw [Finset.mem_singleton.mp ha] at hadj
        have hbW : b ∈ Wset := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).1
        have hbx : b ≠ x := by simpa using (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).2
        have hbnw : b ∈ nw := Finset.mem_filter.mpr ⟨hbW, hadj⟩
        exact hbx (Finset.mem_singleton.mp (hnw_sub hbnw))
      have hc5_of_c4 : ∀ a b c d e : Fin 7,
          [0, a, b, c, d, e, 1].Nodup →
          G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
          ∃ a' b' c' d' e' : Fin 7,
            [0, a', b', c', d', e', 1].Nodup ∧
            G.Adj a' b' ∧ G.Adj b' c' ∧ G.Adj c' d' ∧ G.Adj d' e' ∧ G.Adj e' a' := by
        intro a b c d e hnd hab hbc hcd hda
        have hf := fin7_nodup_c4_helpers a b c d e hnd
        have haW := hf.1; have hbW := hf.2.1; have hcW := hf.2.2.1
        have hdW := hf.2.2.2.1; have heW := hf.2.2.2.2.1
        have hW_eq := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have hne_ge2 : 2 ≤ (({a, b, c, d} : Finset (Fin 7)).filter (fun z => G.Adj e z)).card := by
          have hsub : Wset.filter (fun z => G.Adj e z) ⊆
              ({a, b, c, d} : Finset (Fin 7)).filter (fun z => G.Adj e z) := by
            intro z hz
            rw [Finset.mem_filter] at hz ⊢
            refine ⟨?_, hz.2⟩
            rcases hW_eq z hz.1 with rfl | rfl | rfl | rfl | rfl
            · simp
            · simp
            · simp
            · simp
            · exact absurd hz.2 (G.loopless.irrefl _)
          exact (hdegW5 e heW).trans (Finset.card_le_card hsub)
        by_cases hea : G.Adj e a <;> by_cases heb : G.Adj e b <;>
            by_cases hec : G.Adj e c <;> by_cases hed : G.Adj e d
        all_goals try exact ⟨a, e, b, c, d, hf.2.2.2.2.2.1, hea.symm, heb, hbc, hcd, hda⟩
        all_goals try exact ⟨a, b, e, c, d, hf.2.2.2.2.2.2.1, hab, heb.symm, hec, hcd, hda⟩
        all_goals try exact ⟨a, b, c, e, d, hf.2.2.2.2.2.2.2.1, hab, hbc, hec.symm, hed, hda⟩
        all_goals try exact ⟨a, b, c, d, e, hnd, hab, hbc, hcd, hed.symm, hea⟩
        all_goals try (
          have hbd : G.Adj b d := by
            rcases halphaW b d e hbW hdW heW
              hf.2.2.2.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.2.2.1
              hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h | h | h
            · exact h
            · exact absurd h.symm heb
            · exact absurd h.symm hed
          exact ⟨a, b, d, c, e, hf.2.2.2.2.2.2.2.2.1, hab, hbd, hcd.symm, hec.symm, hea⟩)
        all_goals try (
          have hac : G.Adj a c := by
            rcases halphaW a c e haW hcW heW
              hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h | h | h
            · exact h
            · exact absurd h.symm hea
            · exact absurd h.symm hec
          exact ⟨b, c, a, d, e, hf.2.2.2.2.2.2.2.2.2.1, hbc, hac.symm, hda.symm, hed.symm, heb⟩)
        all_goals
          exfalso
          have hle1 : (({a, b, c, d} : Finset (Fin 7)).filter (fun z => G.Adj e z)).card ≤ 1 := by
            have h4 := hf.2.2.2.2.2.2.2.2.2.2.1
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h4
            rw [Finset.card_filter,
              Finset.sum_insert (by simp [h4.1]), Finset.sum_insert (by simp [h4.2.1]),
              Finset.sum_insert (by simp [h4.2.2.1]), Finset.sum_singleton]
            simp only [*]
            decide
          omega
      have hex_nb2 : ∃ u₁ u₂ v₁ v₂ : Fin 7,
          [0, 2, u₁, u₂, v₁, v₂, 1].Nodup ∧ G.Adj 2 u₁ ∧ G.Adj 2 u₂ := by
        have h2 := hdegW5 2 (by decide)
        by_cases h23 : G.Adj 2 3 <;> by_cases h24 : G.Adj 2 4 <;>
            by_cases h25 : G.Adj 2 5 <;> by_cases h26 : G.Adj 2 6
        all_goals try exact ⟨3, 4, 5, 6, by decide, h23, h24⟩
        all_goals try exact ⟨3, 5, 4, 6, by decide, h23, h25⟩
        all_goals try exact ⟨3, 6, 4, 5, by decide, h23, h26⟩
        all_goals try exact ⟨4, 5, 3, 6, by decide, h24, h25⟩
        all_goals try exact ⟨4, 6, 3, 5, by decide, h24, h26⟩
        all_goals try exact ⟨5, 6, 3, 4, by decide, h25, h26⟩
        all_goals
          exfalso
          have hle1 : (Wset.filter (fun z => G.Adj 2 z)).card ≤ 1 := by
            have hW2 : Wset = {2, 3, 4, 5, 6} := rfl
            rw [hW2, Finset.card_filter]
            rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
              Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
            have h22 : ¬G.Adj 2 2 := G.loopless.irrefl 2
            simp [*]
          omega
      obtain ⟨u₁, u₂, v₁, v₂, hnd2, h2u1, h2u2⟩ := hex_nb2
      have hn2 := fin7_nb2_helpers u₁ u₂ v₁ v₂ hnd2
      rcases hn2 with ⟨hu1W, hu2W, hv1W, hv2W, hu1v1, hu1v2, hu2v1, hu2v2, hv1v2_ne,
        hnd_a, hnd_b, hnd_c, hnd_d, hnd_e, hnd_f, hnd_g, hnd_h, hnd_i, hnd_j,
        hd1, hu1_eq, hd2, hu2_eq, hd3, h2_eq1, hd4, h2_eq2, hd5, h2_eq3, hW5_eq⟩
      by_cases hv1u1 : G.Adj v₁ u₁ <;> by_cases hv1u2 : G.Adj v₁ u₂
      · exact hc5_of_c4 2 u₁ v₁ u₂ v₂ hnd_a h2u1 hv1u1.symm hv1u2 h2u2.symm
      · by_cases hv2u1 : G.Adj v₂ u₁ <;> by_cases hv2u2 : G.Adj v₂ u₂
        · exact hc5_of_c4 2 u₁ v₂ u₂ v₁ hnd_b h2u1 hv2u1.symm hv2u2 h2u2.symm
        · have h2_v : G.Adj 2 v₁ ∨ G.Adj 2 v₂ := by
            obtain ⟨a, ha, b, hb, hadj⟩ := h2connW u₁ hu1W {v₁, v₂} {2, u₂}
              (by simp) (by simp) hd1 hu1_eq
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact Or.inl hadj.symm
            · exact absurd hadj hv1u2
            · exact Or.inr hadj.symm
            · exact absurd hadj hv2u2
          have hv1v2 : G.Adj v₁ v₂ := by
            rcases halphaW u₂ v₁ v₂ hu2W hv1W hv2W hu2v1 hu2v2 hv1v2_ne with h | h | h
            · exact absurd h.symm hv1u2
            · exact absurd h.symm hv2u2
            · exact h
          rcases h2_v with h2v1 | h2v2
          · exact hc5_of_c4 2 v₁ v₂ u₁ u₂ hnd_c h2v1 hv1v2 hv2u1 h2u1.symm
          · exact hc5_of_c4 2 v₂ v₁ u₁ u₂ hnd_d h2v2 hv1v2.symm hv1u1 h2u1.symm
        · by_cases hv1v2 : G.Adj v₁ v₂
          · exact ⟨2, u₁, v₁, v₂, u₂, hnd_e, h2u1, hv1u1.symm, hv1v2, hv2u2, h2u2.symm⟩
          · have h2v1 : G.Adj 2 v₁ := by
              by_contra h2v1
              have hle1 : (Wset.filter (fun z => G.Adj v₁ z)).card ≤ 1 := by
                refine (Finset.card_le_card (t := {u₁}) ?_).trans (by simp)
                intro z hz; rw [Finset.mem_filter] at hz
                rcases hW5_eq z hz.1 with rfl | rfl | rfl | rfl | rfl
                · exact absurd hz.2.symm h2v1
                · simp
                · exact absurd hz.2 hv1u2
                · exact absurd hz.2 (G.loopless.irrefl _)
                · exact absurd hz.2 hv1v2
              have := hdegW5 v₁ hv1W; omega
            have h2v2 : G.Adj 2 v₂ := by
              by_contra h2v2
              have hle1 : (Wset.filter (fun z => G.Adj v₂ z)).card ≤ 1 := by
                refine (Finset.card_le_card (t := {u₂}) ?_).trans (by simp)
                intro z hz; rw [Finset.mem_filter] at hz
                rcases hW5_eq z hz.1 with rfl | rfl | rfl | rfl | rfl
                · exact absurd hz.2.symm h2v2
                · exact absurd hz.2 hv2u1
                · simp
                · exact absurd hz.2.symm hv1v2
                · exact absurd hz.2 (G.loopless.irrefl _)
              have := hdegW5 v₂ hv2W; omega
            have hu1u2 : G.Adj u₁ u₂ := by
              obtain ⟨a, ha, b, hb, hadj⟩ := h2connW 2 (by decide) {u₁, v₁} {u₂, v₂}
                (by simp) (by simp) hd3 h2_eq1
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hadj
              · exact hadj
              · exact absurd hadj.symm hv2u1
              · exact absurd hadj hv1u2
              · exact absurd hadj hv1v2
            exact ⟨2, v₁, u₁, u₂, v₂, hnd_f, h2v1, hv1u1, hu1u2, hv2u2.symm, h2v2.symm⟩
        · have h2v2 : G.Adj 2 v₂ := by
            by_contra h2v2
            have hle1 : (Wset.filter (fun z => G.Adj v₂ z)).card ≤ 1 := by
              refine (Finset.card_le_card (t := {v₁}) ?_).trans (by simp)
              intro z hz; rw [Finset.mem_filter] at hz
              rcases hW5_eq z hz.1 with rfl | rfl | rfl | rfl | rfl
              · exact absurd hz.2.symm h2v2
              · exact absurd hz.2 hv2u1
              · exact absurd hz.2 hv2u2
              · simp
              · exact absurd hz.2 (G.loopless.irrefl _)
            have := hdegW5 v₂ hv2W; omega
          have hv1v2 : G.Adj v₁ v₂ := by
            by_contra hv1v2
            have hle1 : (Wset.filter (fun z => G.Adj v₂ z)).card ≤ 1 := by
              refine (Finset.card_le_card (t := {2}) ?_).trans (by simp)
              intro z hz; rw [Finset.mem_filter] at hz
              rcases hW5_eq z hz.1 with rfl | rfl | rfl | rfl | rfl
              · simp
              · exact absurd hz.2 hv2u1
              · exact absurd hz.2 hv2u2
              · exact absurd hz.2.symm hv1v2
              · exact absurd hz.2 (G.loopless.irrefl _)
            have := hdegW5 v₂ hv2W; omega
          exact hc5_of_c4 2 u₁ v₁ v₂ u₂ hnd_e h2u1 hv1u1.symm hv1v2 h2v2.symm
      · by_cases hv2u1 : G.Adj v₂ u₁ <;> by_cases hv2u2 : G.Adj v₂ u₂
        · exact hc5_of_c4 2 u₁ v₂ u₂ v₁ hnd_b h2u1 hv2u1.symm hv2u2 h2u2.symm
        · by_cases hv1v2 : G.Adj v₁ v₂
          · exact ⟨2, u₂, v₁, v₂, u₁, hnd_g, h2u2, hv1u2.symm, hv1v2, hv2u1, h2u1.symm⟩
          · have h2v1 : G.Adj 2 v₁ := by
              by_contra h2v1
              have hle1 : (Wset.filter (fun z => G.Adj v₁ z)).card ≤ 1 := by
                refine (Finset.card_le_card (t := {u₂}) ?_).trans (by simp)
                intro z hz; rw [Finset.mem_filter] at hz
                rcases hW5_eq z hz.1 with rfl | rfl | rfl | rfl | rfl
                · exact absurd hz.2.symm h2v1
                · exact absurd hz.2 hv1u1
                · simp
                · exact absurd hz.2 (G.loopless.irrefl _)
                · exact absurd hz.2 hv1v2
              have := hdegW5 v₁ hv1W; omega
            have h2v2 : G.Adj 2 v₂ := by
              by_contra h2v2
              have hle1 : (Wset.filter (fun z => G.Adj v₂ z)).card ≤ 1 := by
                refine (Finset.card_le_card (t := {u₁}) ?_).trans (by simp)
                intro z hz; rw [Finset.mem_filter] at hz
                rcases hW5_eq z hz.1 with rfl | rfl | rfl | rfl | rfl
                · exact absurd hz.2.symm h2v2
                · simp
                · exact absurd hz.2 hv2u2
                · exact absurd hz.2.symm hv1v2
                · exact absurd hz.2 (G.loopless.irrefl _)
              have := hdegW5 v₂ hv2W; omega
            have hu1u2 : G.Adj u₁ u₂ := by
              obtain ⟨a, ha, b, hb, hadj⟩ := h2connW 2 (by decide) {u₁, v₂} {u₂, v₁}
                (by simp) (by simp) hd4 h2_eq2
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hadj
              · exact hadj
              · exact absurd hadj.symm hv1u1
              · exact absurd hadj hv2u2
              · exact absurd hadj.symm hv1v2
            exact ⟨2, v₂, u₁, u₂, v₁, hnd_h, h2v2, hv2u1, hu1u2, hv1u2.symm, h2v1.symm⟩
        · have h2_v : G.Adj 2 v₁ ∨ G.Adj 2 v₂ := by
            obtain ⟨a, ha, b, hb, hadj⟩ := h2connW u₂ hu2W {v₁, v₂} {2, u₁}
              (by simp) (by simp) hd2 hu2_eq
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hadj
            · exact Or.inl hadj.symm
            · exact absurd hadj hv1u1
            · exact Or.inr hadj.symm
            · exact absurd hadj hv2u1
          have hv1v2 : G.Adj v₁ v₂ := by
            rcases halphaW u₁ v₁ v₂ hu1W hv1W hv2W hu1v1 hu1v2 hv1v2_ne with h | h | h
            · exact absurd h.symm hv1u1
            · exact absurd h.symm hv2u1
            · exact h
          rcases h2_v with h2v1 | h2v2
          · exact hc5_of_c4 2 v₁ v₂ u₂ u₁ hnd_i h2v1 hv1v2 hv2u2 h2u2.symm
          · exact hc5_of_c4 2 v₂ v₁ u₂ u₁ hnd_j h2v2 hv1v2.symm hv1u2 h2u2.symm
        · have h2v2 : G.Adj 2 v₂ := by
            by_contra h2v2
            have hle1 : (Wset.filter (fun z => G.Adj v₂ z)).card ≤ 1 := by
              refine (Finset.card_le_card (t := {v₁}) ?_).trans (by simp)
              intro z hz; rw [Finset.mem_filter] at hz
              rcases hW5_eq z hz.1 with rfl | rfl | rfl | rfl | rfl
              · exact absurd hz.2.symm h2v2
              · exact absurd hz.2 hv2u1
              · exact absurd hz.2 hv2u2
              · simp
              · exact absurd hz.2 (G.loopless.irrefl _)
            have := hdegW5 v₂ hv2W; omega
          have hv1v2 : G.Adj v₁ v₂ := by
            by_contra hv1v2
            have hle1 : (Wset.filter (fun z => G.Adj v₂ z)).card ≤ 1 := by
              refine (Finset.card_le_card (t := {2}) ?_).trans (by simp)
              intro z hz; rw [Finset.mem_filter] at hz
              rcases hW5_eq z hz.1 with rfl | rfl | rfl | rfl | rfl
              · simp
              · exact absurd hz.2 hv2u1
              · exact absurd hz.2 hv2u2
              · exact absurd hz.2.symm hv1v2
              · exact absurd hz.2 (G.loopless.irrefl _)
            have := hdegW5 v₂ hv2W; omega
          exact hc5_of_c4 2 u₂ v₁ v₂ u₁ hnd_g h2u2 hv1u2.symm hv1v2 h2v2.symm
      · have h2v1 : G.Adj 2 v₁ := by
          by_contra h2v1
          have hle1 : (Wset.filter (fun z => G.Adj v₁ z)).card ≤ 1 := by
            refine (Finset.card_le_card (t := {v₂}) ?_).trans (by simp)
            intro z hz; rw [Finset.mem_filter] at hz
            rcases hW5_eq z hz.1 with rfl | rfl | rfl | rfl | rfl
            · exact absurd hz.2.symm h2v1
            · exact absurd hz.2 hv1u1
            · exact absurd hz.2 hv1u2
            · exact absurd hz.2 (G.loopless.irrefl _)
            · simp
          have := hdegW5 v₁ hv1W; omega
        have hv1v2 : G.Adj v₁ v₂ := by
          by_contra hv1v2
          have hle1 : (Wset.filter (fun z => G.Adj v₁ z)).card ≤ 1 := by
            refine (Finset.card_le_card (t := {2}) ?_).trans (by simp)
            intro z hz; rw [Finset.mem_filter] at hz
            rcases hW5_eq z hz.1 with rfl | rfl | rfl | rfl | rfl
            · simp
            · exact absurd hz.2 hv1u1
            · exact absurd hz.2 hv1u2
            · exact absurd hz.2 (G.loopless.irrefl _)
            · exact absurd hz.2 hv1v2
          have := hdegW5 v₁ hv1W; omega
        obtain ⟨a, ha, b, hb, hadj⟩ := h2connW 2 (by decide) {v₁, v₂} {u₁, u₂}
          (by simp) (by simp) hd5 h2_eq3
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hadj
        · exact absurd hadj hv1u1
        · exact absurd hadj hv1u2
        · exact hc5_of_c4 2 v₁ v₂ u₁ u₂ hnd_c h2v1 hv1v2 hadj h2u1.symm
        · exact hc5_of_c4 2 v₁ v₂ u₂ u₁ hnd_i h2v1 hv1v2 hadj h2u2.symm
    obtain ⟨w0, w1, w2, w3, w4, hnd5, h01, h12, h23, h34, h40⟩ := hex_c5
    exact gadget_barrier_n7_c5 G hnoG hBBV w0 w1 w2 w3 w4 hnd5 h01 h12 h23 h34 h40

/-! ### BBV's Concrete 7-Vertex Chordal Gadget `M` and 8-Vertex Cycle-Based Gadget `L` -/

/-- Edge list of BBV's 7-vertex chordal gadget `(M, u=0, v=1)` (`charter_check.py`). -/
def bbvGadgetMEdges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 4), (1, 2), (1, 4), (1, 5), (1, 6),
   (2, 4), (2, 5), (3, 4), (3, 6), (4, 6)]

/-- BBV's 7-vertex chordal gadget `M` on `Fin 7` with ports `0, 1`. -/
def bbvGadgetM : SimpleGraph (Fin 7) :=
  graphOfEdgeList 7 bbvGadgetMEdges

instance instDecidableRelBBVGadgetM : DecidableRel bbvGadgetM.Adj :=
  instDecidableRelGraphOfEdgeList 7 bbvGadgetMEdges

/-- Edge list of BBV's explicitly encoded 8-vertex cycle-based gadget `(L, u=0, v=1)` (with an induced 4-cycle core `{2, 3, 4, 5}`, distinct from the clique-core chordal 4-sun). -/
def bbvGadgetLEdges : List (ℕ × ℕ) :=
  [(0, 3), (0, 4), (1, 2), (1, 5), (2, 3), (2, 5), (2, 7),
   (3, 4), (3, 7), (4, 5), (4, 6), (5, 6)]

/-- BBV's explicitly encoded 8-vertex cycle-based gadget `L` on `Fin 8` with ports `0, 1` (induced 4-cycle core `{2, 3, 4, 5}`, not the clique-core chordal 4-sun). -/
def bbvGadgetL : SimpleGraph (Fin 8) :=
  graphOfEdgeList 8 bbvGadgetLEdges

instance instDecidableRelBBVGadgetL : DecidableRel bbvGadgetL.Adj :=
  instDecidableRelGraphOfEdgeList 8 bbvGadgetLEdges

/-- Extract a vertex ordering `e : Fin n ≃ Fin n` from a Hamiltonian `(u, v)`-path with
`e 0 = u`, `e (n - 1) = v`, and consecutive vertices adjacent. -/
theorem hasHamPath_exists_order {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hp : HasHamiltonianPathBetween G u v) :
    ∃ e : Fin n ≃ Fin n, e ⟨0, by omega⟩ = u ∧ e ⟨n - 1, by omega⟩ = v ∧
      ∀ i : ℕ, (hi : i + 1 < n) → G.Adj (e ⟨i, by omega⟩) (e ⟨i + 1, hi⟩) := by
  obtain ⟨p, hpH⟩ := hp
  have hlen : p.length = n - 1 := by
    have := hpH.length_eq; simpa using this
  have hsupp : p.support.length = n := by
    have := hpH.length_support; simpa using this
  let e : Fin n ≃ Fin n := (Fin.castOrderIso hsupp).toEquiv.symm.trans hpH.getVertEquiv
  refine ⟨e, ?_, ?_, fun i hi => ?_⟩
  · change p.getVert 0 = u; exact p.getVert_zero
  · change p.getVert (n - 1) = v; rw [← hlen]; exact p.getVert_length
  · change G.Adj (p.getVert i) (p.getVert (i + 1))
    exact p.adj_getVert_succ (by omega)

/-- `bbvGadgetM` has NO Hamiltonian `(0, 1)`-path. -/
theorem bbvGadgetM_no_ham_path : ¬HasHamiltonianPathBetween bbvGadgetM 0 1 := by
  intro hp
  obtain ⟨e, h0_, h6_, hadj⟩ := hasHamPath_exists_order (by decide : 2 ≤ 7) hp
  have h0 : e 0 = 0 := h0_
  have h6 : e 6 = 1 := h6_
  have h5_nb : ∀ w : Fin 7, bbvGadgetM.Adj 5 w → w = 1 ∨ w = 2 := by decide
  have h3_nb : ∀ w : Fin 7, bbvGadgetM.Adj 3 w → w = 4 ∨ w = 6 := by decide
  have h6_nb : ∀ w : Fin 7, bbvGadgetM.Adj 6 w → w = 1 ∨ w = 3 ∨ w = 4 := by decide
  let i5 := e.symm 5
  have hi5_ne0 : i5.val ≠ 0 := fun h => by
    have : i5 = 0 := Fin.ext h
    have := congrArg e this; rw [e.apply_symm_apply, h0] at this; exact absurd this (by decide)
  have hi5_ne6 : i5.val ≠ 6 := fun h => by
    have : i5 = 6 := Fin.ext h
    have := congrArg e this; rw [e.apply_symm_apply, h6] at this; exact absurd this (by decide)
  have hi5_lt : i5.val < 7 := i5.isLt
  have h5_prev : bbvGadgetM.Adj 5 (e ⟨i5.val - 1, by omega⟩) := by
    have h := hadj (i5.val - 1) (by omega)
    have hEq : (⟨i5.val - 1 + 1, by omega⟩ : Fin 7) = i5 := Fin.ext (by dsimp; omega)
    rw [hEq, e.apply_symm_apply] at h; exact h.symm
  have h5_next : bbvGadgetM.Adj 5 (e ⟨i5.val + 1, by omega⟩) := by
    have h := hadj i5.val (by omega)
    have hEq : (⟨i5.val, by omega⟩ : Fin 7) = i5 := Fin.ext rfl
    rw [hEq, e.apply_symm_apply] at h; exact h
  have h5_ne : e ⟨i5.val - 1, by omega⟩ ≠ e ⟨i5.val + 1, by omega⟩ := fun h => by
    have := congrArg Fin.val (e.injective h); dsimp at this; omega
  have hi5_eq5 : i5.val = 5 := by
    rcases h5_nb _ h5_prev with hp1 | hp2 <;> rcases h5_nb _ h5_next with hn1 | hn2
    · exact absurd (hp1.trans hn1.symm) h5_ne
    · have : (⟨i5.val - 1, by omega⟩ : Fin 7) = 6 := e.injective (hp1.trans h6.symm)
      have := congrArg Fin.val this; dsimp at this; omega
    · have : (⟨i5.val + 1, by omega⟩ : Fin 7) = 6 := e.injective (hn1.trans h6.symm)
      have := congrArg Fin.val this; dsimp at this; omega
    · exact absurd (hp2.trans hn2.symm) h5_ne
  have hpos_int : ∀ v : Fin 7, v = 3 ∨ v = 6 → (e.symm v).val ∈ ({1, 2, 3, 4} : Finset ℕ) := by
    intro v hv
    have hlt := (e.symm v).isLt
    have hne0 : (e.symm v).val ≠ 0 := fun h => by
      have : e.symm v = 0 := Fin.ext h
      have := congrArg e this; rw [e.apply_symm_apply, h0] at this
      rcases hv with rfl | rfl <;> exact absurd this (by decide)
    have hne5 : (e.symm v).val ≠ 5 := fun h => by
      have : e.symm v = i5 := Fin.ext (by omega)
      have := congrArg e this; rw [e.apply_symm_apply, e.apply_symm_apply] at this
      rcases hv with rfl | rfl <;> exact absurd this (by decide)
    have hne6 : (e.symm v).val ≠ 6 := fun h => by
      have : e.symm v = 6 := Fin.ext h
      have := congrArg e this; rw [e.apply_symm_apply, h6] at this
      rcases hv with rfl | rfl <;> exact absurd this (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  let i3 := e.symm 3
  let i6 := e.symm 6
  have hi3_int := hpos_int 3 (Or.inl rfl)
  have hi6_int := hpos_int 6 (Or.inr rfl)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi3_int hi6_int
  have h3_p : bbvGadgetM.Adj 3 (e ⟨i3.val - 1, by omega⟩) := by
    have h := hadj (i3.val - 1) (by omega)
    have hEq : (⟨i3.val - 1 + 1, by omega⟩ : Fin 7) = i3 := Fin.ext (by dsimp; omega)
    rw [hEq, e.apply_symm_apply] at h; exact h.symm
  have h3_n : bbvGadgetM.Adj 3 (e ⟨i3.val + 1, by omega⟩) := by
    have h := hadj i3.val (by omega)
    have hEq : (⟨i3.val, by omega⟩ : Fin 7) = i3 := Fin.ext rfl
    rw [hEq, e.apply_symm_apply] at h; exact h
  have h6_p : bbvGadgetM.Adj 6 (e ⟨i6.val - 1, by omega⟩) := by
    have h := hadj (i6.val - 1) (by omega)
    have hEq : (⟨i6.val - 1 + 1, by omega⟩ : Fin 7) = i6 := Fin.ext (by dsimp; omega)
    rw [hEq, e.apply_symm_apply] at h; exact h.symm
  have h6_n : bbvGadgetM.Adj 6 (e ⟨i6.val + 1, by omega⟩) := by
    have h := hadj i6.val (by omega)
    have hEq : (⟨i6.val, by omega⟩ : Fin 7) = i6 := Fin.ext rfl
    rw [hEq, e.apply_symm_apply] at h; exact h
  have h6_p_ne1 : e ⟨i6.val - 1, by omega⟩ ≠ 1 := fun h => by
    have := congrArg Fin.val (e.injective (h.trans h6.symm)); dsimp at this; omega
  have h6_n_ne1 : e ⟨i6.val + 1, by omega⟩ ≠ 1 := fun h => by
    have := congrArg Fin.val (e.injective (h.trans h6.symm)); dsimp at this; omega
  have h3_ne : e ⟨i3.val - 1, by omega⟩ ≠ e ⟨i3.val + 1, by omega⟩ := fun h => by
    have := congrArg Fin.val (e.injective h); dsimp at this; omega
  have h6_ne : e ⟨i6.val - 1, by omega⟩ ≠ e ⟨i6.val + 1, by omega⟩ := fun h => by
    have := congrArg Fin.val (e.injective h); dsimp at this; omega
  let i4 := e.symm 4
  have h3_dist : (i3.val - 1 = i4.val ∧ i3.val + 1 = i6.val) ∨
      (i3.val - 1 = i6.val ∧ i3.val + 1 = i4.val) := by
    rcases h3_nb _ h3_p with h1 | h1 <;> rcases h3_nb _ h3_n with h2 | h2
    · exact absurd (h1.trans h2.symm) h3_ne
    · left
      exact ⟨congrArg Fin.val (e.injective (h1.trans (e.apply_symm_apply 4).symm)),
             congrArg Fin.val (e.injective (h2.trans (e.apply_symm_apply 6).symm))⟩
    · right
      exact ⟨congrArg Fin.val (e.injective (h1.trans (e.apply_symm_apply 6).symm)),
             congrArg Fin.val (e.injective (h2.trans (e.apply_symm_apply 4).symm))⟩
    · exact absurd (h1.trans h2.symm) h3_ne
  have h6_dist : (i6.val - 1 = i3.val ∧ i6.val + 1 = i4.val) ∨
      (i6.val - 1 = i4.val ∧ i6.val + 1 = i3.val) := by
    rcases h6_nb _ h6_p with h1 | h1 | h1
    · exact absurd h1 h6_p_ne1
    · rcases h6_nb _ h6_n with h2 | h2 | h2
      · exact absurd h2 h6_n_ne1
      · exact absurd (h1.trans h2.symm) h6_ne
      · left
        exact ⟨congrArg Fin.val (e.injective (h1.trans (e.apply_symm_apply 3).symm)),
               congrArg Fin.val (e.injective (h2.trans (e.apply_symm_apply 4).symm))⟩
    · rcases h6_nb _ h6_n with h2 | h2 | h2
      · exact absurd h2 h6_n_ne1
      · right
        exact ⟨congrArg Fin.val (e.injective (h1.trans (e.apply_symm_apply 4).symm)),
               congrArg Fin.val (e.injective (h2.trans (e.apply_symm_apply 3).symm))⟩
      · exact absurd (h1.trans h2.symm) h6_ne
  omega

/-- Concrete violation of `BBVInteriorCutCond` on `bbvGadgetM`: `S₀ = {1, 2, 4}` (`|S₀| = 3`)
creates `ω' ≥ 2` interior components (`{5}` and `{3, 6}`). -/
theorem bbvGadgetM_violates_cut_cond : ¬BBVInteriorCutCond bbvGadgetM 0 1 := by
  intro hcond
  have h2 := two_le_omegaPrime_of_two_isolated (H := bbvGadgetM) (u := 0) (v := 1)
    (S₀ := {1, 2, 4}) {5} {3, 6}
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have h3 : ({1, 2, 4} : Finset (Fin 7)).card = 3 := by decide
  have := hcond {1, 2, 4} (by omega)
  omega

/-- `bbvGadgetL` has NO Hamiltonian `(0, 1)`-path. -/
theorem bbvGadgetL_no_ham_path : ¬HasHamiltonianPathBetween bbvGadgetL 0 1 := by
  intro hp
  obtain ⟨e, h0_, h7_, hadj⟩ := hasHamPath_exists_order (by decide : 2 ≤ 8) hp
  have h0 : e 0 = 0 := h0_
  have h7 : e 7 = 1 := h7_
  have h0_nb : ∀ w : Fin 8, bbvGadgetL.Adj 0 w → w = 3 ∨ w = 4 := by decide
  have h1_nb : ∀ w : Fin 8, bbvGadgetL.Adj 1 w → w = 2 ∨ w = 5 := by decide
  have h6_nb : ∀ w : Fin 8, bbvGadgetL.Adj 6 w → w = 4 ∨ w = 5 := by decide
  have h7_nb : ∀ w : Fin 8, bbvGadgetL.Adj 7 w → w = 2 ∨ w = 3 := by decide
  have hdeg2_seg : ∀ v a b : Fin 8, v ≠ 0 → v ≠ 1 → a ≠ b →
      (∀ w : Fin 8, bbvGadgetL.Adj v w → w = a ∨ w = b) →
      ((e.symm v).val - 1 = (e.symm a).val ∧ (e.symm v).val + 1 = (e.symm b).val) ∨
      ((e.symm v).val - 1 = (e.symm b).val ∧ (e.symm v).val + 1 = (e.symm a).val) := by
    intro v a b hv0 hv1 hab hnb
    let iv := e.symm v
    have hlt := iv.isLt
    have hne0 : iv.val ≠ 0 := fun h => by
      have := congrArg e (Fin.ext h : iv = 0); rw [e.apply_symm_apply, h0] at this; exact hv0 this
    have hne7 : iv.val ≠ 7 := fun h => by
      have := congrArg e (Fin.ext h : iv = 7); rw [e.apply_symm_apply, h7] at this; exact hv1 this
    have hpv : bbvGadgetL.Adj v (e ⟨iv.val - 1, by omega⟩) := by
      have h := hadj (iv.val - 1) (by omega)
      have hEq : (⟨iv.val - 1 + 1, by omega⟩ : Fin 8) = iv := Fin.ext (by dsimp; omega)
      rw [hEq, e.apply_symm_apply] at h; exact h.symm
    have hnv : bbvGadgetL.Adj v (e ⟨iv.val + 1, by omega⟩) := by
      have h := hadj iv.val (by omega)
      have hEq : (⟨iv.val, by omega⟩ : Fin 8) = iv := Fin.ext rfl
      rw [hEq, e.apply_symm_apply] at h; exact h
    have hne : e ⟨iv.val - 1, by omega⟩ ≠ e ⟨iv.val + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val (e.injective h); dsimp at this; omega
    rcases hnb _ hpv with h1 | h1 <;> rcases hnb _ hnv with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · left
      exact ⟨congrArg Fin.val (e.injective (h1.trans (e.apply_symm_apply a).symm)),
             congrArg Fin.val (e.injective (h2.trans (e.apply_symm_apply b).symm))⟩
    · right
      exact ⟨congrArg Fin.val (e.injective (h1.trans (e.apply_symm_apply b).symm)),
             congrArg Fin.val (e.injective (h2.trans (e.apply_symm_apply a).symm))⟩
    · exact absurd (h1.trans h2.symm) hne
  have hseg6 := hdeg2_seg 6 4 5 (by decide) (by decide) (by decide) h6_nb
  have hseg7 := hdeg2_seg 7 2 3 (by decide) (by decide) (by decide) h7_nb
  have he1_opt : e 1 = 3 ∨ e 1 = 4 := h0_nb (e 1) (h0 ▸ hadj 0 (by decide))
  have he6_opt : e 6 = 2 ∨ e 6 = 5 := h1_nb (e 6) (h7 ▸ (hadj 6 (by decide)).symm)
  have hpos_in : ∀ x : Fin 8, x ≠ 0 → x ≠ 1 → 1 ≤ (e.symm x).val ∧ (e.symm x).val ≤ 6 := by
    intro x hx0 hx1
    have hlt := (e.symm x).isLt
    have hne0 : (e.symm x).val ≠ 0 := fun h => by
      have := congrArg e (Fin.ext h : e.symm x = 0); rw [e.apply_symm_apply, h0] at this; exact hx0 this
    have hne7 : (e.symm x).val ≠ 7 := fun h => by
      have := congrArg e (Fin.ext h : e.symm x = 7); rw [e.apply_symm_apply, h7] at this; exact hx1 this
    omega
  have h6in := hpos_in 6 (by decide) (by decide)
  have h7in := hpos_in 7 (by decide) (by decide)
  have h2in := hpos_in 2 (by decide) (by decide)
  have h3in := hpos_in 3 (by decide) (by decide)
  have h4in := hpos_in 4 (by decide) (by decide)
  have h5in := hpos_in 5 (by decide) (by decide)
  have hne_pos : ∀ a b : Fin 8, a ≠ b → (e.symm a).val ≠ (e.symm b).val := fun a b hab h =>
    hab (e.symm.injective (Fin.ext h))
  have h_e1_val : (e.symm 3).val = 1 ∨ (e.symm 4).val = 1 := by
    rcases he1_opt with h | h
    · left
      have heq : e (e.symm 3) = e 1 := by rw [e.apply_symm_apply, h]
      exact congrArg Fin.val (e.injective heq)
    · right
      have heq : e (e.symm 4) = e 1 := by rw [e.apply_symm_apply, h]
      exact congrArg Fin.val (e.injective heq)
  have h_e6_val : (e.symm 2).val = 6 ∨ (e.symm 5).val = 6 := by
    rcases he6_opt with h | h
    · left
      have heq : e (e.symm 2) = e 6 := by rw [e.apply_symm_apply, h]
      exact congrArg Fin.val (e.injective heq)
    · right
      have heq : e (e.symm 5) = e 6 := by rw [e.apply_symm_apply, h]
      exact congrArg Fin.val (e.injective heq)
  have hno_24 : ¬bbvGadgetL.Adj 2 4 := by decide
  have hno_53 : ¬bbvGadgetL.Adj 5 3 := by decide
  have h34_adj : bbvGadgetL.Adj (e 3) (e 4) := hadj 3 (by decide)
  have h24_ne := hne_pos 2 4 (by decide)
  have h25_ne := hne_pos 2 5 (by decide)
  have h26_ne := hne_pos 2 6 (by decide)
  have h34_ne := hne_pos 3 4 (by decide)
  have h35_ne := hne_pos 3 5 (by decide)
  have h36_ne := hne_pos 3 6 (by decide)
  have h47_ne := hne_pos 4 7 (by decide)
  have h57_ne := hne_pos 5 7 (by decide)
  have h67_ne := hne_pos 6 7 (by decide)
  rcases h_e1_val with h3_1 | h4_1
  · have h2_3 : (e.symm 2).val = 3 := by omega
    have h4_4 : (e.symm 4).val = 4 := by omega
    have he3 : e 3 = 2 := by
      have h : (3 : Fin 8) = e.symm 2 := Fin.ext (by dsimp; omega)
      exact (congrArg e h).trans (e.apply_symm_apply 2)
    have he4 : e 4 = 4 := by
      have h : (4 : Fin 8) = e.symm 4 := Fin.ext (by dsimp; omega)
      exact (congrArg e h).trans (e.apply_symm_apply 4)
    rw [he3, he4] at h34_adj
    exact hno_24 h34_adj
  · have h5_3 : (e.symm 5).val = 3 := by omega
    have h3_4 : (e.symm 3).val = 4 := by omega
    have he3 : e 3 = 5 := by
      have h : (3 : Fin 8) = e.symm 5 := Fin.ext (by dsimp; omega)
      exact (congrArg e h).trans (e.apply_symm_apply 5)
    have he4 : e 4 = 3 := by
      have h : (4 : Fin 8) = e.symm 3 := Fin.ext (by dsimp; omega)
      exact (congrArg e h).trans (e.apply_symm_apply 3)
    rw [he3, he4] at h34_adj
    exact hno_53 h34_adj

private theorem fin8_W_partition (z : Fin 8) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    z ∈ ({2, 3, 7} : Finset (Fin 8)) ∨ z ∈ ({4, 5, 6} : Finset (Fin 8)) := by
  revert z h0 h1; decide

private theorem fin8_T1_T2_disjoint :
    Disjoint ({2, 3, 7} : Finset (Fin 8)) {4, 5, 6} := by
  decide

private def maskT1 (m : Fin 8) : Finset (Fin 8) :=
  (if m.val % 2 = 1 then {2} else ∅) ∪
  (if (m.val / 2) % 2 = 1 then {3} else ∅) ∪
  (if (m.val / 4) % 2 = 1 then {7} else ∅)

private def maskT2 (m : Fin 8) : Finset (Fin 8) :=
  (if m.val % 2 = 1 then {4} else ∅) ∪
  (if (m.val / 2) % 2 = 1 then {5} else ∅) ∪
  (if (m.val / 4) % 2 = 1 then {6} else ∅)

private theorem bbvGadgetL_ext_card_ge_four_mask :
    ∀ mA mB : Fin 8, mA.val ≠ 0 → mB.val ≠ 0 →
      (∀ a ∈ maskT1 mA, ∀ b ∈ maskT2 mB, ¬bbvGadgetL.Adj a b) →
      4 ≤ (Finset.univ.filter (fun y : Fin 8 =>
        (y ∉ maskT1 mA ∧ ∃ a ∈ maskT1 mA, bbvGadgetL.Adj a y) ∨
        (y ∉ maskT2 mB ∧ ∃ b ∈ maskT2 mB, bbvGadgetL.Adj b y))).card := by
  decide

private theorem bbvGadgetL_ext_card_ge_four
    (A' B' : Finset (Fin 8))
    (hAsub : A' ⊆ {2, 3, 7}) (hBsub : B' ⊆ {4, 5, 6})
    (hAne : A'.Nonempty) (hBne : B'.Nonempty)
    (hno : ∀ a ∈ A', ∀ b ∈ B', ¬bbvGadgetL.Adj a b) :
    4 ≤ (Finset.univ.filter (fun y : Fin 8 =>
      (y ∉ A' ∧ ∃ a ∈ A', bbvGadgetL.Adj a y) ∨
      (y ∉ B' ∧ ∃ b ∈ B', bbvGadgetL.Adj b y))).card := by
  let vA : ℕ := (if (2 : Fin 8) ∈ A' then 1 else 0) +
                (if (3 : Fin 8) ∈ A' then 2 else 0) +
                (if (7 : Fin 8) ∈ A' then 4 else 0)
  let vB : ℕ := (if (4 : Fin 8) ∈ B' then 1 else 0) +
                (if (5 : Fin 8) ∈ B' then 2 else 0) +
                (if (6 : Fin 8) ∈ B' then 4 else 0)
  have hvA : vA < 8 := by dsimp only [vA]; split_ifs <;> omega
  have hvB : vB < 8 := by dsimp only [vB]; split_ifs <;> omega
  let mA : Fin 8 := ⟨vA, hvA⟩
  let mB : Fin 8 := ⟨vB, hvB⟩
  have hAeq : maskT1 mA = A' := by
    have hnot1 : ∀ m : Fin 8, ∀ x : Fin 8, x ∉ ({2, 3, 7} : Finset (Fin 8)) → x ∉ maskT1 m := by decide
    have hmem2 : (2 : Fin 8) ∈ maskT1 mA ↔ (2 : Fin 8) ∈ A' := by
      dsimp only [maskT1, mA, vA]
      by_cases h2 : (2 : Fin 8) ∈ A' <;> by_cases h3 : (3 : Fin 8) ∈ A' <;> by_cases h7 : (7 : Fin 8) ∈ A' <;>
        simp [h2, h3, h7]
    have hmem3 : (3 : Fin 8) ∈ maskT1 mA ↔ (3 : Fin 8) ∈ A' := by
      dsimp only [maskT1, mA, vA]
      by_cases h2 : (2 : Fin 8) ∈ A' <;> by_cases h3 : (3 : Fin 8) ∈ A' <;> by_cases h7 : (7 : Fin 8) ∈ A' <;>
        simp [h2, h3, h7]
    have hmem7 : (7 : Fin 8) ∈ maskT1 mA ↔ (7 : Fin 8) ∈ A' := by
      dsimp only [maskT1, mA, vA]
      by_cases h2 : (2 : Fin 8) ∈ A' <;> by_cases h3 : (3 : Fin 8) ∈ A' <;> by_cases h7 : (7 : Fin 8) ∈ A' <;>
        simp [h2, h3, h7]
    ext x
    fin_cases x
    · exact ⟨fun h => (hnot1 mA 0 (by decide) h).elim, fun h => ((by decide : (0 : Fin 8) ∉ ({2, 3, 7} : Finset (Fin 8))) (hAsub h)).elim⟩
    · exact ⟨fun h => (hnot1 mA 1 (by decide) h).elim, fun h => ((by decide : (1 : Fin 8) ∉ ({2, 3, 7} : Finset (Fin 8))) (hAsub h)).elim⟩
    · exact hmem2
    · exact hmem3
    · exact ⟨fun h => (hnot1 mA 4 (by decide) h).elim, fun h => ((by decide : (4 : Fin 8) ∉ ({2, 3, 7} : Finset (Fin 8))) (hAsub h)).elim⟩
    · exact ⟨fun h => (hnot1 mA 5 (by decide) h).elim, fun h => ((by decide : (5 : Fin 8) ∉ ({2, 3, 7} : Finset (Fin 8))) (hAsub h)).elim⟩
    · exact ⟨fun h => (hnot1 mA 6 (by decide) h).elim, fun h => ((by decide : (6 : Fin 8) ∉ ({2, 3, 7} : Finset (Fin 8))) (hAsub h)).elim⟩
    · exact hmem7
  have hBeq : maskT2 mB = B' := by
    have hnot2 : ∀ m : Fin 8, ∀ x : Fin 8, x ∉ ({4, 5, 6} : Finset (Fin 8)) → x ∉ maskT2 m := by decide
    have hmem4 : (4 : Fin 8) ∈ maskT2 mB ↔ (4 : Fin 8) ∈ B' := by
      dsimp only [maskT2, mB, vB]
      by_cases h4 : (4 : Fin 8) ∈ B' <;> by_cases h5 : (5 : Fin 8) ∈ B' <;> by_cases h6 : (6 : Fin 8) ∈ B' <;>
        simp [h4, h5, h6]
    have hmem5 : (5 : Fin 8) ∈ maskT2 mB ↔ (5 : Fin 8) ∈ B' := by
      dsimp only [maskT2, mB, vB]
      by_cases h4 : (4 : Fin 8) ∈ B' <;> by_cases h5 : (5 : Fin 8) ∈ B' <;> by_cases h6 : (6 : Fin 8) ∈ B' <;>
        simp [h4, h5, h6]
    have hmem6 : (6 : Fin 8) ∈ maskT2 mB ↔ (6 : Fin 8) ∈ B' := by
      dsimp only [maskT2, mB, vB]
      by_cases h4 : (4 : Fin 8) ∈ B' <;> by_cases h5 : (5 : Fin 8) ∈ B' <;> by_cases h6 : (6 : Fin 8) ∈ B' <;>
        simp [h4, h5, h6]
    ext x
    fin_cases x
    · exact ⟨fun h => (hnot2 mB 0 (by decide) h).elim, fun h => ((by decide : (0 : Fin 8) ∉ ({4, 5, 6} : Finset (Fin 8))) (hBsub h)).elim⟩
    · exact ⟨fun h => (hnot2 mB 1 (by decide) h).elim, fun h => ((by decide : (1 : Fin 8) ∉ ({4, 5, 6} : Finset (Fin 8))) (hBsub h)).elim⟩
    · exact ⟨fun h => (hnot2 mB 2 (by decide) h).elim, fun h => ((by decide : (2 : Fin 8) ∉ ({4, 5, 6} : Finset (Fin 8))) (hBsub h)).elim⟩
    · exact ⟨fun h => (hnot2 mB 3 (by decide) h).elim, fun h => ((by decide : (3 : Fin 8) ∉ ({4, 5, 6} : Finset (Fin 8))) (hBsub h)).elim⟩
    · exact hmem4
    · exact hmem5
    · exact hmem6
    · exact ⟨fun h => (hnot2 mB 7 (by decide) h).elim, fun h => ((by decide : (7 : Fin 8) ∉ ({4, 5, 6} : Finset (Fin 8))) (hBsub h)).elim⟩
  have hmA : mA.val ≠ 0 := by
    intro hz
    have h0 : maskT1 mA = ∅ := by simp [maskT1, hz]
    rw [hAeq] at h0; exact hAne.ne_empty h0
  have hmB : mB.val ≠ 0 := by
    intro hz
    have h0 : maskT2 mB = ∅ := by simp [maskT2, hz]
    rw [hBeq] at h0; exact hBne.ne_empty h0
  have hres := bbvGadgetL_ext_card_ge_four_mask mA mB hmA hmB (by rwa [hAeq, hBeq])
  rwa [hAeq, hBeq] at hres

/-- `bbvGadgetL` satisfies BOTH `omegaPrime ≤ 2` AND `BBVInteriorCutCond` (`2 * ω' ≤ |S₀|`)
for EVERY subset `S₀ ⊆ Fin 8`. -/
theorem bbvGadgetL_cut_profile (S₀ : Finset (Fin 8)) :
    omegaPrime bbvGadgetL 0 1 S₀ ≤ 2 ∧ 2 * omegaPrime bbvGadgetL 0 1 S₀ ≤ S₀.card := by
  classical
  let H := bbvGadgetL.induce (S₀ : Set (Fin 8))ᶜ
  let goodSet := Finset.univ.filter (fun c : H.ConnectedComponent =>
    ∀ x : ↑(S₀ : Set (Fin 8))ᶜ, x ∈ c → x.1 ≠ 0 ∧ x.1 ≠ 1)
  have hom_eq : omegaPrime bbvGadgetL 0 1 S₀ = goodSet.card := by
    unfold omegaPrime
    rw [Nat.card_eq_fintype_card]
    convert Fintype.card_ofFinset
      (p := {c : H.ConnectedComponent | ∀ x : ↑(S₀ : Set (Fin 8))ᶜ, x ∈ c → x.1 ≠ 0 ∧ x.1 ≠ 1})
      goodSet (by intro c; simp [goodSet])
  rw [hom_eq]
  have hT1_clique : ∀ a b : Fin 8, a ∈ ({2, 3, 7} : Finset (Fin 8)) →
      b ∈ ({2, 3, 7} : Finset (Fin 8)) → a ≠ b → bbvGadgetL.Adj a b := by decide
  have hT2_clique : ∀ a b : Fin 8, a ∈ ({4, 5, 6} : Finset (Fin 8)) →
      b ∈ ({4, 5, 6} : Finset (Fin 8)) → a ≠ b → bbvGadgetL.Adj a b := by decide
  have hgood_le2 : goodSet.card ≤ 2 := by
    let rep : H.ConnectedComponent → Fin 8 := fun c => c.nonempty_supp.some.1
    have hrep_inj : Set.InjOn rep (goodSet : Set H.ConnectedComponent) := by
      intro c₁ _ c₂ _ heq
      have h1 : H.connectedComponentMk c₁.nonempty_supp.some = c₁ := c₁.nonempty_supp.some_mem
      have h2 : H.connectedComponentMk c₂.nonempty_supp.some = c₂ := c₂.nonempty_supp.some_mem
      have hsub : c₁.nonempty_supp.some = c₂.nonempty_supp.some := Subtype.ext heq
      rw [← h1, ← h2, hsub]
    let R := goodSet.image rep
    have hR_indep : IsIndepFinset bbvGadgetL R := by
      intro u hu v hv hadj
      rcases Finset.mem_image.mp hu with ⟨c₁, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨c₂, _, rfl⟩
      have h1 : H.connectedComponentMk c₁.nonempty_supp.some = c₁ := c₁.nonempty_supp.some_mem
      have h2 : H.connectedComponentMk c₂.nonempty_supp.some = c₂ := c₂.nonempty_supp.some_mem
      have heq : c₁ = c₂ := by
        rw [← h1, ← h2]
        exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)
      subst heq
      exact bbvGadgetL.loopless.irrefl _ hadj
    have hR_W : ∀ u ∈ R, u ∈ ({2, 3, 7} : Finset (Fin 8)) ∨ u ∈ ({4, 5, 6} : Finset (Fin 8)) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨c, hc, rfl⟩
      simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have ⟨h0, h1⟩ := hc c.nonempty_supp.some c.nonempty_supp.some_mem
      exact fin8_W_partition _ h0 h1
    have hR1 : (R ∩ {2, 3, 7}).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      rw [Finset.mem_inter] at ha hb
      by_contra hab
      exact hR_indep a ha.1 b hb.1 (hT1_clique a b ha.2 hb.2 hab)
    have hR2 : (R ∩ {4, 5, 6}).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      rw [Finset.mem_inter] at ha hb
      by_contra hab
      exact hR_indep a ha.1 b hb.1 (hT2_clique a b ha.2 hb.2 hab)
    have hR_sub : R ⊆ (R ∩ {2, 3, 7}) ∪ (R ∩ {4, 5, 6}) := by
      intro u hu
      rcases hR_W u hu with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, h2⟩)
    have hR_le2 : R.card ≤ 2 :=
      (Finset.card_le_card hR_sub).trans ((Finset.card_union_le _ _).trans (by omega))
    rw [Finset.card_image_of_injOn hrep_inj] at hR_le2
    exact hR_le2
  refine ⟨hgood_le2, ?_⟩
  rcases Nat.le_succ_iff.mp hgood_le2 with hle1 | h2
  · rcases Nat.le_succ_iff.mp hle1 with h0 | h1
    · omega
    · suffices hge2 : 2 ≤ S₀.card by omega
      by_contra hlt2
      have hle1_S : S₀.card ≤ 1 := by omega
      have hreach01 : ∀ x w : Fin 8, w ≠ 0 → w ≠ 1 → w ≠ x →
          (∃ p : Fin 8, (p = 0 ∨ p = 1) ∧ p ≠ x ∧ bbvGadgetL.Adj w p) ∨
          (∃ z p : Fin 8, (p = 0 ∨ p = 1) ∧ z ≠ x ∧ p ≠ x ∧
            bbvGadgetL.Adj w z ∧ bbvGadgetL.Adj z p) := by
        decide
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < goodSet.card)
      simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨w, hw⟩ := c.nonempty_supp
      have ⟨hw0, hw1⟩ := hc w hw
      by_cases hS0 : S₀ = ∅
      · have h00 : ∀ w₀ : Fin 8, w₀ ≠ 0 → w₀ ≠ 1 →
            (∃ p : Fin 8, (p = 0 ∨ p = 1) ∧ bbvGadgetL.Adj w₀ p) ∨
            (∃ z p : Fin 8, (p = 0 ∨ p = 1) ∧ bbvGadgetL.Adj w₀ z ∧ bbvGadgetL.Adj z p) := by
          decide
        rcases h00 w.1 hw0 hw1 with ⟨p, hp01, hadj⟩ | ⟨z, p, hp01, h1, h2⟩
        · have hpS : p ∉ S₀ := by simp [hS0]
          have hmem : (⟨p, hpS⟩ : ↑(S₀ : Set (Fin 8))ᶜ) ∈ c := by
            change H.connectedComponentMk ⟨p, hpS⟩ = c
            rw [← hw]
            exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (G := H) (show H.Adj w ⟨p, hpS⟩ from hadj))).symm
          have ⟨h0, h1⟩ := hc ⟨p, hpS⟩ hmem
          rcases hp01 with rfl | rfl <;> contradiction
        · have hzS : z ∉ S₀ := by simp [hS0]
          have hpS : p ∉ S₀ := by simp [hS0]
          have hreach : H.Reachable w ⟨p, hpS⟩ :=
            (SimpleGraph.Adj.reachable (G := H) (show H.Adj w ⟨z, hzS⟩ from h1)).trans
              (SimpleGraph.Adj.reachable (G := H) (show H.Adj ⟨z, hzS⟩ ⟨p, hpS⟩ from h2))
          have hmem : (⟨p, hpS⟩ : ↑(S₀ : Set (Fin 8))ᶜ) ∈ c := by
            change H.connectedComponentMk ⟨p, hpS⟩ = c
            rw [← hw]
            exact (SimpleGraph.ConnectedComponent.sound hreach).symm
          have ⟨h0, h1⟩ := hc ⟨p, hpS⟩ hmem
          rcases hp01 with rfl | rfl <;> contradiction
      · have h1S : S₀.card = 1 := by
          have := (Finset.nonempty_iff_ne_empty.mpr hS0).card_pos; omega
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1S
        have hwx : w.1 ≠ x := fun h => w.2 (by simp [h])
        have hnotS : ∀ z : Fin 8, z ≠ x → z ∉ ({x} : Finset (Fin 8)) := fun z hzx => by simp [hzx]
        rcases hreach01 x w.1 hw0 hw1 hwx with ⟨p, hp01, hpx, hadj⟩ | ⟨z, p, hp01, hzx, hpx, h1, h2⟩
        · have hpS := hnotS p hpx
          have hmem : (⟨p, hpS⟩ : ↑(({x} : Finset (Fin 8)) : Set (Fin 8))ᶜ) ∈ c := by
            change H.connectedComponentMk ⟨p, hpS⟩ = c
            rw [← hw]
            exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (G := H) (show H.Adj w ⟨p, hpS⟩ from hadj))).symm
          have ⟨h0, h1⟩ := hc ⟨p, hpS⟩ hmem
          rcases hp01 with rfl | rfl <;> contradiction
        · have hzS := hnotS z hzx
          have hpS := hnotS p hpx
          have hreach : H.Reachable w ⟨p, hpS⟩ :=
            (SimpleGraph.Adj.reachable (G := H) (show H.Adj w ⟨z, hzS⟩ from h1)).trans
              (SimpleGraph.Adj.reachable (G := H) (show H.Adj ⟨z, hzS⟩ ⟨p, hpS⟩ from h2))
          have hmem : (⟨p, hpS⟩ : ↑(({x} : Finset (Fin 8)) : Set (Fin 8))ᶜ) ∈ c := by
            change H.connectedComponentMk ⟨p, hpS⟩ = c
            rw [← hw]
            exact (SimpleGraph.ConnectedComponent.sound hreach).symm
          have ⟨h0, h1⟩ := hc ⟨p, hpS⟩ hmem
          rcases hp01 with rfl | rfl <;> contradiction
  · suffices hge4 : 4 ≤ S₀.card by omega
    obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ := Finset.one_lt_card.mp (by omega : 1 < goodSet.card)
    simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    let A : Finset (Fin 8) := ({2, 3, 7} : Finset (Fin 8)) \ S₀
    let B : Finset (Fin 8) := ({4, 5, 6} : Finset (Fin 8)) \ S₀
    have hT1_same : ∀ x y : ↑(S₀ : Set (Fin 8))ᶜ,
        x.1 ∈ ({2, 3, 7} : Finset (Fin 8)) → y.1 ∈ ({2, 3, 7} : Finset (Fin 8)) →
        H.connectedComponentMk x = H.connectedComponentMk y := by
      intro x y hx hy
      by_cases hxy : x = y
      · rw [hxy]
      · exact SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable (hT1_clique x.1 y.1 hx hy (fun h => hxy (Subtype.ext h))))
    have hT2_same : ∀ x y : ↑(S₀ : Set (Fin 8))ᶜ,
        x.1 ∈ ({4, 5, 6} : Finset (Fin 8)) → y.1 ∈ ({4, 5, 6} : Finset (Fin 8)) →
        H.connectedComponentMk x = H.connectedComponentMk y := by
      intro x y hx hy
      by_cases hxy : x = y
      · rw [hxy]
      · exact SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable (hT2_clique x.1 y.1 hx hy (fun h => hxy (Subtype.ext h))))
    obtain ⟨x₁, hx₁⟩ := c₁.nonempty_supp
    obtain ⟨x₂, hx₂⟩ := c₂.nonempty_supp
    have hx₁_W := fin8_W_partition x₁.1 (hc₁ x₁ hx₁).1 (hc₁ x₁ hx₁).2
    have hx₂_W := fin8_W_partition x₂.1 (hc₂ x₂ hx₂).1 (hc₂ x₂ hx₂).2
    have hAB_info : A.Nonempty ∧ B.Nonempty ∧
        (∀ a ∈ A, ∀ y : Fin 8, bbvGadgetL.Adj a y → y ∉ A → y ∈ S₀) ∧
        (∀ b ∈ B, ∀ y : Fin 8, bbvGadgetL.Adj b y → y ∉ B → y ∈ S₀) := by
      have hsplit : (x₁.1 ∈ ({2, 3, 7} : Finset (Fin 8)) ∧ x₂.1 ∈ ({4, 5, 6} : Finset (Fin 8))) ∨
          (x₁.1 ∈ ({4, 5, 6} : Finset (Fin 8)) ∧ x₂.1 ∈ ({2, 3, 7} : Finset (Fin 8))) := by
        rcases hx₁_W with h1 | h1 <;> rcases hx₂_W with h2 | h2
        · exfalso; exact hcne (hx₁.symm.trans ((hT1_same x₁ x₂ h1 h2).trans hx₂))
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exfalso; exact hcne (hx₁.symm.trans ((hT2_same x₁ x₂ h1 h2).trans hx₂))
      have hmk : ∀ (ca cb : H.ConnectedComponent), ca ≠ cb →
          (∀ x, x ∈ ca → x.1 ≠ 0 ∧ x.1 ≠ 1) → (∀ x, x ∈ cb → x.1 ≠ 0 ∧ x.1 ≠ 1) →
          ∀ (xa xb : ↑(S₀ : Set (Fin 8))ᶜ), xa ∈ ca → xb ∈ cb →
          xa.1 ∈ ({2, 3, 7} : Finset (Fin 8)) → xb.1 ∈ ({4, 5, 6} : Finset (Fin 8)) →
          A.Nonempty ∧ B.Nonempty ∧
          (∀ a ∈ A, ∀ y : Fin 8, bbvGadgetL.Adj a y → y ∉ A → y ∈ S₀) ∧
          (∀ b ∈ B, ∀ y : Fin 8, bbvGadgetL.Adj b y → y ∉ B → y ∈ S₀) := by
        intro ca cb hcab hca hcb xa xb hxa hxb hxa1 hxb2
        refine ⟨⟨xa.1, Finset.mem_sdiff.mpr ⟨hxa1, xa.2⟩⟩,
                ⟨xb.1, Finset.mem_sdiff.mpr ⟨hxb2, xb.2⟩⟩, ?_, ?_⟩
        · intro a ha y hadj hyA
          by_contra hyS
          have ha1 := (Finset.mem_sdiff.mp ha).1
          have haS := (Finset.mem_sdiff.mp ha).2
          have hya : (⟨y, hyS⟩ : ↑(S₀ : Set (Fin 8))ᶜ) ∈ ca := by
            change H.connectedComponentMk ⟨y, hyS⟩ = ca
            have h1 : H.connectedComponentMk ⟨a, haS⟩ = ca :=
              (hT1_same ⟨a, haS⟩ xa ha1 hxa1).trans hxa
            rw [← h1]
            exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (G := H) (show H.Adj ⟨a, haS⟩ ⟨y, hyS⟩ from hadj))).symm
          have ⟨hy0, hy1⟩ := hca ⟨y, hyS⟩ hya
          rcases fin8_W_partition y hy0 hy1 with hyT1 | hyT2
          · exact hyA (Finset.mem_sdiff.mpr ⟨hyT1, hyS⟩)
          · have h2 : H.connectedComponentMk ⟨y, hyS⟩ = cb :=
              (hT2_same ⟨y, hyS⟩ xb hyT2 hxb2).trans hxb
            exact hcab (hya.symm.trans h2)
        · intro b hb y hadj hyB
          by_contra hyS
          have hb2 := (Finset.mem_sdiff.mp hb).1
          have hbS := (Finset.mem_sdiff.mp hb).2
          have hyb : (⟨y, hyS⟩ : ↑(S₀ : Set (Fin 8))ᶜ) ∈ cb := by
            change H.connectedComponentMk ⟨y, hyS⟩ = cb
            have h1 : H.connectedComponentMk ⟨b, hbS⟩ = cb :=
              (hT2_same ⟨b, hbS⟩ xb hb2 hxb2).trans hxb
            rw [← h1]
            exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (G := H) (show H.Adj ⟨b, hbS⟩ ⟨y, hyS⟩ from hadj))).symm
          have ⟨hy0, hy1⟩ := hcb ⟨y, hyS⟩ hyb
          rcases fin8_W_partition y hy0 hy1 with hyT1 | hyT2
          · have h2 : H.connectedComponentMk ⟨y, hyS⟩ = ca :=
              (hT1_same ⟨y, hyS⟩ xa hyT1 hxa1).trans hxa
            exact hcab (h2.symm.trans hyb)
          · exact hyB (Finset.mem_sdiff.mpr ⟨hyT2, hyS⟩)
      rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hmk c₁ c₂ hcne hc₁ hc₂ x₁ x₂ hx₁ hx₂ h1 h2
      · exact hmk c₂ c₁ hcne.symm hc₂ hc₁ x₂ x₁ hx₂ hx₁ h2 h1
    rcases hAB_info with ⟨hAne, hBne, hAext, hBext⟩
    let extAB : Finset (Fin 8) :=
      Finset.univ.filter (fun y : Fin 8 =>
        (y ∉ A ∧ ∃ a ∈ A, bbvGadgetL.Adj a y) ∨ (y ∉ B ∧ ∃ b ∈ B, bbvGadgetL.Adj b y))
    have hext_sub : extAB ⊆ S₀ := by
      intro y hy
      simp only [extAB, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rcases hy with ⟨hyA, a, ha, hadj⟩ | ⟨hyB, b, hb, hadj⟩
      · exact hAext a ha y hadj hyA
      · exact hBext b hb y hadj hyB
    have hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬bbvGadgetL.Adj a b := fun a ha b hb hadj => by
      have hbA : b ∉ A := fun h =>
        Finset.disjoint_left.mp fin8_T1_T2_disjoint (Finset.mem_sdiff.mp h).1 (Finset.mem_sdiff.mp hb).1
      exact (Finset.mem_sdiff.mp hb).2 (hAext a ha b hadj hbA)
    have h4 := bbvGadgetL_ext_card_ge_four A B
      Finset.sdiff_subset Finset.sdiff_subset hAne hBne hnoAB
    exact h4.trans (Finset.card_le_card hext_sub)

theorem bbvGadgetL_interior_cut_cond : BBVInteriorCutCond bbvGadgetL 0 1 :=
  fun S₀ _ => (bbvGadgetL_cut_profile S₀).2

end GadgetBarrier

/-! ## Theorem 2.4: Unconditional Generalized BBV Minimum-Order Rigidity (`25, 42, 59`) -/

section GeneralizedBBVRigidity

/-- Vertex type of an arbitrary heterogeneous, connector-sharing generalized BBV graph:
apex vertex set `Fin ℓ`, connector vertex set `Fin c`, and `m` disjoint interiors `Fin (wSize i)`
(`IsGenBBVGraph` imposes no clique requirement on `Fin ℓ` or `Fin c`). -/
abbrev GenBBVVert (ℓ c m : ℕ) (wSize : Fin m → ℕ) : Type :=
  Fin ℓ ⊕ Fin c ⊕ (Σ i : Fin m, Fin (wSize i))

theorem card_genBBVVert (ℓ c m : ℕ) (wSize : Fin m → ℕ) :
    Fintype.card (GenBBVVert ℓ c m wSize) = ℓ + c + ∑ i : Fin m, wSize i := by
  simp [GenBBVVert, Fintype.card_sum, Fintype.card_sigma, add_assoc]

/-- The local gadget vertex type `W_i ∪ {u_i, v_i}` represented as `Bool ⊕ Fin (wSize i)`. -/
abbrev LocalGadgetVert (w : ℕ) : Type := Bool ⊕ Fin w

/-- Embed the local gadget `Bool ⊕ Fin (wSize i)` into `GenBBVVert ℓ c m wSize`. -/
def localToGen {ℓ c m : ℕ} {wSize : Fin m → ℕ}
    (portU portV : Fin m → Fin c) (i : Fin m) :
    LocalGadgetVert (wSize i) → GenBBVVert ℓ c m wSize
  | .inl false => .inr (.inl (portU i))
  | .inl true => .inr (.inl (portV i))
  | .inr w => .inr (.inr ⟨i, w⟩)

theorem localToGen_injective {ℓ c m : ℕ} {wSize : Fin m → ℕ}
    {portU portV : Fin m → Fin c} {i : Fin m} (huv : portU i ≠ portV i) :
    Function.Injective (localToGen (ℓ := ℓ) (wSize := wSize) portU portV i) := by
  rintro (a | a) (b | b) h
  · cases a <;> cases b <;> simp [localToGen] at h ⊢
    · exact absurd h huv
    · exact absurd h.symm huv
  · cases a <;> simp [localToGen] at h
  · cases b <;> simp [localToGen] at h
  · simp [localToGen] at h; rw [h]

/-- Symmetry of the local gadget adjacency (the `symm` field of `localGadgetGraph`). -/
theorem localGadgetGraph_symm {ℓ c m : ℕ} {wSize : Fin m → ℕ}
    (G : SimpleGraph (GenBBVVert ℓ c m wSize))
    (portU portV : Fin m → Fin c) (i : Fin m) :
    Std.Symm (fun x y : LocalGadgetVert (wSize i) => match x, y with
      | .inl _, .inl _ => False
      | x, y => G.Adj (localToGen portU portV i x) (localToGen portU portV i y)) :=
  ⟨fun x y h => by
    cases x <;> cases y
    · exact h
    · exact h.symm
    · exact h.symm
    · exact h.symm⟩

/-- Irreflexivity of the local gadget adjacency (the `loopless` field of `localGadgetGraph`). -/
theorem localGadgetGraph_irrefl {ℓ c m : ℕ} {wSize : Fin m → ℕ}
    (G : SimpleGraph (GenBBVVert ℓ c m wSize))
    (portU portV : Fin m → Fin c) (i : Fin m) :
    Std.Irrefl (fun x y : LocalGadgetVert (wSize i) => match x, y with
      | .inl _, .inl _ => False
      | x, y => G.Adj (localToGen portU portV i x) (localToGen portU portV i y)) :=
  ⟨fun x h => by
    cases x with
    | inl _ => exact h
    | inr w => exact G.loopless.irrefl _ h⟩

/-- Induced local gadget graph `H_i := G[W_i ∪ {u_i, v_i}] - u_i v_i` on `Bool ⊕ Fin (wSize i)`. -/
def localGadgetGraph {ℓ c m : ℕ} {wSize : Fin m → ℕ}
    (G : SimpleGraph (GenBBVVert ℓ c m wSize))
    (portU portV : Fin m → Fin c) (i : Fin m) :
    SimpleGraph (LocalGadgetVert (wSize i)) where
  Adj x y := match x, y with
    | .inl _, .inl _ => False
    | x, y => G.Adj (localToGen portU portV i x) (localToGen portU portV i y)
  symm := localGadgetGraph_symm G portU portV i
  loopless := localGadgetGraph_irrefl G portU portV i

/-- Axiomatization of a generalized BBV graph `G` on `GenBBVVert ℓ c m wSize` with completely
unrestricted gadget orders `|V(H_i)| = wSize i + 2 ≥ 3` and arbitrary connector incidences. -/
structure IsGenBBVGraph {ℓ c m : ℕ} {wSize : Fin m → ℕ}
    (G : SimpleGraph (GenBBVVert ℓ c m wSize))
    (portU portV : Fin m → Fin c) : Prop where
  ell_pos : 1 ≤ ℓ
  c_ge_two : 2 ≤ c
  m_ge : 2 * ℓ + 1 ≤ m
  w_pos : ∀ i : Fin m, 1 ≤ wSize i
  ports_ne : ∀ i : Fin m, portU i ≠ portV i
  no_inter_W : ∀ (i j : Fin m) (a : Fin (wSize i)) (b : Fin (wSize j)),
    i ≠ j → ¬G.Adj (.inr (.inr ⟨i, a⟩)) (.inr (.inr ⟨j, b⟩))
  only_ports : ∀ (i : Fin m) (a : Fin (wSize i)) (x : Fin c),
    G.Adj (.inr (.inr ⟨i, a⟩)) (.inr (.inl x)) → x = portU i ∨ x = portV i
  no_ham_path : ∀ i : Fin m,
    ¬HasHamiltonianPathBetween (localGadgetGraph G portU portV i) (.inl false) (.inl true)

/-- **Theorem 2.4 (Non-Hamiltonicity)**: Every generalized BBV graph with `m ≥ 2*ℓ + 1`
is unconditionally non-Hamiltonian by pigeonhole on `C - K_ℓ`. -/
theorem genBBV_not_isHamiltonian {ℓ c m : ℕ} {wSize : Fin m → ℕ}
    {G : SimpleGraph (GenBBVVert ℓ c m wSize)} {portU portV : Fin m → Fin c}
    (hG : IsGenBBVGraph G portU portV) : ¬G.IsHamiltonian := by
  classical
  intro hH
  have hn_ge : 3 ≤ Fintype.card (GenBBVVert ℓ c m wSize) := by
    rw [card_genBBVVert]
    have h1 := hG.ell_pos; have h2 := hG.c_ge_two; omega
  obtain ⟨e, he⟩ := isHamiltonian_exists_cyclic_equiv hn_ge hH
  let n := Fintype.card (GenBBVVert ℓ c m wSize)
  have hn0 : 0 < n := by omega
  let touchesApex (i : Fin m) : Prop :=
    ∃ t : Fin n,
      ((∃ w, e t = .inr (.inr ⟨i, w⟩)) ∧ (∃ k, e (cycNext t) = .inl k)) ∨
      ((∃ k, e t = .inl k) ∧ (∃ w, e (cycNext t) = .inr (.inr ⟨i, w⟩)))
  let bad : Finset (Fin m) := Finset.univ.filter touchesApex
  have hbad_le : bad.card ≤ 2 * ℓ := by
    have hchoose : ∀ i ∈ bad, ∃ p : Fin ℓ × Bool, ∃ t : Fin n,
        (p.2 = true ∧ (∃ w, e t = .inr (.inr ⟨i, w⟩)) ∧ e (cycNext t) = .inl p.1) ∨
        (p.2 = false ∧ e t = .inl p.1 ∧ (∃ w, e (cycNext t) = .inr (.inr ⟨i, w⟩))) := by
      intro i hi
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, touchesApex] at hi
      rcases hi with ⟨t, ⟨⟨w, h1⟩, ⟨k, h2⟩⟩ | ⟨⟨k, h1⟩, ⟨w, h2⟩⟩⟩
      · exact ⟨(k, true), t, Or.inl ⟨rfl, ⟨w, h1⟩, h2⟩⟩
      · exact ⟨(k, false), t, Or.inr ⟨rfl, h1, ⟨w, h2⟩⟩⟩
    choose f hf_t hf_spec using fun i : {i : Fin m // i ∈ bad} => hchoose i.1 i.2
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ heq
      have h1 := hf_spec i₁
      have h2 := hf_spec i₂
      rw [heq] at h1
      rcases h1 with ⟨hb1, ⟨w₁, hw₁⟩, hk₁⟩ | ⟨hb1, hk₁, ⟨w₁, hw₁⟩⟩ <;>
        rcases h2 with ⟨hb2, ⟨w₂, hw₂⟩, hk₂⟩ | ⟨hb2, hk₂, ⟨w₂, hw₂⟩⟩
      · have ht : hf_t i₁ = hf_t i₂ := cycNext_injective (e.injective (hk₁.trans hk₂.symm))
        rw [ht] at hw₁
        have hEq := hw₁.symm.trans hw₂
        simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at hEq
        exact Subtype.ext hEq.1
      · rw [hb1] at hb2; cases hb2
      · rw [hb1] at hb2; cases hb2
      · have ht : hf_t i₁ = hf_t i₂ := e.injective (hk₁.trans hk₂.symm)
        rw [ht] at hw₁
        have hEq := hw₁.symm.trans hw₂
        simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at hEq
        exact Subtype.ext hEq.1
    have hcard_le : bad.card ≤ Fintype.card (Fin ℓ × Bool) := by
      calc bad.card = Fintype.card {i : Fin m // i ∈ bad} := (Fintype.card_coe bad).symm
        _ ≤ Fintype.card (Fin ℓ × Bool) := Fintype.card_le_of_injective f hf_inj
    simpa [Fintype.card_prod, mul_comm] using hcard_le
  have hex_good : ∃ i₀ : Fin m, ¬touchesApex i₀ := by
    have hlt : bad.card < (Finset.univ : Finset (Fin m)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      have := hG.m_ge; omega
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨i₀, by simpa [bad] using hi₀⟩
  obtain ⟨i₀, hgood⟩ := hex_good
  let inW (t : Fin n) : Prop := ∃ w : Fin (wSize i₀), e t = .inr (.inr ⟨i₀, w⟩)
  have hbdry_out : ∀ t : Fin n, inW t → ¬inW (cycNext t) →
      e (cycNext t) = .inr (.inl (portU i₀)) ∨ e (cycNext t) = .inr (.inl (portV i₀)) := by
    intro t ⟨w, hw⟩ hnot
    have hadj := he t
    rw [hw] at hadj
    rcases hx : e (cycNext t) with k | (c_v | ⟨j, w'⟩)
    · exfalso; exact hgood ⟨t, Or.inl ⟨⟨w, hw⟩, ⟨k, hx⟩⟩⟩
    · rw [hx] at hadj
      rcases hG.only_ports i₀ w c_v hadj with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · by_cases hji : j = i₀
      · subst hji; exact absurd ⟨w', hx⟩ hnot
      · rw [hx] at hadj
        exact absurd hadj (hG.no_inter_W i₀ j w w' (Ne.symm hji))
  have hbdry_in : ∀ t : Fin n, ¬inW t → inW (cycNext t) →
      e t = .inr (.inl (portU i₀)) ∨ e t = .inr (.inl (portV i₀)) := by
    intro t hnot ⟨w, hw⟩
    have hadj := (he t).symm
    rw [hw] at hadj
    rcases hx : e t with k | (c_v | ⟨j, w'⟩)
    · exfalso; exact hgood ⟨t, Or.inr ⟨⟨k, hx⟩, ⟨w, hw⟩⟩⟩
    · rw [hx] at hadj
      rcases hG.only_ports i₀ w c_v hadj with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · by_cases hji : j = i₀
      · subst hji; exact absurd ⟨w', hx⟩ hnot
      · rw [hx] at hadj
        exact absurd hadj (hG.no_inter_W i₀ j w w' (Ne.symm hji))
  have hiter_val : ∀ (t : Fin n) (k : ℕ), (cycNext^[k] t).val = (t.val + k) % n := by
    intro t k
    induction k with
    | zero => simp [Nat.mod_eq_of_lt t.isLt]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change ((cycNext^[k] t).val + 1) % n = (t.val + (k + 1)) % n
      rw [ih, Nat.mod_add_mod, Nat.add_assoc]
  have hiter_n : ∀ t : Fin n, cycNext^[n] t = t := fun t => by
    ext; rw [hiter_val, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
  let w0 : Fin (wSize i₀) := ⟨0, hG.w_pos i₀⟩
  let k0 : Fin ℓ := ⟨0, hG.ell_pos⟩
  let tW := e.symm (.inr (.inr ⟨i₀, w0⟩))
  let tK := e.symm (.inl k0)
  have htW_in : inW tW := ⟨w0, e.apply_symm_apply _⟩
  have htK_not : ¬inW tK := by
    rintro ⟨w, hw⟩; rw [e.apply_symm_apply] at hw; cases hw
  have hex_enter : ∃ k : ℕ, inW (cycNext^[k] tK) := by
    let d := (tW.val + n - tK.val) % n
    refine ⟨d, ?_⟩
    have hEq : cycNext^[d] tK = tW := by
      ext; rw [hiter_val]
      have h1 : (tK.val + (tW.val + n - tK.val) % n) % n = (tK.val + (tW.val + n - tK.val)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : tK.val + (tW.val + n - tK.val) = tW.val + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt tW.isLt]
    rwa [hEq]
  have hiter_inj : ∀ (t₀ : Fin n) (a b : ℕ), a < n → b < n →
      cycNext^[a] t₀ = cycNext^[b] t₀ → a = b := by
    intro t₀ a b ha hb heq
    have hv := congrArg Fin.val heq
    rw [hiter_val, hiter_val] at hv
    have ht := t₀.isLt
    have hmod_cases : ∀ x : ℕ, x < n →
        (t₀.val + x) % n = if t₀.val + x < n then t₀.val + x else t₀.val + x - n := by
      intro x hx; split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod_cases a ha, hmod_cases b hb] at hv
    split_ifs at hv <;> omega
  let kEnter := Nat.find hex_enter
  have hkEnter_in : inW (cycNext^[kEnter] tK) := Nat.find_spec hex_enter
  have hkEnter_pos : 0 < kEnter := by
    by_contra h0
    have hk0 : kEnter = 0 := by omega
    rw [hk0, Function.iterate_zero_apply] at hkEnter_in
    exact htK_not hkEnter_in
  let tStart := cycNext^[kEnter - 1] tK
  have htStart_not : ¬inW tStart := Nat.find_min hex_enter (by omega)
  have htStart_next_in : inW (cycNext tStart) := by
    have hEq : cycNext tStart = cycNext^[kEnter] tK := by
      rw [← Function.iterate_succ_apply' cycNext (kEnter - 1) tK]; congr 1; omega
    rwa [hEq]
  have htStart_port : e tStart = .inr (.inl (portU i₀)) ∨ e tStart = .inr (.inl (portV i₀)) :=
    hbdry_in tStart htStart_not htStart_next_in
  have hex_exit : ∃ L : ℕ, 1 ≤ L ∧ ¬inW (cycNext^[L] tStart) := by
    refine ⟨n, by omega, ?_⟩
    rw [hiter_n]; exact htStart_not
  let L := Nat.find hex_exit
  have hL_spec := Nat.find_spec hex_exit
  have hL_ge2 : 2 ≤ L := by
    by_contra hlt2
    have hL1 : L = 1 := by omega
    have hnot : ¬inW (cycNext^[L] tStart) := hL_spec.2
    rw [hL1, Function.iterate_one] at hnot
    exact hnot htStart_next_in
  have hL_in : ∀ k : ℕ, 1 ≤ k → k < L → inW (cycNext^[k] tStart) := by
    intro k hk1 hkL
    by_contra hnot
    exact Nat.find_min hex_exit hkL ⟨hk1, hnot⟩
  have hL_le_n : L < n := by
    have hd_lt : (tK.val + n - tStart.val) % n < n := Nat.mod_lt _ hn0
    have hd_pos : 1 ≤ (tK.val + n - tStart.val) % n := by
      by_contra h0
      have hmod0 : (tK.val + n - tStart.val) % n = 0 := by omega
      have hEq : tK = tStart := by
        ext
        have hlt1 := tK.isLt; have hlt2 := tStart.isLt
        by_cases hle : tStart.val ≤ tK.val
        · have : (tK.val - tStart.val + n) % n = tK.val - tStart.val := by
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hsub : tK.val + n - tStart.val = tK.val - tStart.val + n := by omega
          rw [hsub, this] at hmod0; omega
        · have : (tK.val + n - tStart.val) % n = tK.val + n - tStart.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [this] at hmod0; omega
      have hk_eq : e tStart = .inl k0 := by rw [← hEq]; exact e.apply_symm_apply _
      rcases htStart_port with h | h <;> (rw [hk_eq] at h; cases h)
    have hreach_K : cycNext^[(tK.val + n - tStart.val) % n] tStart = tK := by
      ext; rw [hiter_val]
      have h1 : (tStart.val + (tK.val + n - tStart.val) % n) % n =
          (tStart.val + (tK.val + n - tStart.val)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : tStart.val + (tK.val + n - tStart.val) = tK.val + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt tK.isLt]
    have hle : L ≤ (tK.val + n - tStart.val) % n :=
      Nat.find_min' hex_exit ⟨hd_pos, by rw [hreach_K]; exact htK_not⟩
    omega
  let tEnd := cycNext^[L] tStart
  have htEnd_ne_start : tEnd ≠ tStart := fun h => by
    have := hiter_inj tStart L 0 hL_le_n hn0 h
    omega
  have htEnd_port : e tEnd = .inr (.inl (portU i₀)) ∨ e tEnd = .inr (.inl (portV i₀)) := by
    have hprev_in : inW (cycNext^[L - 1] tStart) := hL_in (L - 1) (by omega) (by omega)
    have hnxt : cycNext (cycNext^[L - 1] tStart) = tEnd := by
      dsimp only [tEnd]
      rw [← Function.iterate_succ_apply' cycNext (L - 1) tStart]; congr 1; omega
    have hres := hbdry_out (cycNext^[L - 1] tStart) hprev_in (hnxt ▸ hL_spec.2)
    rwa [hnxt] at hres
  have hall_W_in_arc : ∀ w : Fin (wSize i₀),
      ∃ k : ℕ, 1 ≤ k ∧ k < L ∧ e (cycNext^[k] tStart) = .inr (.inr ⟨i₀, w⟩) := by
    intro w
    by_contra hmiss
    push Not at hmiss
    let tw := e.symm (.inr (.inr ⟨i₀, w⟩))
    let dw := (tw.val + n - tStart.val) % n
    have hdw_lt : dw < n := Nat.mod_lt _ hn0
    have hdw_eq : cycNext^[dw] tStart = tw := by
      ext; rw [hiter_val]
      have h1 : (tStart.val + dw) % n = (tStart.val + (tw.val + n - tStart.val)) % n := by
        dsimp only [dw]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : tStart.val + (tw.val + n - tStart.val) = tw.val + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt tw.isLt]
    have hdw_in : inW (cycNext^[dw] tStart) := ⟨w, by rw [hdw_eq, e.apply_symm_apply]⟩
    have hdw_gtL : L < dw := by
      by_contra hleL
      rcases Nat.eq_zero_or_pos dw with hd0 | hdpos
      · rw [hd0, Function.iterate_zero_apply] at hdw_in; exact htStart_not hdw_in
      · by_cases hdL : dw = L
        · rw [hdL] at hdw_in; exact hL_spec.2 hdw_in
        · exact hmiss dw hdpos (by omega) (by rw [hdw_eq, e.apply_symm_apply])
    have hex2 : ∃ j : ℕ, inW (cycNext^[L + j] tStart) := by
      refine ⟨dw - L, ?_⟩
      have hadd : L + (dw - L) = dw := by omega
      rwa [hadd]
    let j0 := Nat.find hex2
    have hj0_in : inW (cycNext^[L + j0] tStart) := Nat.find_spec hex2
    have hj0_pos : 0 < j0 := by
      by_contra h0
      have hj00 : j0 = 0 := by omega
      rw [hj00, add_zero] at hj0_in
      exact hL_spec.2 hj0_in
    have hj0_prev : ¬inW (cycNext^[L + (j0 - 1)] tStart) := Nat.find_min hex2 (by omega)
    have hstep_j0 : cycNext (cycNext^[L + (j0 - 1)] tStart) = cycNext^[L + j0] tStart := by
      rw [← Function.iterate_succ_apply' cycNext (L + (j0 - 1)) tStart]; congr 1; omega
    have hport_j0 := hbdry_in (cycNext^[L + (j0 - 1)] tStart) hj0_prev (hstep_j0 ▸ hj0_in)
    have hj0_le : L + j0 ≤ dw := by
      have hadd : L + (dw - L) = dw := by omega
      have : j0 ≤ dw - L := Nat.find_min' hex2 (by rwa [hadd])
      omega
    have hj0_eq1 : j0 = 1 := by
      have hne_st : cycNext^[L + (j0 - 1)] tStart ≠ tStart := fun h => by
        have := hiter_inj tStart (L + (j0 - 1)) 0 (by omega) hn0 h
        omega
      have heq_end : cycNext^[L + (j0 - 1)] tStart = tEnd := by
        rcases htStart_port with hsU | hsV <;> rcases htEnd_port with heU | heV
        · exact absurd (e.injective (heU.trans hsU.symm)) htEnd_ne_start
        · rcases hport_j0 with hjU | hjV
          · exact absurd (e.injective (hjU.trans hsU.symm)) hne_st
          · exact e.injective (hjV.trans heV.symm)
        · rcases hport_j0 with hjU | hjV
          · exact e.injective (hjU.trans heU.symm)
          · exact absurd (e.injective (hjV.trans hsV.symm)) hne_st
        · exact absurd (e.injective (heV.trans hsV.symm)) htEnd_ne_start
      have hdiff := hiter_inj tStart (L + (j0 - 1)) L (by omega) hL_le_n heq_end
      omega
    have hL1_in : inW (cycNext^[L + 1] tStart) := hj0_eq1 ▸ hj0_in
    let dK := (tK.val + n - tStart.val) % n
    have hdK_lt : dK < n := Nat.mod_lt _ hn0
    have hdK_eq : cycNext^[dK] tStart = tK := by
      ext; rw [hiter_val]
      have h1 : (tStart.val + dK) % n = (tStart.val + (tK.val + n - tStart.val)) % n := by
        dsimp only [dK]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : tStart.val + (tK.val + n - tStart.val) = tK.val + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt tK.isLt]
    have hdK_gt : L + 1 < dK := by
      have hdK_ne0 : dK ≠ 0 := by
        intro h0
        have hEq : tK = tStart := by rw [← hdK_eq, h0, Function.iterate_zero_apply]
        have hk_eq : e tStart = .inl k0 := by rw [← hEq]; exact e.apply_symm_apply _
        rcases htStart_port with h | h <;> (rw [hk_eq] at h; cases h)
      have hdK_geL : L ≤ dK := Nat.find_min' hex_exit ⟨by omega, by rw [hdK_eq]; exact htK_not⟩
      have hdK_neL : dK ≠ L := by
        intro hEqL
        have hEq : tEnd = tK := by dsimp only [tEnd]; rw [← hEqL, hdK_eq]
        have hk_eq : e tEnd = .inl k0 := by rw [hEq]; exact e.apply_symm_apply _
        rcases htEnd_port with h | h <;> (rw [hk_eq] at h; cases h)
      have hdK_neL1 : dK ≠ L + 1 := by
        intro hEqL1
        rw [← hEqL1, hdK_eq] at hL1_in
        exact htK_not hL1_in
      omega
    have hex_exit2 : ∃ r : ℕ, ¬inW (cycNext^[L + 1 + r] tStart) := by
      refine ⟨dK - (L + 1), ?_⟩
      have hadd : L + 1 + (dK - (L + 1)) = dK := by omega
      rw [hadd, hdK_eq]; exact htK_not
    let r0 := Nat.find hex_exit2
    have hr0_not : ¬inW (cycNext^[L + 1 + r0] tStart) := Nat.find_spec hex_exit2
    have hr0_pos : 0 < r0 := by
      by_contra h0
      have hr00 : r0 = 0 := by omega
      rw [hr00, add_zero] at hr0_not
      exact hr0_not hL1_in
    have hr0_prev : inW (cycNext^[L + 1 + (r0 - 1)] tStart) :=
      of_not_not (Nat.find_min hex_exit2 (by omega))
    have hr0_le : L + 1 + r0 ≤ dK := by
      have hadd : L + 1 + (dK - (L + 1)) = dK := by omega
      have : r0 ≤ dK - (L + 1) := Nat.find_min' hex_exit2 (by rw [hadd, hdK_eq]; exact htK_not)
      omega
    have hstep_r0 : cycNext (cycNext^[L + 1 + (r0 - 1)] tStart) = cycNext^[L + 1 + r0] tStart := by
      rw [← Function.iterate_succ_apply' cycNext (L + 1 + (r0 - 1)) tStart]; congr 1; omega
    have hport_r0 := hbdry_out (cycNext^[L + 1 + (r0 - 1)] tStart) hr0_prev (hstep_r0 ▸ hr0_not)
    rw [hstep_r0] at hport_r0
    have hne_s : cycNext^[L + 1 + r0] tStart ≠ tStart := fun h => by
      have := hiter_inj tStart (L + 1 + r0) 0 (by omega) hn0 h
      omega
    have hne_e : cycNext^[L + 1 + r0] tStart ≠ tEnd := fun h => by
      have := hiter_inj tStart (L + 1 + r0) L (by omega) hL_le_n h
      omega
    rcases htStart_port with hsU | hsV <;> rcases htEnd_port with heU | heV
    · exact absurd (e.injective (heU.trans hsU.symm)) htEnd_ne_start
    · rcases hport_r0 with hrU | hrV
      · exact hne_s (e.injective (hrU.trans hsU.symm))
      · exact hne_e (e.injective (hrV.trans heV.symm))
    · rcases hport_r0 with hrU | hrV
      · exact hne_e (e.injective (hrU.trans heU.symm))
      · exact hne_s (e.injective (hrV.trans hsV.symm))
    · exact absurd (e.injective (heV.trans hsV.symm)) htEnd_ne_start
  have hlift : ∀ k : ℕ, k ≤ L → ∃ x : LocalGadgetVert (wSize i₀),
      localToGen portU portV i₀ x = e (cycNext^[k] tStart) ∧
      (1 ≤ k → k < L → ∃ w, x = .inr w) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      rcases htStart_port with h | h
      · exact ⟨.inl false, h.symm, by omega⟩
      · exact ⟨.inl true, h.symm, by omega⟩
    · by_cases hkL : k = L
      · subst hkL
        rcases htEnd_port with h | h
        · exact ⟨.inl false, h.symm, by omega⟩
        · exact ⟨.inl true, h.symm, by omega⟩
      · obtain ⟨w, hw⟩ := hL_in k (by omega) (by omega)
        exact ⟨.inr w, hw.symm, fun _ _ => ⟨w, rfl⟩⟩
  choose gx hgx_eq hgx_int using fun k : {k : ℕ // k ≤ L} => hlift k.1 k.2
  have hgx_adj : ∀ (k : ℕ) (hk : k + 1 ≤ L),
      (localGadgetGraph G portU portV i₀).Adj (gx ⟨k, by omega⟩) (gx ⟨k + 1, hk⟩) := by
    intro k hk
    have hadj : G.Adj (localToGen portU portV i₀ (gx ⟨k, by omega⟩))
        (localToGen portU portV i₀ (gx ⟨k + 1, hk⟩)) := by
      rw [hgx_eq ⟨k, by omega⟩, hgx_eq ⟨k + 1, hk⟩, Function.iterate_succ_apply']
      exact he (cycNext^[k] tStart)
    by_cases hk0 : k = 0
    · obtain ⟨w, hw⟩ := hgx_int ⟨k + 1, hk⟩ (by dsimp; omega) (by dsimp; omega)
      cases hx : gx ⟨k, by omega⟩ <;> rw [hw] <;> simpa [localGadgetGraph, hx, hw] using hadj
    · obtain ⟨w, hw⟩ := hgx_int ⟨k, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      cases hy : gx ⟨k + 1, hk⟩ <;> rw [hw] <;> simpa [localGadgetGraph, hw, hy] using hadj
  have hbuild_walk : ∀ (d : ℕ) (hd : d ≤ L),
      ∃ p : (localGadgetGraph G portU portV i₀).Walk (gx ⟨L - d, by omega⟩) (gx ⟨L, le_rfl⟩),
        p.length = d ∧
        ∀ x : LocalGadgetVert (wSize i₀),
          x ∈ p.support ↔ ∃ (j : ℕ) (hj : j ≤ L), L - d ≤ j ∧ gx ⟨j, hj⟩ = x := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨.nil, rfl, fun x => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
      constructor
      · intro h; exact ⟨L, le_rfl, by omega, h.symm⟩
      · rintro ⟨j, hj, h1, rfl⟩; congr 1; ext; dsimp; omega
    | succ d ih =>
      intro hd
      obtain ⟨q, hqlen, hqsupp⟩ := ih (by omega)
      have hstep : (localGadgetGraph G portU portV i₀).Adj
          (gx ⟨L - (d + 1), by omega⟩) (gx ⟨L - d, by omega⟩) := by
        have h := hgx_adj (L - (d + 1)) (by omega)
        have hEq : (⟨L - (d + 1) + 1, by omega⟩ : {k : ℕ // k ≤ L}) = ⟨L - d, by omega⟩ := by
          ext; dsimp; omega
        rwa [hEq] at h
      refine ⟨.cons hstep q, by simp [hqlen], fun x => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons, hqsupp]
      constructor
      · rintro (rfl | ⟨j, hj, h1, rfl⟩)
        · exact ⟨L - (d + 1), by omega, le_rfl, rfl⟩
        · exact ⟨j, hj, by omega, rfl⟩
      · rintro ⟨j, hj, h1, rfl⟩
        by_cases hj' : j = L - (d + 1)
        · left; subst hj'; rfl
        · right; exact ⟨j, hj, by omega, rfl⟩
  obtain ⟨p, hplen, hpsupp⟩ := hbuild_walk L le_rfl
  have hgx_inj : ∀ j₁ j₂ : {k : ℕ // k ≤ L}, gx j₁ = gx j₂ → j₁ = j₂ := by
    intro j₁ j₂ h
    have heq := congrArg (localToGen (ℓ := ℓ) portU portV i₀) h
    rw [hgx_eq j₁, hgx_eq j₂] at heq
    have hcyc := e.injective heq
    exact Subtype.ext (hiter_inj tStart j₁.1 j₂.1 (by have := j₁.2; omega) (by have := j₂.2; omega) hcyc)
  have hends : (gx ⟨0, Nat.zero_le _⟩ = .inl false ∧ gx ⟨L, le_rfl⟩ = .inl true) ∨
      (gx ⟨0, Nat.zero_le _⟩ = .inl true ∧ gx ⟨L, le_rfl⟩ = .inl false) := by
    have h0_eq := hgx_eq ⟨0, Nat.zero_le _⟩
    have hL_eq := hgx_eq ⟨L, le_rfl⟩
    simp only [Function.iterate_zero_apply] at h0_eq
    have hne : gx ⟨0, Nat.zero_le _⟩ ≠ gx ⟨L, le_rfl⟩ := fun h => by
      have := congrArg Subtype.val (hgx_inj _ _ h); dsimp at this; omega
    cases hgx0 : gx ⟨0, Nat.zero_le _⟩ with
    | inl b0 =>
      cases hgxL : gx ⟨L, le_rfl⟩ with
      | inl bL =>
        cases b0 <;> cases bL
        · exact absurd (hgx0.trans hgxL.symm) hne
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd (hgx0.trans hgxL.symm) hne
      | inr wL =>
        rw [hgxL] at hL_eq; rcases htEnd_port with h | h <;> (rw [h] at hL_eq; simp [localToGen] at hL_eq)
    | inr w0 =>
      rw [hgx0] at h0_eq; rcases htStart_port with h | h <;> (rw [h] at h0_eq; simp [localToGen] at h0_eq)
  have hgx_surj : ∀ x : LocalGadgetVert (wSize i₀), x ∈ p.support := by
    intro x
    rw [hpsupp]
    cases x with
    | inl b =>
      rcases hends with ⟨h0', hL'⟩ | ⟨h0', hL'⟩ <;> cases b
      · exact ⟨0, Nat.zero_le _, by omega, h0'⟩
      · exact ⟨L, le_rfl, by omega, hL'⟩
      · exact ⟨L, le_rfl, by omega, hL'⟩
      · exact ⟨0, Nat.zero_le _, by omega, h0'⟩
    | inr w =>
      obtain ⟨k, hk1, hkL, hkw⟩ := hall_W_in_arc w
      refine ⟨k, by omega, by omega, ?_⟩
      apply localToGen_injective (hG.ports_ne i₀)
      rw [hgx_eq ⟨k, by omega⟩, hkw]; rfl
  have hcard_eq : L + 1 = Fintype.card (LocalGadgetVert (wSize i₀)) := by
    let e_arc : Fin (L + 1) ≃ LocalGadgetVert (wSize i₀) :=
      Equiv.ofBijective (fun j : Fin (L + 1) => gx ⟨j.1, by omega⟩)
        ⟨fun a b h => Fin.ext (congrArg Subtype.val (hgx_inj _ _ h)),
         fun x => by
           obtain ⟨j, hjL, _, rfl⟩ := (hpsupp x).mp (hgx_surj x)
           exact ⟨⟨j, by omega⟩, rfl⟩⟩
    have := Fintype.card_congr e_arc
    simpa using this
  have hp_isPath : p.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    have hlen_supp : p.support.length = Fintype.card (LocalGadgetVert (wSize i₀)) := by
      rw [SimpleGraph.Walk.length_support, hplen, hcard_eq]
    have htoFin : p.support.toFinset = Finset.univ := by
      ext x; simp [hgx_surj x]
    have hcard_toFin : p.support.dedup.length = p.support.length := by
      rw [← List.card_toFinset, htoFin, Finset.card_univ, hlen_supp]
    have hdedup_eq : p.support.dedup = p.support :=
      (List.dedup_sublist p.support).eq_of_length hcard_toFin
    rw [← hdedup_eq]
    exact List.nodup_dedup p.support
  have hp_ham : p.IsHamiltonian := hp_isPath.isHamiltonian_of_mem hgx_surj
  rcases hends with ⟨h0', hL'⟩ | ⟨h0', hL'⟩
  · have hstart : gx ⟨L - L, by omega⟩ = .inl false := by convert h0'; simp
    exact hG.no_ham_path i₀ ⟨p.copy hstart hL', hp_ham.copy hstart hL'⟩
  · have hstart : gx ⟨L - L, by omega⟩ = .inl true := by convert h0'; simp
    exact hG.no_ham_path i₀ ⟨p.reverse.copy hL' hstart, hp_ham.reverse.copy hL' hstart⟩

/-- **Cut (C1) — Single-Copy Apex+Port Cut**: Deleting `S = K_ℓ ∪ {portU 0, portV 0}`
(`|S| = ℓ + 2`) gives `τ(G) ≤ (ℓ + 2) / 2` across **all** gadget orders `|W_i| ≥ 1`. -/
theorem genBBV_cut_C1_port {ℓ c m : ℕ} {wSize : Fin m → ℕ}
    {G : SimpleGraph (GenBBVVert ℓ c m wSize)} {portU portV : Fin m → Fin c}
    (hG : IsGenBBVGraph G portU portV) {t : ℚ} (hT : IsTough G t) :
    t ≤ ((ℓ + 2 : ℕ) : ℚ) / 2 := by
  classical
  have hm3 : 3 ≤ m := by have := hG.ell_pos; have := hG.m_ge; omega
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let S : Finset (GenBBVVert ℓ c m wSize) :=
    (Finset.univ.image Sum.inl) ∪ {.inr (.inl (portU i0)), .inr (.inl (portV i0))}
  have hcardS : S.card = ℓ + 2 := by
    have hdisj : Disjoint (Finset.univ.image (Sum.inl : Fin ℓ → GenBBVVert ℓ c m wSize))
        {.inr (.inl (portU i0)), .inr (.inl (portV i0))} := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨k, _, rfl⟩
      simp at hx2
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_univ, Fintype.card_fin, Finset.card_pair]
    intro h; exact hG.ports_ne i0 (by simpa using h)
  let lbl : ↑(S : Set (GenBBVVert ℓ c m wSize))ᶜ → Bool := fun x =>
    match x.1 with
    | .inr (.inr ⟨j, _⟩) => decide (j = i0)
    | _ => false
  have hcomp_ge2 : 2 ≤ compAfterDelete G S := by
    unfold compAfterDelete
    have hle := card_le_numComponents_of_adj_eq (G := G.induce (S : Set (GenBBVVert ℓ c m wSize))ᶜ)
      lbl (fun x y hadj => ?_) {true, false} (fun b hb => ?_)
    · simpa using hle
    · change G.Adj x.1 y.1 at hadj
      rcases hx : x.1 with kx | (cx | ⟨jx, wx⟩) <;> rcases hy : y.1 with ky | (cy | ⟨jy, wy⟩)
      · exact absurd (by simp [S, hx]) x.2
      · exact absurd (by simp [S, hx]) x.2
      · exact absurd (by simp [S, hx]) x.2
      · exact absurd (by simp [S, hy]) y.2
      · simp [lbl, hx, hy]
      · simp only [lbl, hx, hy]
        by_cases hj : jy = i0
        · subst hj
          rw [hx, hy] at hadj
          rcases hG.only_ports i0 wy cx hadj.symm with rfl | rfl
          · exact absurd (by simp [S, hx]) x.2
          · exact absurd (by simp [S, hx]) x.2
        · simp [hj]
      · exact absurd (by simp [S, hy]) y.2
      · simp only [lbl, hx, hy]
        by_cases hj : jx = i0
        · subst hj
          rw [hx, hy] at hadj
          rcases hG.only_ports i0 wx cy hadj with rfl | rfl
          · exact absurd (by simp [S, hy]) y.2
          · exact absurd (by simp [S, hy]) y.2
        · simp [hj]
      · simp only [lbl, hx, hy]
        by_cases hij : jx = jy
        · rw [hij]
        · rw [hx, hy] at hadj
          exact absurd hadj (hG.no_inter_W jx jy wx wy hij)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact ⟨⟨.inr (.inr ⟨i0, ⟨0, hG.w_pos i0⟩⟩), by simp [S]⟩, by simp [lbl]⟩
      · exact ⟨⟨.inr (.inr ⟨i1, ⟨0, hG.w_pos i1⟩⟩), by simp [S]⟩, by simp [lbl, i0, i1]⟩
  have hsep : IsSeparatingSet G S := hcomp_ge2
  have hcut := hT S hsep
  rw [hcardS] at hcut
  have hc2 : (2 : ℚ) ≤ (compAfterDelete G S : ℚ) := by exact_mod_cast hcomp_ge2
  by_cases ht0 : t ≤ 0
  · exact le_trans ht0 (by positivity)
  · push Not at ht0
    have := mul_le_mul_of_nonneg_left hc2 ht0.le
    linarith

/-- **Cut (C2) — Full Connector Cut**: Deleting `S = K_ℓ ∪ K_c` (`|S| = ℓ + c`) separates
all `m` interiors `W_0, ..., W_{m-1}` (`c ≥ m`), giving `t * m ≤ ℓ + c`. -/
theorem genBBV_cut_C2_connector {ℓ c m : ℕ} {wSize : Fin m → ℕ}
    {G : SimpleGraph (GenBBVVert ℓ c m wSize)} {portU portV : Fin m → Fin c}
    (hG : IsGenBBVGraph G portU portV) {t : ℚ} (hT : IsTough G t) :
    t * (m : ℚ) ≤ ((ℓ + c : ℕ) : ℚ) := by
  classical
  let S : Finset (GenBBVVert ℓ c m wSize) :=
    (Finset.univ.image Sum.inl) ∪ (Finset.univ.image (fun x : Fin c => .inr (.inl x)))
  have hcardS : S.card = ℓ + c := by
    have hdisj : Disjoint (Finset.univ.image (Sum.inl : Fin ℓ → GenBBVVert ℓ c m wSize))
        (Finset.univ.image (fun x : Fin c => .inr (.inl x))) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ (fun a b h => by simpa using h),
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hm3 : 3 ≤ m := by have := hG.ell_pos; have := hG.m_ge; omega
  let lbl : ↑(S : Set (GenBBVVert ℓ c m wSize))ᶜ → Fin m := fun x =>
    match x.1 with
    | .inr (.inr ⟨j, _⟩) => j
    | _ => ⟨0, by omega⟩
  have hcomp_gem : m ≤ compAfterDelete G S := by
    unfold compAfterDelete
    have hle := card_le_numComponents_of_adj_eq (G := G.induce (S : Set (GenBBVVert ℓ c m wSize))ᶜ)
      lbl (fun x y hadj => ?_) Finset.univ (fun j _ => ?_)
    · simpa using hle
    · change G.Adj x.1 y.1 at hadj
      rcases hx : x.1 with kx | (cx | ⟨jx, wx⟩)
      · exact absurd (by simp [S, hx]) x.2
      · exact absurd (by simp [S, hx]) x.2
      · rcases hy : y.1 with ky | (cy | ⟨jy, wy⟩)
        · exact absurd (by simp [S, hy]) y.2
        · exact absurd (by simp [S, hy]) y.2
        · simp only [lbl, hx, hy]
          by_cases hij : jx = jy
          · exact hij
          · rw [hx, hy] at hadj; exact absurd hadj (hG.no_inter_W jx jy wx wy hij)
    · exact ⟨⟨.inr (.inr ⟨j, ⟨0, hG.w_pos j⟩⟩), by simp [S]⟩, by simp [lbl]⟩
  have hsep : IsSeparatingSet G S := by unfold IsSeparatingSet; omega
  have hcut := hT S hsep
  rw [hcardS] at hcut
  have hcm : (m : ℚ) ≤ (compAfterDelete G S : ℚ) := by exact_mod_cast hcomp_gem
  by_cases ht0 : t ≤ 0
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg ht0 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · push Not at ht0
    exact le_trans (mul_le_mul_of_nonneg_left hcm ht0.le) hcut

/-- **Cut (C3) — Shared-Connector Cut**: If two distinct copies `i ≠ j` share a port vertex,
deleting `S = K_ℓ ∪ {u_i, v_i, u_j, v_j}` (`|S| ≤ ℓ + 3`) gives `3 * t ≤ ℓ + 3`. -/
theorem genBBV_cut_C3_shared_connector {ℓ c m : ℕ} {wSize : Fin m → ℕ}
    {G : SimpleGraph (GenBBVVert ℓ c m wSize)} {portU portV : Fin m → Fin c}
    (hG : IsGenBBVGraph G portU portV) {i j : Fin m} (hij : i ≠ j)
    (hshare : portU i = portU j ∨ portU i = portV j ∨ portV i = portU j ∨ portV i = portV j)
    {t : ℚ} (hT : IsTough G t) :
    3 * t ≤ ((ℓ + 3 : ℕ) : ℚ) := by
  classical
  have hm3 : 3 ≤ m := by have := hG.ell_pos; have := hG.m_ge; omega
  have hex_k : ∃ k : Fin m, k ≠ i ∧ k ≠ j := by
    have hlt : ({i, j} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
      have hle2 := Finset.card_le_two (a := i) (b := j)
      simp only [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact ⟨k, hk.1, hk.2⟩
  obtain ⟨k, hki, hkj⟩ := hex_k
  let ports : Finset (Fin c) := {portU i, portV i, portU j, portV j}
  have hports_le3 : ports.card ≤ 3 := by
    rcases hshare with h | h | h | h
    · have : ports = {portU i, portV i, portV j} := by
        ext x; simp only [ports, Finset.mem_insert, Finset.mem_singleton, h]; tauto
      rw [this]; exact Finset.card_le_three
    · have : ports = {portU i, portV i, portU j} := by
        ext x; simp only [ports, Finset.mem_insert, Finset.mem_singleton, h]; tauto
      rw [this]; exact Finset.card_le_three
    · have : ports = {portU i, portV i, portV j} := by
        ext x; simp only [ports, Finset.mem_insert, Finset.mem_singleton, h]; tauto
      rw [this]; exact Finset.card_le_three
    · have : ports = {portU i, portV i, portU j} := by
        ext x; simp only [ports, Finset.mem_insert, Finset.mem_singleton, h]; tauto
      rw [this]; exact Finset.card_le_three
  let S : Finset (GenBBVVert ℓ c m wSize) :=
    (Finset.univ.image Sum.inl) ∪ (ports.image (fun x : Fin c => .inr (.inl x)))
  have hcardS : S.card ≤ ℓ + 3 := by
    have h1 := Finset.card_union_le (Finset.univ.image (Sum.inl : Fin ℓ → GenBBVVert ℓ c m wSize))
      (ports.image (fun x : Fin c => .inr (.inl x)))
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin] at h1
    have h2 : (ports.image (fun x : Fin c => (.inr (.inl x) : GenBBVVert ℓ c m wSize))).card ≤ 3 :=
      Finset.card_image_le.trans hports_le3
    dsimp only [S]
    omega
  let lbl : ↑(S : Set (GenBBVVert ℓ c m wSize))ᶜ → Fin 3 := fun x =>
    match x.1 with
    | .inr (.inr ⟨idx, _⟩) => if idx = i then 0 else if idx = j then 1 else 2
    | _ => 2
  have hcomp_ge3 : 3 ≤ compAfterDelete G S := by
    unfold compAfterDelete
    have hle := card_le_numComponents_of_adj_eq (G := G.induce (S : Set (GenBBVVert ℓ c m wSize))ᶜ)
      lbl (fun x y hadj => ?_) Finset.univ (fun b _ => ?_)
    · simpa using hle
    · change G.Adj x.1 y.1 at hadj
      rcases hx : x.1 with kx | (cx | ⟨jx, wx⟩)
      · exact absurd (by simp [S, hx]) x.2
      · rcases hy : y.1 with ky | (cy | ⟨jy, wy⟩)
        · exact absurd (by simp [S, hy]) y.2
        · simp [lbl, hx, hy]
        · simp only [lbl, hx, hy]
          by_cases hj1 : jy = i
          · rw [hx, hy] at hadj
            rcases hG.only_ports jy wy cx hadj.symm with h | h
            · rw [hj1] at h; exact absurd (by simp [S, ports, hx, h]) x.2
            · rw [hj1] at h; exact absurd (by simp [S, ports, hx, h]) x.2
          · by_cases hj2 : jy = j
            · rw [hx, hy] at hadj
              rcases hG.only_ports jy wy cx hadj.symm with h | h
              · rw [hj2] at h; exact absurd (by simp [S, ports, hx, h]) x.2
              · rw [hj2] at h; exact absurd (by simp [S, ports, hx, h]) x.2
            · simp [hj1, hj2]
      · rcases hy : y.1 with ky | (cy | ⟨jy, wy⟩)
        · exact absurd (by simp [S, hy]) y.2
        · simp only [lbl, hx, hy]
          by_cases hj1 : jx = i
          · rw [hx, hy] at hadj
            rcases hG.only_ports jx wx cy hadj with h | h
            · rw [hj1] at h; exact absurd (by simp [S, ports, hy, h]) y.2
            · rw [hj1] at h; exact absurd (by simp [S, ports, hy, h]) y.2
          · by_cases hj2 : jx = j
            · rw [hx, hy] at hadj
              rcases hG.only_ports jx wx cy hadj with h | h
              · rw [hj2] at h; exact absurd (by simp [S, ports, hy, h]) y.2
              · rw [hj2] at h; exact absurd (by simp [S, ports, hy, h]) y.2
            · simp [hj1, hj2]
        · simp only [lbl, hx, hy]
          by_cases hxy : jx = jy
          · rw [hxy]
          · rw [hx, hy] at hadj; exact absurd hadj (hG.no_inter_W jx jy wx wy hxy)
    · fin_cases b
      · exact ⟨⟨.inr (.inr ⟨i, ⟨0, hG.w_pos i⟩⟩), by simp [S]⟩, by simp [lbl]⟩
      · exact ⟨⟨.inr (.inr ⟨j, ⟨0, hG.w_pos j⟩⟩), by simp [S]⟩, by simp [lbl, hij.symm]⟩
      · exact ⟨⟨.inr (.inr ⟨k, ⟨0, hG.w_pos k⟩⟩), by simp [S]⟩, by simp [lbl, hki, hkj]⟩
  have hsep : IsSeparatingSet G S := by unfold IsSeparatingSet; omega
  have hcut := hT S hsep
  have hc3 : (3 : ℚ) ≤ (compAfterDelete G S : ℚ) := by exact_mod_cast hcomp_ge3
  have hSq : (S.card : ℚ) ≤ ((ℓ + 3 : ℕ) : ℚ) := by exact_mod_cast hcardS
  by_cases ht0 : t ≤ 0
  · linarith
  · push Not at ht0
    have := mul_le_mul_of_nonneg_left hc3 ht0.le
    linarith

/-- Consequence of Cut (C3): if `3 * t > ℓ + 3`, then all `2 * m` port occurrences are pairwise
distinct, forcing `2 * m ≤ c`. -/
theorem genBBV_two_mul_m_le_c_of_no_shared {ℓ c m : ℕ} {wSize : Fin m → ℕ}
    {G : SimpleGraph (GenBBVVert ℓ c m wSize)} {portU portV : Fin m → Fin c}
    (hG : IsGenBBVGraph G portU portV) {t : ℚ} (hT : IsTough G t)
    (hgt : ((ℓ + 3 : ℕ) : ℚ) < 3 * t) : 2 * m ≤ c := by
  let f : Fin m × Bool → Fin c := fun p => if p.2 then portV p.1 else portU p.1
  have hf_inj : Function.Injective f := by
    rintro ⟨i, bi⟩ ⟨j, bj⟩ heq
    by_cases hij : i = j
    · subst hij
      cases bi <;> cases bj
      · rfl
      · exfalso; exact hG.ports_ne i heq
      · exfalso; exact hG.ports_ne i heq.symm
      · rfl
    · exfalso
      have hshare : portU i = portU j ∨ portU i = portV j ∨ portV i = portU j ∨ portV i = portV j := by
        cases bi <;> cases bj <;> simp [f] at heq
        · exact Or.inl heq
        · exact Or.inr (Or.inl heq)
        · exact Or.inr (Or.inr (Or.inl heq))
        · exact Or.inr (Or.inr (Or.inr heq))
      have := genBBV_cut_C3_shared_connector hG hij hshare hT
      linarith
  have := Fintype.card_le_of_injective f hf_inj
  simpa [Fintype.card_prod, mul_comm] using this

/-- **Cut (C4) — Multi-Copy Interior Cut**: Given `J ⊂neq Fin m` (nonempty, leaving some `r ∉ J`)
and local cuts `S_loc i` in each `H_i` (`i ∈ J`), deleting `S = K_ℓ ∪ ⋃_{i ∈ J} localToGen(S_loc i)`
gives `|S| ≤ ℓ + ∑_{i ∈ J} |S_loc i|` and `compAfterDelete G S ≥ (∑_{i ∈ J} ω'_i) + 1`. -/
theorem genBBV_cut_C4_multicopy {ℓ c m : ℕ} {wSize : Fin m → ℕ}
    {G : SimpleGraph (GenBBVVert ℓ c m wSize)} {portU portV : Fin m → Fin c}
    (hG : IsGenBBVGraph G portU portV)
    {J : Finset (Fin m)} (_hJne : J.Nonempty) (hJlt : J.card < m)
    (Sloc : ∀ i : Fin m, Finset (LocalGadgetVert (wSize i)))
    (_hω_pos : ∀ i ∈ J, 1 ≤ omegaPrime (localGadgetGraph G portU portV i) (.inl false) (.inl true) (Sloc i)) :
    ∃ S : Finset (GenBBVVert ℓ c m wSize),
      S.card ≤ ℓ + ∑ i ∈ J, (Sloc i).card ∧
      (∑ i ∈ J, omegaPrime (localGadgetGraph G portU portV i) (.inl false) (.inl true) (Sloc i)) + 1 ≤
        compAfterDelete G S := by
  classical
  have hex_r : ∃ r : Fin m, r ∉ J := by
    have hlt : J.card < (Finset.univ : Finset (Fin m)).card := by simpa using hJlt
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨r, hr⟩
  obtain ⟨r, hrJ⟩ := hex_r
  let S : Finset (GenBBVVert ℓ c m wSize) :=
    (Finset.univ.image Sum.inl) ∪
    J.biUnion (fun i => (Sloc i).image (localToGen (ℓ := ℓ) portU portV i))
  have hcardS : S.card ≤ ℓ + ∑ i ∈ J, (Sloc i).card := by
    have h1 := Finset.card_union_le (Finset.univ.image (Sum.inl : Fin ℓ → GenBBVVert ℓ c m wSize))
      (J.biUnion (fun i => (Sloc i).image (localToGen (ℓ := ℓ) portU portV i)))
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin] at h1
    have h2 : (J.biUnion (fun i => (Sloc i).image (localToGen (ℓ := ℓ) portU portV i))).card ≤
        ∑ i ∈ J, (Sloc i).card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => Finset.card_image_le)
    dsimp only [S]
    omega
  let Hi (i : Fin m) := (localGadgetGraph G portU portV i).induce (Sloc i : Set (LocalGadgetVert (wSize i)))ᶜ
  let goodC (i : Fin m) : Finset (Hi i).ConnectedComponent :=
    Finset.univ.filter (fun comp => ∀ x : ↑(Sloc i : Set (LocalGadgetVert (wSize i)))ᶜ,
      x ∈ comp → x.1 ≠ .inl false ∧ x.1 ≠ .inl true)
  have hgoodC_card : ∀ i : Fin m,
      (goodC i).card = omegaPrime (localGadgetGraph G portU portV i) (.inl false) (.inl true) (Sloc i) := by
    intro i
    unfold omegaPrime
    rw [Nat.card_eq_fintype_card]
    symm
    convert Fintype.card_ofFinset
      (p := {comp : (Hi i).ConnectedComponent |
        ∀ x : ↑(Sloc i : Set (LocalGadgetVert (wSize i)))ᶜ,
          x ∈ comp → x.1 ≠ .inl false ∧ x.1 ≠ .inl true})
      (goodC i) (by intro comp; simp [goodC])
  let lbl : ↑(S : Set (GenBBVVert ℓ c m wSize))ᶜ → Option (Σ i : Fin m, (Hi i).ConnectedComponent) :=
    fun x =>
      match h : x.1 with
      | .inr (.inr ⟨i, w⟩) =>
        if hiJ : i ∈ J then
          have hw_not : (.inr w : LocalGadgetVert (wSize i)) ∉ Sloc i := by
            intro hwS
            apply x.2
            rw [h]
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨i, hiJ, Finset.mem_image.mpr ⟨.inr w, hwS, rfl⟩⟩)
          let comp := (Hi i).connectedComponentMk ⟨.inr w, hw_not⟩
          if comp ∈ goodC i then some ⟨i, comp⟩ else none
        else none
      | _ => none
  have hlbl_adj : ∀ x y : ↑(S : Set (GenBBVVert ℓ c m wSize))ᶜ,
      (G.induce (S : Set (GenBBVVert ℓ c m wSize))ᶜ).Adj x y → lbl x = lbl y := by
    have hstep_good : ∀ (x y : ↑(S : Set (GenBBVVert ℓ c m wSize))ᶜ) (i : Fin m) (w : Fin (wSize i))
        (hx : x.1 = .inr (.inr ⟨i, w⟩)) (hiJ : i ∈ J)
        (hw_not : (.inr w : LocalGadgetVert (wSize i)) ∉ Sloc i),
        (Hi i).connectedComponentMk ⟨.inr w, hw_not⟩ ∈ goodC i →
        G.Adj x.1 y.1 →
        ∃ (w' : Fin (wSize i)) (hy : y.1 = .inr (.inr ⟨i, w'⟩))
          (hw'_not : (.inr w' : LocalGadgetVert (wSize i)) ∉ Sloc i),
          (Hi i).connectedComponentMk ⟨.inr w', hw'_not⟩ =
            (Hi i).connectedComponentMk ⟨.inr w, hw_not⟩ := by
      intro x y i w hx hiJ hw_not hcomp_good hadj
      rw [hx] at hadj
      rcases hy : y.1 with ky | (cy | ⟨j, w'⟩)
      · exact absurd (by simp [S, hy]) y.2
      · rw [hy] at hadj
        rcases hG.only_ports i w cy hadj with rfl | rfl
        · have hnot_loc : (.inl false : LocalGadgetVert (wSize i)) ∉ Sloc i := fun hloc => by
            apply y.2; rw [hy]
            exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨i, hiJ, Finset.mem_image.mpr ⟨.inl false, hloc, rfl⟩⟩)
          have hloc_adj : (Hi i).Adj ⟨.inr w, hw_not⟩ ⟨.inl false, hnot_loc⟩ := hadj
          have hsame : (Hi i).connectedComponentMk ⟨.inl false, hnot_loc⟩ =
              (Hi i).connectedComponentMk ⟨.inr w, hw_not⟩ :=
            (SimpleGraph.ConnectedComponent.sound hloc_adj.reachable).symm
          simp only [goodC, Finset.mem_filter, Finset.mem_univ, true_and] at hcomp_good
          exact absurd rfl (hcomp_good ⟨.inl false, hnot_loc⟩ hsame).1
        · have hnot_loc : (.inl true : LocalGadgetVert (wSize i)) ∉ Sloc i := fun hloc => by
            apply y.2; rw [hy]
            exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨i, hiJ, Finset.mem_image.mpr ⟨.inl true, hloc, rfl⟩⟩)
          have hloc_adj : (Hi i).Adj ⟨.inr w, hw_not⟩ ⟨.inl true, hnot_loc⟩ := hadj
          have hsame : (Hi i).connectedComponentMk ⟨.inl true, hnot_loc⟩ =
              (Hi i).connectedComponentMk ⟨.inr w, hw_not⟩ :=
            (SimpleGraph.ConnectedComponent.sound hloc_adj.reachable).symm
          simp only [goodC, Finset.mem_filter, Finset.mem_univ, true_and] at hcomp_good
          exact absurd rfl (hcomp_good ⟨.inl true, hnot_loc⟩ hsame).2
      · by_cases hij : j = i
        · subst hij
          rw [hy] at hadj
          have hw'_not : (.inr w' : LocalGadgetVert (wSize j)) ∉ Sloc j := fun hloc => by
            apply y.2; rw [hy]
            exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨j, hiJ, Finset.mem_image.mpr ⟨.inr w', hloc, rfl⟩⟩)
          have hloc_adj : (Hi j).Adj ⟨.inr w, hw_not⟩ ⟨.inr w', hw'_not⟩ := hadj
          exact ⟨w', rfl, hw'_not, (SimpleGraph.ConnectedComponent.sound hloc_adj.reachable).symm⟩
        · rw [hy] at hadj
          exact absurd hadj (hG.no_inter_W i j w w' (Ne.symm hij))
    have hlbl_eq : ∀ (x : ↑(S : Set (GenBBVVert ℓ c m wSize))ᶜ) (i : Fin m) (w : Fin (wSize i))
        (hx : x.1 = .inr (.inr ⟨i, w⟩)) (hiJ : i ∈ J)
        (hw_not : (.inr w : LocalGadgetVert (wSize i)) ∉ Sloc i),
        lbl x = if (Hi i).connectedComponentMk ⟨.inr w, hw_not⟩ ∈ goodC i then
          some ⟨i, (Hi i).connectedComponentMk ⟨.inr w, hw_not⟩⟩ else none := by
      intro x i w hx hiJ hw_not
      dsimp only [lbl]
      split
      · rename_i i' w' hEq
        rw [hx] at hEq
        simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at hEq
        rcases hEq with ⟨rfl, hwEq⟩
        have hw_eq : w = w' := eq_of_heq hwEq; subst hw_eq
        simp only [hiJ, ↓reduceDIte]
      · rename_i hne; exact absurd hx (hne i w)
    have hlbl_ne_none : ∀ (x : ↑(S : Set (GenBBVVert ℓ c m wSize))ᶜ),
        lbl x ≠ none →
        ∃ (i : Fin m) (w : Fin (wSize i)) (_ : x.1 = .inr (.inr ⟨i, w⟩)) (hiJ : i ∈ J)
          (hw_not : (.inr w : LocalGadgetVert (wSize i)) ∉ Sloc i),
          (Hi i).connectedComponentMk ⟨.inr w, hw_not⟩ ∈ goodC i ∧
          lbl x = some ⟨i, (Hi i).connectedComponentMk ⟨.inr w, hw_not⟩⟩ := by
      intro x hne
      dsimp only [lbl] at hne
      split at hne
      · rename_i i w hx
        by_cases hiJ : i ∈ J
        · simp only [hiJ, ↓reduceDIte] at hne
          split_ifs at hne with hgood
          · have hw_not : (.inr w : LocalGadgetVert (wSize i)) ∉ Sloc i := by
              intro hwS
              apply x.2
              rw [hx]
              exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨i, hiJ, Finset.mem_image.mpr ⟨.inr w, hwS, rfl⟩⟩)
            exact ⟨i, w, hx, hiJ, hw_not, hgood,
              (hlbl_eq x i w hx hiJ hw_not).trans (by simp [hgood])⟩
          · exact absurd rfl hne
        · simp [hiJ] at hne
      · exact absurd rfl hne
    intro x y hadj
    change G.Adj x.1 y.1 at hadj
    by_cases hlx : lbl x = none
    · by_cases hly : lbl y = none
      · rw [hlx, hly]
      · obtain ⟨i, w, hy, hiJ, hw_not, hgood, _⟩ := hlbl_ne_none y hly
        obtain ⟨wx, hx, hwx_not, hsame⟩ := hstep_good y x i w hy hiJ hw_not hgood hadj.symm
        have hval := hlbl_eq x i wx hx hiJ hwx_not
        simp only [hsame, hgood, ↓reduceIte, hlx] at hval
        cases hval
    · obtain ⟨i, w, hx, hiJ, hw_not, hgood, hlx_eq⟩ := hlbl_ne_none x hlx
      obtain ⟨wy, hy, hwy_not, hsame⟩ := hstep_good x y i w hx hiJ hw_not hgood hadj
      have hval := hlbl_eq y i wy hy hiJ hwy_not
      simp only [hsame, hgood, ↓reduceIte] at hval
      rw [hlx_eq, hval]
  let Tgood : Finset (Option (Σ i : Fin m, (Hi i).ConnectedComponent)) :=
    J.biUnion (fun i => (goodC i).image (fun comp => some ⟨i, comp⟩))
  let T : Finset (Option (Σ i : Fin m, (Hi i).ConnectedComponent)) := insert none Tgood
  have hnone_not : (none : Option (Σ i : Fin m, (Hi i).ConnectedComponent)) ∉ Tgood := by
    intro h
    rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩
    rcases Finset.mem_image.mp hi with ⟨_, _, hEq⟩
    cases hEq
  have hT_card : T.card = (∑ i ∈ J, (goodC i).card) + 1 := by
    rw [Finset.card_insert_of_notMem hnone_not, Finset.card_biUnion]
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.card_image_of_injective _ (fun a b h => by simpa using h)
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨b, _, hEq⟩
      simp only [Option.some.injEq, Sigma.mk.inj_iff] at hEq
      exact hij hEq.1.symm
  have hT_hit : ∀ b ∈ T, ∃ x : ↑(S : Set (GenBBVVert ℓ c m wSize))ᶜ, lbl x = b := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb_good
    · have hr_notS : (.inr (.inr ⟨r, ⟨0, hG.w_pos r⟩⟩) : GenBBVVert ℓ c m wSize) ∉ S := by
        intro hS
        rcases Finset.mem_union.mp hS with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨_, _, hEq⟩; cases hEq
        · rcases Finset.mem_biUnion.mp h2 with ⟨i, hiJ, hi⟩
          rcases Finset.mem_image.mp hi with ⟨x, _, hEq⟩
          cases x with
          | inl b => cases b <;> simp [localToGen] at hEq
          | inr w =>
            simp only [localToGen, Sum.inr.injEq, Sigma.mk.inj_iff] at hEq
            exact hrJ (hEq.1 ▸ hiJ)
      refine ⟨⟨.inr (.inr ⟨r, ⟨0, hG.w_pos r⟩⟩), hr_notS⟩, ?_⟩
      simp [lbl, hrJ]
    · rcases Finset.mem_biUnion.mp hb_good with ⟨i, hiJ, hi⟩
      rcases Finset.mem_image.mp hi with ⟨comp, hcomp, rfl⟩
      obtain ⟨v, hv⟩ := comp.nonempty_supp
      have hcomp_mem := hcomp
      simp only [goodC, Finset.mem_filter, Finset.mem_univ, true_and] at hcomp_mem
      have ⟨hv0, hv1⟩ := hcomp_mem v hv
      cases hvx : v.1 with
      | inl b => cases b <;> simp [hvx] at hv0 hv1
      | inr w =>
        have hw_notS : (.inr (.inr ⟨i, w⟩) : GenBBVVert ℓ c m wSize) ∉ S := by
          intro hS
          rcases Finset.mem_union.mp hS with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨_, _, hEq⟩; cases hEq
          · rcases Finset.mem_biUnion.mp h2 with ⟨j, _, hj⟩
            rcases Finset.mem_image.mp hj with ⟨z, hzloc, hEq⟩
            cases z with
            | inl b => cases b <;> simp [localToGen] at hEq
            | inr wz =>
              simp only [localToGen, Sum.inr.injEq, Sigma.mk.inj_iff] at hEq
              rcases hEq with ⟨rfl, hwEq⟩
              have hweq : wz = w := eq_of_heq hwEq; subst hweq
              exact v.2 (hvx ▸ hzloc)
        refine ⟨⟨.inr (.inr ⟨i, w⟩), hw_notS⟩, ?_⟩
        have hcomp_eq : (Hi i).connectedComponentMk ⟨.inr w, hvx ▸ v.2⟩ = comp := by
          have hv_eq : (⟨.inr w, hvx ▸ v.2⟩ : ↑(Sloc i : Set (LocalGadgetVert (wSize i)))ᶜ) = v :=
            Subtype.ext hvx.symm
          rw [hv_eq]; exact hv
        simp only [lbl, hiJ, ↓reduceDIte, hcomp_eq, hcomp, ↓reduceIte]
  have hcomp_lb : T.card ≤ compAfterDelete G S := by
    unfold compAfterDelete
    exact card_le_numComponents_of_adj_eq lbl hlbl_adj T hT_hit
  refine ⟨S, hcardS, ?_⟩
  rw [hT_card] at hcomp_lb
  simpa [hgoodC_card] using hcomp_lb

/-- **Theorem 2.4(1) — Unconditional Minimum Order `25` for `τ(G) ≥ 3/2`**:
Across ALL heterogeneous, connector-sharing generalized BBV graphs with unrestricted gadget
orders `|V(H_i)| ≥ 3`, `IsTough G (3/2) → 25 ≤ |V(G)|`. -/
theorem theorem2_4_bbv_min_order_25 {ℓ c m : ℕ} {wSize : Fin m → ℕ}
    {G : SimpleGraph (GenBBVVert ℓ c m wSize)} {portU portV : Fin m → Fin c}
    (hG : IsGenBBVGraph G portU portV) (hT : IsTough G (3 / 2)) :
    25 ≤ Fintype.card (GenBBVVert ℓ c m wSize) := by
  classical
  rw [card_genBBVVert]
  have hell := hG.ell_pos
  have hm := hG.m_ge
  by_cases h1 : ℓ = 1
  · have hc_ge : 2 * m ≤ c :=
      genBBV_two_mul_m_le_c_of_no_shared hG hT (by rw [h1]; norm_num)
    have hw_ge6 : ∀ i : Fin m, 6 ≤ wSize i := by
      intro i
      by_contra hle5
      have hcardH : Fintype.card (LocalGadgetVert (wSize i)) = wSize i + 2 := by
        simp [LocalGadgetVert, add_comm]
      have hlo : 3 ≤ Fintype.card (LocalGadgetVert (wSize i)) := by
        have := hG.w_pos i; omega
      have hhi : Fintype.card (LocalGadgetVert (wSize i)) ≤ 7 := by omega
      obtain ⟨S₀, hω1, hS_ub⟩ := theorem2_3_7vertex_gadget_barrier
        (H := localGadgetGraph G portU portV i) (u := .inl false) (v := .inl true)
        (by simp) hlo hhi (hG.no_ham_path i)
      have hω_card := omegaPrime_add_card_le (localGadgetGraph G portU portV i) (.inl false) (.inl true) S₀
      obtain ⟨S, hScard, hcomp⟩ := genBBV_cut_C4_multicopy hG (J := {i}) (by simp)
        (by simp; omega) (fun j => if hji : j = i then hji ▸ S₀ else ∅)
        (fun j hj => by
          have hji : j = i := Finset.mem_singleton.mp hj
          subst hji; simpa using hω1)
      simp only [Finset.sum_singleton, ↓reduceDIte] at hScard hcomp
      have hsep : IsSeparatingSet G S := by unfold IsSeparatingSet; omega
      have hcut := hT S hsep
      have hnat : 3 * (compAfterDelete G S) ≤ 2 * S.card := by
        have hq : (3 : ℚ) * (compAfterDelete G S : ℚ) ≤ 2 * (S.card : ℚ) := by linarith
        exact_mod_cast hq
      omega
    have hsum_w : 6 * m ≤ ∑ i : Fin m, wSize i := by
      calc 6 * m = ∑ _i : Fin m, 6 := by simp [mul_comm]
        _ ≤ ∑ i : Fin m, wSize i := Finset.sum_le_sum fun i _ => hw_ge6 i
    omega
  · have hℓ2 : 2 ≤ ℓ := by omega
    have hC2 := genBBV_cut_C2_connector hG hT
    have hC2_nat : 3 * m ≤ 2 * (ℓ + c) := by
      have hq : (3 : ℚ) * (m : ℚ) ≤ 2 * ((ℓ + c : ℕ) : ℚ) := by linarith
      exact_mod_cast hq
    let small3 : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => wSize i ≤ 3)
    have hs3_le : small3.card ≤ 2 * ℓ - 3 := by
      by_contra hgt
      have hge : 2 * ℓ - 2 ≤ small3.card := by omega
      obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hge
      have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
      have hJlt : J.card < m := by omega
      have hcut_each : ∀ i ∈ J, ∃ S₀ : Finset (LocalGadgetVert (wSize i)),
          1 ≤ omegaPrime (localGadgetGraph G portU portV i) (.inl false) (.inl true) S₀ ∧
          S₀.card ≤ omegaPrime (localGadgetGraph G portU portV i) (.inl false) (.inl true) S₀ := by
        intro i hi
        have hi3 : wSize i ≤ 3 := (Finset.mem_filter.mp (hJsub hi)).2
        have hcardH : Fintype.card (LocalGadgetVert (wSize i)) = wSize i + 2 := by
          simp [LocalGadgetVert, add_comm]
        exact theorem2_3_gadget_barrier_le_5 (by simp) (by have := hG.w_pos i; omega)
          (by omega) (hG.no_ham_path i)
      let Sloc' : ∀ i : Fin m, Finset (LocalGadgetVert (wSize i)) := fun i =>
        if hi : i ∈ J then (hcut_each i hi).choose else ∅
      have hω'_pos : ∀ i ∈ J, 1 ≤ omegaPrime (localGadgetGraph G portU portV i) (.inl false) (.inl true) (Sloc' i) := by
        intro i hi; simp only [Sloc', hi, ↓reduceDIte]; exact (hcut_each i hi).choose_spec.1
      have hS'_le : ∀ i ∈ J, (Sloc' i).card ≤ omegaPrime (localGadgetGraph G portU portV i) (.inl false) (.inl true) (Sloc' i) := by
        intro i hi; simp only [Sloc', hi, ↓reduceDIte]; exact (hcut_each i hi).choose_spec.2
      obtain ⟨S, hScard, hcomp⟩ := genBBV_cut_C4_multicopy hG hJne hJlt Sloc' hω'_pos
      let Ω := ∑ i ∈ J, omegaPrime (localGadgetGraph G portU portV i) (.inl false) (.inl true) (Sloc' i)
      have hΩ_ge : J.card ≤ Ω := by
        calc J.card = ∑ _i ∈ J, 1 := by simp
          _ ≤ Ω := Finset.sum_le_sum hω'_pos
      have hS_ub : S.card ≤ ℓ + Ω :=
        hScard.trans (Nat.add_le_add_left (Finset.sum_le_sum hS'_le) ℓ)
      have hsep : IsSeparatingSet G S := by unfold IsSeparatingSet; omega
      have hcut := hT S hsep
      have hnat : 3 * (compAfterDelete G S) ≤ 2 * S.card := by
        have hq : (3 : ℚ) * (compAfterDelete G S : ℚ) ≤ 2 * (S.card : ℚ) := by linarith
        exact_mod_cast hq
      omega
    have hsum_w : m + 3 * (m - small3.card) ≤ ∑ i : Fin m, wSize i := by
      have hpart : ∀ i : Fin m, (if i ∈ small3 then 1 else 4) ≤ wSize i := by
        intro i
        by_cases hi : i ∈ small3
        · simp [hi]; exact hG.w_pos i
        · simp only [hi, ↓reduceIte]
          simp only [small3, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          omega
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ => hpart i
      have hval : (∑ i : Fin m, if i ∈ small3 then 1 else 4) = small3.card + 4 * (m - small3.card) := by
        have h1 : ∀ i : Fin m, (if i ∈ small3 then 1 else 4) + (if i ∈ small3 then 3 else 0) = 4 := by
          intro i; split_ifs <;> omega
        have h2 : (∑ i : Fin m, ((if i ∈ small3 then 1 else 4) + (if i ∈ small3 then 3 else 0))) =
            ∑ _i : Fin m, 4 := Finset.sum_congr rfl fun i _ => h1 i
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter] at h2
        have hle : small3.card ≤ m := by
          have := Finset.card_le_univ small3; simpa using this
        omega
      have hle : small3.card ≤ m := by have := Finset.card_le_univ small3; simpa using this
      omega
    omega

/-- **Theorem 2.4(2) — Unconditional Minimum Order `42` for `τ(G) ≥ 2`**:
Across ALL heterogeneous, connector-sharing generalized BBV graphs with unrestricted gadget
orders `|V(H_i)| ≥ 3`, `IsTough G 2 → 42 ≤ |V(G)|`. -/
theorem theorem2_4_bbv_min_order_42 {ℓ c m : ℕ} {wSize : Fin m → ℕ}
    {G : SimpleGraph (GenBBVVert ℓ c m wSize)} {portU portV : Fin m → Fin c}
    (hG : IsGenBBVGraph G portU portV) (hT : IsTough G 2) :
    42 ≤ Fintype.card (GenBBVVert ℓ c m wSize) := by
  classical
  rw [card_genBBVVert]
  have hC1 := genBBV_cut_C1_port hG hT
  have hℓ2 : 2 ≤ ℓ := by
    have : (2 : ℚ) ≤ ((ℓ + 2 : ℕ) : ℚ) / 2 := hC1
    have hq : (4 : ℚ) ≤ (ℓ : ℚ) + 2 := by push_cast at this; linarith
    have : (2 : ℚ) ≤ (ℓ : ℚ) := by linarith
    exact_mod_cast this
  have hm := hG.m_ge
  let small5 : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => wSize i ≤ 5)
  have hs5_le : small5.card ≤ ℓ - 2 := by
    by_contra hgt
    have hge : ℓ - 1 ≤ small5.card := by omega
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hge
    have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
    have hJlt : J.card < m := by omega
    have hcut_each : ∀ i ∈ J, ∃ S₀ : Finset (LocalGadgetVert (wSize i)),
        1 ≤ omegaPrime (localGadgetGraph G portU portV i) (.inl false) (.inl true) S₀ ∧
        S₀.card + 1 ≤ 2 * omegaPrime (localGadgetGraph G portU portV i) (.inl false) (.inl true) S₀ := by
      intro i hi
      have hi5 : wSize i ≤ 5 := (Finset.mem_filter.mp (hJsub hi)).2
      have hcardH : Fintype.card (LocalGadgetVert (wSize i)) = wSize i + 2 := by
        simp [LocalGadgetVert, add_comm]
      exact theorem2_3_7vertex_gadget_barrier (by simp) (by have := hG.w_pos i; omega)
        (by omega) (hG.no_ham_path i)
    let Sloc' : ∀ i : Fin m, Finset (LocalGadgetVert (wSize i)) := fun i =>
      if hi : i ∈ J then (hcut_each i hi).choose else ∅
    have hω'_pos : ∀ i ∈ J, 1 ≤ omegaPrime (localGadgetGraph G portU portV i) (.inl false) (.inl true) (Sloc' i) := by
      intro i hi; simp only [Sloc', hi, ↓reduceDIte]; exact (hcut_each i hi).choose_spec.1
    have hS'_le : ∀ i ∈ J, (Sloc' i).card + 1 ≤ 2 * omegaPrime (localGadgetGraph G portU portV i) (.inl false) (.inl true) (Sloc' i) := by
      intro i hi; simp only [Sloc', hi, ↓reduceDIte]; exact (hcut_each i hi).choose_spec.2
    obtain ⟨S, hScard, hcomp⟩ := genBBV_cut_C4_multicopy hG hJne hJlt Sloc' hω'_pos
    let Ω := ∑ i ∈ J, omegaPrime (localGadgetGraph G portU portV i) (.inl false) (.inl true) (Sloc' i)
    have hS_sum : (∑ i ∈ J, (Sloc' i).card) + J.card ≤ 2 * Ω := by
      have h := Finset.sum_le_sum hS'_le
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum] at h
      exact h
    have hsep : IsSeparatingSet G S := by
      unfold IsSeparatingSet
      have hΩ1 : 1 ≤ Ω := by
        obtain ⟨i0, hi0⟩ := hJne
        dsimp only [Ω]
        exact le_trans (hω'_pos i0 hi0)
          (Finset.single_le_sum
            (f := fun i => omegaPrime (localGadgetGraph G portU portV i) (.inl false) (.inl true) (Sloc' i))
            (fun _ _ => Nat.zero_le _) hi0)
      omega
    have hcut := hT S hsep
    have hnat : 2 * compAfterDelete G S ≤ S.card := by exact_mod_cast hcut
    omega
  have hsum_w : 6 * m - 5 * small5.card ≤ ∑ i : Fin m, wSize i := by
    have hpart : ∀ i : Fin m, (if i ∈ small5 then 1 else 6) ≤ wSize i := by
      intro i
      by_cases hi : i ∈ small5
      · simp [hi]; exact hG.w_pos i
      · simp only [hi, ↓reduceIte]
        simp only [small5, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        omega
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ => hpart i
    have hval : (∑ i : Fin m, if i ∈ small5 then 1 else 6) + 5 * small5.card = 6 * m := by
      have h1 : ∀ i : Fin m, (if i ∈ small5 then 1 else 6) + (if i ∈ small5 then 5 else 0) = 6 := by
        intro i; split_ifs <;> omega
      have h2 : (∑ i : Fin m, ((if i ∈ small5 then 1 else 6) + (if i ∈ small5 then 5 else 0))) =
          ∑ _i : Fin m, 6 := Finset.sum_congr rfl fun i _ => h1 i
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter] at h2
      omega
    omega
  by_cases h2 : ℓ = 2
  · have hc_ge : 2 * m ≤ c :=
      genBBV_two_mul_m_le_c_of_no_shared hG hT (by rw [h2]; norm_num)
    omega
  · have hC2 := genBBV_cut_C2_connector hG hT
    have hC2_nat : 2 * m ≤ ℓ + c := by exact_mod_cast hC2
    omega

/-- **Theorem 2.4(3) — Unconditional Minimum Order `59` for `τ(G) > 2`**:
Across ALL heterogeneous, connector-sharing generalized BBV graphs with unrestricted gadget
orders `|V(H_i)| ≥ 3`, `(∃ t > 2, IsTough G t) → 59 ≤ |V(G)|`. -/
theorem theorem2_4_bbv_min_order_59 {ℓ c m : ℕ} {wSize : Fin m → ℕ}
    {G : SimpleGraph (GenBBVVert ℓ c m wSize)} {portU portV : Fin m → Fin c}
    (hG : IsGenBBVGraph G portU portV) {t : ℚ} (ht2 : 2 < t) (hT : IsTough G t) :
    59 ≤ Fintype.card (GenBBVVert ℓ c m wSize) := by
  classical
  rw [card_genBBVVert]
  have hstrict_cut : ∀ S : Finset (GenBBVVert ℓ c m wSize),
      IsSeparatingSet G S → 2 * compAfterDelete G S + 1 ≤ S.card := by
    intro S hS
    have h1 := hT S hS
    have hc_pos : (0 : ℚ) < (compAfterDelete G S : ℚ) := by
      have : 0 < compAfterDelete G S := by unfold IsSeparatingSet at hS; omega
      exact_mod_cast this
    have hlt : (2 : ℚ) * (compAfterDelete G S : ℚ) < (S.card : ℚ) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right ht2 hc_pos) h1
    have hnat : 2 * compAfterDelete G S < S.card := by exact_mod_cast hlt
    omega
  have hC1 := genBBV_cut_C1_port hG hT
  have hℓ3 : 3 ≤ ℓ := by
    have : (2 : ℚ) < ((ℓ + 2 : ℕ) : ℚ) / 2 := lt_of_lt_of_le ht2 hC1
    have hq : (4 : ℚ) < (ℓ : ℚ) + 2 := by push_cast at this; linarith
    have : (2 : ℚ) < (ℓ : ℚ) := by linarith
    have hnat : 2 < ℓ := by exact_mod_cast this
    omega
  have hm := hG.m_ge
  let small5 : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => wSize i ≤ 5)
  have hs5_le : small5.card ≤ ℓ - 3 := by
    by_contra hgt
    have hge : ℓ - 2 ≤ small5.card := by omega
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hge
    have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
    have hJlt : J.card < m := by omega
    have hcut_each : ∀ i ∈ J, ∃ S₀ : Finset (LocalGadgetVert (wSize i)),
        1 ≤ omegaPrime (localGadgetGraph G portU portV i) (.inl false) (.inl true) S₀ ∧
        S₀.card + 1 ≤ 2 * omegaPrime (localGadgetGraph G portU portV i) (.inl false) (.inl true) S₀ := by
      intro i hi
      have hi5 : wSize i ≤ 5 := (Finset.mem_filter.mp (hJsub hi)).2
      have hcardH : Fintype.card (LocalGadgetVert (wSize i)) = wSize i + 2 := by
        simp [LocalGadgetVert, add_comm]
      exact theorem2_3_7vertex_gadget_barrier (by simp) (by have := hG.w_pos i; omega)
        (by omega) (hG.no_ham_path i)
    let Sloc' : ∀ i : Fin m, Finset (LocalGadgetVert (wSize i)) := fun i =>
      if hi : i ∈ J then (hcut_each i hi).choose else ∅
    have hω'_pos : ∀ i ∈ J, 1 ≤ omegaPrime (localGadgetGraph G portU portV i) (.inl false) (.inl true) (Sloc' i) := by
      intro i hi; simp only [Sloc', hi, ↓reduceDIte]; exact (hcut_each i hi).choose_spec.1
    have hS'_le : ∀ i ∈ J, (Sloc' i).card + 1 ≤ 2 * omegaPrime (localGadgetGraph G portU portV i) (.inl false) (.inl true) (Sloc' i) := by
      intro i hi; simp only [Sloc', hi, ↓reduceDIte]; exact (hcut_each i hi).choose_spec.2
    obtain ⟨S, hScard, hcomp⟩ := genBBV_cut_C4_multicopy hG hJne hJlt Sloc' hω'_pos
    let Ω := ∑ i ∈ J, omegaPrime (localGadgetGraph G portU portV i) (.inl false) (.inl true) (Sloc' i)
    have hS_sum : (∑ i ∈ J, (Sloc' i).card) + J.card ≤ 2 * Ω := by
      have h := Finset.sum_le_sum hS'_le
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum] at h
      exact h
    have hsep : IsSeparatingSet G S := by
      unfold IsSeparatingSet
      have hΩ1 : 1 ≤ Ω := by
        obtain ⟨i0, hi0⟩ := hJne
        dsimp only [Ω]
        exact le_trans (hω'_pos i0 hi0)
          (Finset.single_le_sum
            (f := fun i => omegaPrime (localGadgetGraph G portU portV i) (.inl false) (.inl true) (Sloc' i))
            (fun _ _ => Nat.zero_le _) hi0)
      omega
    have hnat := hstrict_cut S hsep
    omega
  have hsum_w : 6 * m - 5 * small5.card ≤ ∑ i : Fin m, wSize i := by
    have hpart : ∀ i : Fin m, (if i ∈ small5 then 1 else 6) ≤ wSize i := by
      intro i
      by_cases hi : i ∈ small5
      · simp [hi]; exact hG.w_pos i
      · simp only [hi, ↓reduceIte]
        simp only [small5, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        omega
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ => hpart i
    have hval : (∑ i : Fin m, if i ∈ small5 then 1 else 6) + 5 * small5.card = 6 * m := by
      have h1 : ∀ i : Fin m, (if i ∈ small5 then 1 else 6) + (if i ∈ small5 then 5 else 0) = 6 := by
        intro i; split_ifs <;> omega
      have h2 : (∑ i : Fin m, ((if i ∈ small5 then 1 else 6) + (if i ∈ small5 then 5 else 0))) =
          ∑ _i : Fin m, 6 := Finset.sum_congr rfl fun i _ => h1 i
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter] at h2
      omega
    omega
  by_cases h3 : ℓ = 3
  · have hc_ge : 2 * m ≤ c :=
      genBBV_two_mul_m_le_c_of_no_shared hG hT (by rw [h3]; norm_num; linarith)
    omega
  · have hC2 := genBBV_cut_C2_connector hG hT
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    have hlt : (2 : ℚ) * (m : ℚ) < ((ℓ + c : ℕ) : ℚ) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right ht2 hm_pos) hC2
    have hC2_nat : 2 * m + 1 ≤ ℓ + c := by
      have : 2 * m < ℓ + c := by exact_mod_cast hlt
      omega
    omega

/-- **Theorem 2.4 (Unified Minimum-Order Rigidity Summary `25, 42, 59`)**. -/
theorem theorem2_4_bbv_unconditional_min_orders_25_42_59 {ℓ c m : ℕ} {wSize : Fin m → ℕ}
    {G : SimpleGraph (GenBBVVert ℓ c m wSize)} {portU portV : Fin m → Fin c}
    (hG : IsGenBBVGraph G portU portV) :
    (IsTough G (3 / 2) → 25 ≤ Fintype.card (GenBBVVert ℓ c m wSize)) ∧
    (IsTough G 2 → 42 ≤ Fintype.card (GenBBVVert ℓ c m wSize)) ∧
    ((∃ t : ℚ, 2 < t ∧ IsTough G t) → 59 ≤ Fintype.card (GenBBVVert ℓ c m wSize)) :=
  ⟨theorem2_4_bbv_min_order_25 hG,
   theorem2_4_bbv_min_order_42 hG,
   fun ⟨_, ht, hT⟩ => theorem2_4_bbv_min_order_59 hG ht hT⟩

end GeneralizedBBVRigidity

/-! ## Constructive Attainment: BBV General Family `G(L, 0, 1, ℓ, m)` at `n = 25, 42, 59` -/

section BBVLAttainment

/-- Vertex type of BBV's general non-Hamiltonian graph $G(L, 0, 1, \ell, m)$:
apex clique `Fin ℓ` plus `m` disjoint copies of the 8-vertex cycle-based BBV gadget `L`. -/
abbrev BBVLVert (ℓ m : ℕ) : Type := Fin ℓ ⊕ (Fin m × Fin 8)

theorem card_bbvLVert (ℓ m : ℕ) : Fintype.card (BBVLVert ℓ m) = ℓ + 8 * m := by
  simp [BBVLVert, Fintype.card_sum, Fintype.card_prod, mul_comm]

/-- Adjacency predicate for BBV's general non-Hamiltonian graph $G(L, 0, 1, \ell, m)$. -/
def bbvLAdj (ℓ m : ℕ) : BBVLVert ℓ m → BBVLVert ℓ m → Prop
  | .inl k₁, .inl k₂ => k₁ ≠ k₂
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr (i, u), .inr (j, v) =>
      if i = j then
        bbvGadgetL.Adj u v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
      else
        (u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1)

/-- Symmetry of `bbvLAdj ℓ m` (the `symm` field of `bbvLGraph`). -/
theorem bbvLGraph_symm (ℓ m : ℕ) : Std.Symm (bbvLAdj ℓ m) :=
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
        dsimp only [bbvLAdj] at h ⊢
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte] at h ⊢
          rcases h with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl h1.symm
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · have hji : j ≠ i := Ne.symm hij
          simp only [hij, hji, ↓reduceIte] at h ⊢
          exact ⟨h.2, h.1⟩⟩

/-- Irreflexivity of `bbvLAdj ℓ m` (the `loopless` field of `bbvLGraph`). -/
theorem bbvLGraph_irrefl (ℓ m : ℕ) : Std.Irrefl (bbvLAdj ℓ m) :=
  ⟨fun x h => by
    cases x with
    | inl k => exact h rfl
    | inr p =>
      rcases p with ⟨i, u⟩
      simp only [bbvLAdj, ↓reduceIte] at h
      rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact bbvGadgetL.loopless.irrefl u h1
      · rw [h1] at h2; cases h2
      · rw [h1] at h2; cases h2⟩

/-- BBV's general non-Hamiltonian graph $G(L, 0, 1, \ell, m)$ as a Mathlib `SimpleGraph`. -/
def bbvLGraph (ℓ m : ℕ) : SimpleGraph (BBVLVert ℓ m) where
  Adj := bbvLAdj ℓ m
  symm := bbvLGraph_symm ℓ m
  loopless := bbvLGraph_irrefl ℓ m

instance instDecidableRelBBVLGraph (ℓ m : ℕ) : DecidableRel (bbvLGraph ℓ m).Adj := fun x y => by
  cases x with
  | inl k₁ =>
    cases y with
    | inl k₂ => exact inferInstanceAs (Decidable (k₁ ≠ k₂))
    | inr _ => exact isTrue trivial
  | inr p₁ =>
    cases y with
    | inl _ => exact isTrue trivial
    | inr p₂ =>
      dsimp only [bbvLGraph, bbvLAdj]
      infer_instance

/-- Every `bbvLGraph ℓ m` (`ℓ ≥ 1, m ≥ 2*ℓ + 1`) is isomorphic to a generalized BBV graph
and is therefore unconditionally non-Hamiltonian. -/
theorem bbvLGraph_not_isHamiltonian {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 2 * ℓ + 1 ≤ m) :
    ¬(bbvLGraph ℓ m).IsHamiltonian := by
  let wSize : Fin m → ℕ := fun _ => 6
  let portU : Fin m → Fin (2 * m) := fun i => ⟨2 * i.1, by omega⟩
  let portV : Fin m → Fin (2 * m) := fun i => ⟨2 * i.1 + 1, by omega⟩
  let toGen : BBVLVert ℓ m → GenBBVVert ℓ (2 * m) m wSize := fun x =>
    match x with
    | .inl k => .inl k
    | .inr (i, v) =>
      if h0 : v.1 = 0 then .inr (.inl (portU i))
      else if h1 : v.1 = 1 then .inr (.inl (portV i))
      else .inr (.inr ⟨i, ⟨v.1 - 2, by dsimp only [wSize]; omega⟩⟩)
  let fromGen : GenBBVVert ℓ (2 * m) m wSize → BBVLVert ℓ m := fun y =>
    match y with
    | .inl k => .inl k
    | .inr (.inl c) => .inr (⟨c.1 / 2, by omega⟩, if c.1 % 2 = 0 then 0 else 1)
    | .inr (.inr ⟨i, w⟩) => .inr (i, ⟨w.1 + 2, by have := w.isLt; dsimp only [wSize] at this; omega⟩)
  let eqv : BBVLVert ℓ m ≃ GenBBVVert ℓ (2 * m) m wSize :=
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
  let Ggen : SimpleGraph (GenBBVVert ℓ (2 * m) m wSize) := (bbvLGraph ℓ m).map eqv.toEmbedding
  let iso : bbvLGraph ℓ m ≃g Ggen := SimpleGraph.Iso.map eqv (bbvLGraph ℓ m)
  have hgen : IsGenBBVGraph Ggen portU portV := by
    refine ⟨hℓ, by omega, hm, fun _ => by decide, fun i h => by
      have := congrArg Fin.val h; simp [portU, portV] at this, ?_, ?_, ?_⟩
    · intro i j a b hij hadj
      have hpre := iso.symm.map_rel_iff.mpr hadj
      change (bbvLGraph ℓ m).Adj (fromGen (.inr (.inr ⟨i, a⟩))) (fromGen (.inr (.inr ⟨j, b⟩))) at hpre
      simp only [fromGen, bbvLGraph, bbvLAdj, hij, ↓reduceIte] at hpre
      rcases hpre with ⟨h1 | h1, _⟩
      · have := congrArg Fin.val h1; simp at this
      · have := congrArg Fin.val h1; simp at this
    · intro i a x hadj
      have hpre := iso.symm.map_rel_iff.mpr hadj
      change (bbvLGraph ℓ m).Adj (fromGen (.inr (.inr ⟨i, a⟩))) (fromGen (.inr (.inl x))) at hpre
      simp only [fromGen, bbvLGraph, bbvLAdj] at hpre
      by_cases heq : i = ⟨x.1 / 2, by omega⟩
      · by_cases hmod : x.1 % 2 = 0
        · left; ext; simp [portU]; have := congrArg Fin.val heq; simp at this; omega
        · right; ext; simp [portV]; have := congrArg Fin.val heq; simp at this; omega
      · simp only [heq, ↓reduceIte] at hpre
        rcases hpre with ⟨h1 | h1, _⟩
        · have := congrArg Fin.val h1; simp at this
        · have := congrArg Fin.val h1; simp at this
    · intro i hp
      let eL : LocalGadgetVert (wSize i) ≃ Fin 8 :=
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
      let hisoL : localGadgetGraph Ggen portU portV i ≃g bbvGadgetL :=
        { toEquiv := eL
          map_rel_iff' := fun {x y} => by
            have hloc_from : ∀ z : LocalGadgetVert (wSize i),
                fromGen (localToGen (ℓ := ℓ) portU portV i z) = .inr (i, eL z) := by
              intro z
              rcases z with (b | w)
              · cases b
                · dsimp only [localToGen, fromGen, eL, portU]
                  simp only [Sum.inr.injEq, Prod.mk.injEq]
                  exact ⟨Fin.ext (by dsimp; omega), by simp [Nat.mul_mod_right]⟩
                · dsimp only [localToGen, fromGen, eL, portV]
                  simp only [Sum.inr.injEq, Prod.mk.injEq]
                  have hmod : (2 * i.1 + 1) % 2 = 1 := by omega
                  exact ⟨Fin.ext (by dsimp; omega), by simp [hmod]⟩
              · rfl
            cases x with
            | inl bx =>
              cases y with
              | inl by_ =>
                simp only [localGadgetGraph]
                cases bx <;> cases by_
                · exact iff_of_false (by change ¬bbvGadgetL.Adj 0 0; decide) id
                · exact iff_of_false (by change ¬bbvGadgetL.Adj 0 1; decide) id
                · exact iff_of_false (by change ¬bbvGadgetL.Adj 1 0; decide) id
                · exact iff_of_false (by change ¬bbvGadgetL.Adj 1 1; decide) id
              | inr wy =>
                change bbvGadgetL.Adj (eL (.inl bx)) (eL (.inr wy)) ↔ Ggen.Adj _ _
                rw [← iso.symm.map_rel_iff]
                change _ ↔ (bbvLGraph ℓ m).Adj (fromGen (localToGen portU portV i (.inl bx)))
                  (fromGen (localToGen portU portV i (.inr wy)))
                rw [hloc_from, hloc_from]
                simp only [bbvLGraph, bbvLAdj, ↓reduceIte]
                have hne0 : eL (.inr wy) ≠ 0 := fun h => by
                  have := congrArg Fin.val h; simp [eL] at this
                have hne1 : eL (.inr wy) ≠ 1 := fun h => by
                  have := congrArg Fin.val h; simp [eL] at this
                simp [hne0, hne1]
            | inr wx =>
              cases y with
              | inl by_ =>
                change bbvGadgetL.Adj (eL (.inr wx)) (eL (.inl by_)) ↔ Ggen.Adj _ _
                rw [← iso.symm.map_rel_iff]
                change _ ↔ (bbvLGraph ℓ m).Adj (fromGen (localToGen portU portV i (.inr wx)))
                  (fromGen (localToGen portU portV i (.inl by_)))
                rw [hloc_from, hloc_from]
                simp only [bbvLGraph, bbvLAdj, ↓reduceIte]
                have hne0 : eL (.inr wx) ≠ 0 := fun h => by
                  have := congrArg Fin.val h; simp [eL] at this
                have hne1 : eL (.inr wx) ≠ 1 := fun h => by
                  have := congrArg Fin.val h; simp [eL] at this
                simp [hne0, hne1]
              | inr wy =>
                change bbvGadgetL.Adj (eL (.inr wx)) (eL (.inr wy)) ↔ Ggen.Adj _ _
                rw [← iso.symm.map_rel_iff]
                change _ ↔ (bbvLGraph ℓ m).Adj (fromGen (localToGen portU portV i (.inr wx)))
                  (fromGen (localToGen portU portV i (.inr wy)))
                rw [hloc_from, hloc_from]
                simp only [bbvLGraph, bbvLAdj, ↓reduceIte]
                have hne0 : eL (.inr wx) ≠ 0 := fun h => by
                  have := congrArg Fin.val h; simp [eL] at this
                have hne1 : eL (.inr wx) ≠ 1 := fun h => by
                  have := congrArg Fin.val h; simp [eL] at this
                simp [hne0, hne1] }
      rcases hp with ⟨p, hpH⟩
      let hmap : bbvGadgetL.Walk 0 1 := (p.map hisoL.toHom).copy rfl rfl
      have hmapH : hmap.IsHamiltonian := by
        dsimp only [hmap]
        rw [SimpleGraph.Walk.isHamiltonian_copy]
        exact hpH.map (f := hisoL.toHom) hisoL.bijective
      exact bbvGadgetL_no_ham_path ⟨hmap, hmapH⟩
  intro hH
  apply genBBV_not_isHamiltonian hgen
  intro hcard1
  have hcard1' : Fintype.card (BBVLVert ℓ m) ≠ 1 := by
    rw [Fintype.card_congr eqv]; exact hcard1
  obtain ⟨a, p, hp⟩ := hH hcard1'
  exact ⟨iso a, p.map iso.toHom, hp.map iso.bijective⟩

/-- Universal component-to-cut inequality on `bbvLGraph ℓ m`: for every separating set `S`,
`compAfterDelete (bbvLGraph ℓ m) S ≤ 2 * m + 1` AND
`ℓ + 2 * (compAfterDelete (bbvLGraph ℓ m) S - 1) ≤ S.card`. -/
theorem bbvLGraph_separating_cut_bounds {ℓ m : ℕ} (_hℓ : 1 ≤ ℓ) (_hm : 1 ≤ m)
    (S : Finset (BBVLVert ℓ m)) (hS : IsSeparatingSet (bbvLGraph ℓ m) S) :
    compAfterDelete (bbvLGraph ℓ m) S ≤ 2 * m + 1 ∧
    ℓ + 2 * (compAfterDelete (bbvLGraph ℓ m) S - 1) ≤ S.card := by
  classical
  let G := bbvLGraph ℓ m
  let H := G.induce (S : Set (BBVLVert ℓ m))ᶜ
  have hapex_sub : ∀ k : Fin ℓ, (.inl k : BBVLVert ℓ m) ∈ S := by
    intro k
    by_contra hkS
    have hconn : H.Connected := by
      have : Nonempty ↑(S : Set (BBVLVert ℓ m))ᶜ := ⟨⟨.inl k, hkS⟩⟩
      refine ⟨fun x y => ?_⟩
      have hxk : H.Reachable x ⟨.inl k, hkS⟩ := by
        by_cases hx : x.1 = .inl k
        · exact (Subtype.ext hx : x = ⟨.inl k, hkS⟩) ▸ SimpleGraph.Reachable.refl _
        · refine SimpleGraph.Adj.reachable ?_
          change (bbvLGraph ℓ m).Adj x.1 (.inl k)
          cases hx1 : x.1 with
          | inl k' =>
            change k' ≠ k
            intro h; exact hx (by rw [hx1, h])
          | inr _ => trivial
      have hyk : H.Reachable y ⟨.inl k, hkS⟩ := by
        by_cases hy : y.1 = .inl k
        · exact (Subtype.ext hy : y = ⟨.inl k, hkS⟩) ▸ SimpleGraph.Reachable.refl _
        · refine SimpleGraph.Adj.reachable ?_
          change (bbvLGraph ℓ m).Adj y.1 (.inl k)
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
  let Sloc (i : Fin m) : Finset (Fin 8) := Finset.univ.filter (fun v : Fin 8 => (.inr (i, v) : BBVLVert ℓ m) ∈ S)
  have hScard_eq : S.card = ℓ + ∑ i : Fin m, (Sloc i).card := by
    have h1 : S = (Finset.univ.image (Sum.inl : Fin ℓ → BBVLVert ℓ m)) ∪
        Finset.univ.biUnion (fun i : Fin m => (Sloc i).image (fun v => (.inr (i, v) : BBVLVert ℓ m))) := by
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
  let Hi (i : Fin m) := bbvGadgetL.induce (Sloc i : Set (Fin 8))ᶜ
  let goodC (i : Fin m) : Finset (Hi i).ConnectedComponent :=
    Finset.univ.filter (fun comp => ∀ x : ↑(Sloc i : Set (Fin 8))ᶜ, x ∈ comp → x.1 ≠ 0 ∧ x.1 ≠ 1)
  have hgoodC_card : ∀ i : Fin m, (goodC i).card = omegaPrime bbvGadgetL 0 1 (Sloc i) := by
    intro i
    unfold omegaPrime; rw [Nat.card_eq_fintype_card]; symm
    convert Fintype.card_ofFinset
      (p := {comp : (Hi i).ConnectedComponent |
        ∀ x : ↑(Sloc i : Set (Fin 8))ᶜ, x ∈ comp → x.1 ≠ 0 ∧ x.1 ≠ 1})
      (goodC i) (by intro comp; simp [goodC])
  let connVerts : Finset ↑(S : Set (BBVLVert ℓ m))ᶜ :=
    Finset.univ.filter (fun x => match x.1 with | .inr (_, v) => v = 0 ∨ v = 1 | _ => False)
  let repComp (i : Fin m) (comp : (Hi i).ConnectedComponent) : ↑(S : Set (BBVLVert ℓ m))ᶜ :=
    let v := comp.nonempty_supp.some
    ⟨.inr (i, v.1), fun hS => v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)⟩
  let T_int : Finset ↑(S : Set (BBVLVert ℓ m))ᶜ :=
    Finset.univ.biUnion (fun i : Fin m => (goodC i).image (repComp i))
  let T : Finset ↑(S : Set (BBVLVert ℓ m))ᶜ :=
    if hconn : connVerts.Nonempty then insert hconn.choose T_int else T_int
  have hT_card : T.card ≤ (∑ i : Fin m, omegaPrime bbvGadgetL 0 1 (Sloc i)) + 1 := by
    have hTint_le : T_int.card ≤ ∑ i : Fin m, omegaPrime bbvGadgetL 0 1 (Sloc i) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← hgoodC_card i]
      exact Finset.card_image_le
    dsimp only [T]
    split_ifs with hconn
    · exact (Finset.card_insert_le _ _).trans (by omega)
    · omega
  have hT_cover : ∀ x : ↑(S : Set (BBVLVert ℓ m))ᶜ, ∃ t ∈ T, H.Reachable x t := by
    intro x
    rcases hx : x.1 with k | ⟨i, v⟩
    · exact absurd (hx ▸ hapex_sub k) x.2
    · have hv_not : v ∉ Sloc i := fun hvS => x.2 (hx ▸ (Finset.mem_filter.mp hvS).2)
      let comp := (Hi i).connectedComponentMk ⟨v, hv_not⟩
      have hlift_reach : ∀ a b : ↑(Sloc i : Set (Fin 8))ᶜ, (Hi i).Reachable a b →
          H.Reachable
            ⟨.inr (i, a.1), fun hS => a.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)⟩
            ⟨.inr (i, b.1), fun hS => b.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)⟩ := by
        intro a b ⟨w⟩
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hadj _ ih =>
          refine (SimpleGraph.Adj.reachable ?_).trans ih
          change (bbvLGraph ℓ m).Adj (.inr (i, _)) (.inr (i, _))
          simp only [bbvLGraph, bbvLAdj, ↓reduceIte]
          exact Or.inl hadj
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
        let uH : ↑(S : Set (BBVLVert ℓ m))ᶜ :=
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
              change (bbvLGraph ℓ m).Adj (.inr (i, u.1)) hconn_ne.choose.1
              rw [hch]
              dsimp only [bbvLGraph, bbvLAdj]
              split_ifs with hij
              · subst hij
                have huw : u.1 ≠ w := fun h => heq (Subtype.ext (by simp [uH, hch, h]))
                rcases hu01' with h1 | h1 <;> rcases hc_mem with h2 | h2
                · exact absurd (h1.trans h2.symm) huw
                · exact Or.inr (Or.inl ⟨h1, h2⟩)
                · exact Or.inr (Or.inr ⟨h1, h2⟩)
                · exact absurd (h1.trans h2.symm) huw
              · exact ⟨hu01', hc_mem⟩
        exact hreach1.trans hreach2
  have hcomp_le : compAfterDelete G S ≤ (∑ i : Fin m, omegaPrime bbvGadgetL 0 1 (Sloc i)) + 1 := by
    unfold compAfterDelete
    exact (numComponents_le_card_of_cover T hT_cover).trans hT_card
  have hsum_ω_le : ∑ i : Fin m, omegaPrime bbvGadgetL 0 1 (Sloc i) ≤ 2 * m := by
    calc ∑ i : Fin m, omegaPrime bbvGadgetL 0 1 (Sloc i)
        ≤ ∑ _i : Fin m, 2 := Finset.sum_le_sum fun i _ => (bbvGadgetL_cut_profile (Sloc i)).1
      _ = 2 * m := by simp [mul_comm]
  have hsum_2ω_le : 2 * (∑ i : Fin m, omegaPrime bbvGadgetL 0 1 (Sloc i)) ≤
      ∑ i : Fin m, (Sloc i).card := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (bbvGadgetL_cut_profile (Sloc i)).2
  dsimp only [G] at hcomp_le
  omega

/-- Toughness lower bound for `bbvLGraph 1 m`: `3/2`-tough (`τ ≥ 3/2`) for every `m ≥ 1`. -/
theorem bbvLGraph_isTough_ell1 {m : ℕ} (hm : 1 ≤ m) : IsTough (bbvLGraph 1 m) (3 / 2) := by
  intro S hS
  have ⟨_, h2⟩ := bbvLGraph_separating_cut_bounds (by decide) hm S hS
  have hc2 : 2 ≤ compAfterDelete (bbvLGraph 1 m) S := hS
  have hnat : 3 * compAfterDelete (bbvLGraph 1 m) S ≤ 2 * S.card := by omega
  have hq : (3 : ℚ) * (compAfterDelete (bbvLGraph 1 m) S : ℚ) ≤ 2 * (S.card : ℚ) := by
    exact_mod_cast hnat
  linarith

/-- Toughness lower bound for `bbvLGraph 2 m`: `2`-tough (`τ ≥ 2`) for every `m ≥ 1`. -/
theorem bbvLGraph_isTough_ell2 {m : ℕ} (hm : 1 ≤ m) : IsTough (bbvLGraph 2 m) 2 := by
  intro S hS
  have ⟨_, h2⟩ := bbvLGraph_separating_cut_bounds (by decide) hm S hS
  have hc2 : 2 ≤ compAfterDelete (bbvLGraph 2 m) S := hS
  have hnat : 2 * compAfterDelete (bbvLGraph 2 m) S ≤ S.card := by omega
  exact_mod_cast hnat

/-- Toughness lower bound for `bbvLGraph ℓ m` (`ℓ ≥ 3, m ≥ 1`): `(ℓ + 4 * m) / (2 * m + 1)`-tough (`τ ≥ (ℓ + 4 * m) / (2 * m + 1)`). -/
theorem bbvLGraph_isTough_ell_ge3 {ℓ m : ℕ} (hℓ : 3 ≤ ℓ) (hm : 1 ≤ m) :
    IsTough (bbvLGraph ℓ m) (((ℓ + 4 * m : ℕ) : ℚ) / ((2 * m + 1 : ℕ) : ℚ)) := by
  intro S hS
  have ⟨h1, h2⟩ := bbvLGraph_separating_cut_bounds (by omega) hm S hS
  have hc2 : 2 ≤ compAfterDelete (bbvLGraph ℓ m) S := hS
  have hden_pos : (0 : ℚ) < ((2 * m + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 2 * m + 1)
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  have h1q : (compAfterDelete (bbvLGraph ℓ m) S : ℚ) ≤ 2 * (m : ℚ) + 1 := by exact_mod_cast h1
  have h2q : (ℓ : ℚ) + 2 * ((compAfterDelete (bbvLGraph ℓ m) S : ℚ) - 1) ≤ (S.card : ℚ) := by
    have hcast : ((ℓ + 2 * (compAfterDelete (bbvLGraph ℓ m) S - 1) : ℕ) : ℚ) ≤ (S.card : ℚ) := by
      exact_mod_cast h2
    push_cast [Nat.cast_sub (by omega : 1 ≤ compAfterDelete (bbvLGraph ℓ m) S)] at hcast
    exact hcast
  have hℓq : (3 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓ
  push_cast
  nlinarith

/-- **Theorem 2.4 Constructive Attainment (`25, 42, 59`)**:
`bbvLGraph 1 3` (`n = 25, τ ≥ 3/2`), `bbvLGraph 2 5` (`n = 42, τ ≥ 2`), and
`bbvLGraph 3 7` (`n = 59, τ ≥ 31/15 > 2`) are non-Hamiltonian and attain the exact
unconditional minimum orders of Theorem 2.4. -/
theorem bbvLGraph_attainment_25_42_59 :
    (Fintype.card (BBVLVert 1 3) = 25 ∧ ¬(bbvLGraph 1 3).IsHamiltonian ∧
      IsTough (bbvLGraph 1 3) (3 / 2)) ∧
    (Fintype.card (BBVLVert 2 5) = 42 ∧ ¬(bbvLGraph 2 5).IsHamiltonian ∧
      IsTough (bbvLGraph 2 5) 2) ∧
    (Fintype.card (BBVLVert 3 7) = 59 ∧ ¬(bbvLGraph 3 7).IsHamiltonian ∧
      IsTough (bbvLGraph 3 7) (31 / 15) ∧ (2 : ℚ) < 31 / 15) := by
  refine ⟨⟨by rw [card_bbvLVert], bbvLGraph_not_isHamiltonian (by decide) (by decide),
            bbvLGraph_isTough_ell1 (by decide)⟩,
          ⟨by rw [card_bbvLVert], bbvLGraph_not_isHamiltonian (by decide) (by decide),
            bbvLGraph_isTough_ell2 (by decide)⟩,
          ⟨by rw [card_bbvLVert], bbvLGraph_not_isHamiltonian (by decide) (by decide), ?_, by norm_num⟩⟩
  have h := bbvLGraph_isTough_ell_ge3 (ℓ := 3) (m := 7) (by decide) (by decide)
  norm_num at h
  exact h

end BBVLAttainment

/-! ## Adjacency of the host tree of `H(ℓ, a, b)` (`prop:hybrid`)

Placed at the end of this module so that its compiled auxiliary terms carry the same
names as in `Challenge.lean`, which the Comparator checks constant by constant. -/

section HybridHostAdjacency

/-- Host tree vertex type for the `(2a + b)`-leaf tree representation of `H(ℓ, a, b)`:
- `inl ()`: center bag `K ∪ all ports`
- `inr (inl (i, 0))`: `K ∪ {0, 1, 2, 4}` (attached to center)
- `inr (inl (i, 1))`: `K ∪ {1, 2, 5}` (leaf, attached to `(i, 0)`)
- `inr (inl (i, 2))`: `K ∪ {1, 4, 6}` (attached to `(i, 0)`)
- `inr (inl (i, 3))`: `K ∪ {3, 4, 6}` (leaf, attached to `(i, 2)`)
- `inr (inr j)`: `K ∪ {p_j, i_j}` (leaf, attached to center). -/
abbrev HybridTreeVert (a b : ℕ) := Unit ⊕ (Fin a × Fin 4) ⊕ Fin b

def hybridTreeAdj {a b : ℕ} : HybridTreeVert a b → HybridTreeVert a b → Prop
  | .inl _, .inr (.inl (_, t)) => t = 0
  | .inr (.inl (_, t)), .inl _ => t = 0
  | .inl _, .inr (.inr _) => True
  | .inr (.inr _), .inl _ => True
  | .inr (.inl (i₁, t₁)), .inr (.inl (i₂, t₂)) =>
      i₁ = i₂ ∧ ((t₁ = 0 ∧ t₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 0) ∨
        (t₁ = 0 ∧ t₂ = 2) ∨ (t₁ = 2 ∧ t₂ = 0) ∨ (t₁ = 2 ∧ t₂ = 3) ∨ (t₁ = 3 ∧ t₂ = 2))
  | _, _ => False

end HybridHostAdjacency

end ChvatalToughness
