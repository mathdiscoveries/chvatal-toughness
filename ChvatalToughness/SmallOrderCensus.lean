/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import ChvatalToughness.ChordalLeafage
public import ChvatalToughness.PaperDraft1

import Mathlib.Tactic
import ChvatalToughness.ChordalExamples

/-!
# Menger's Theorem, Unconditional Chvátal–Erdős (1972), and Small-Order Toughness Census (`n = 3..11`)

Formalizes in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard 3 axioms only):
1. **Menger's Vertex Theorem (`menger_vertex_theorem`)**: Proved unconditionally via Göring's (2000)
   short induction on `|E(G)|`.
2. **Dirac's Fan Lemma (`fan_lemma`)**: Derived directly from Menger's theorem in `G - {x}`.
3. **Unconditional Chvátal–Erdős Theorem (1972) (`chvatal_erdos_hamiltonian`)**: Every finite
   `k`-connected graph on `n ≥ 3` vertices with `α(G) ≤ k` is Hamiltonian; removes the external
   `hce` hypothesis from `BBVRigidity.chvatal_erdos_nonham_toughness_bound`.
4. **Unconditional Exact Upper Bounds for 7 of 9 orders (`n = 3, 4, 5, 6, 7, 8, 9`)**:
   - `n = 3, 4`: `τ(G) > 1/2 → Hamiltonian` (via unconditional Chvátal–Erdős);
   - `n = 5`: `τ(G) > 2/3 → Hamiltonian` (via unconditional Chvátal–Erdős);
   - `n = 6`: `τ(G) > 2/3 → Hamiltonian` (`1`-toughness gap + direct 6-cycle construction);
   - `n = 7, 8`: `τ(G) > 1 → Hamiltonian` (via unconditional Chvátal–Erdős);
   - `n = 9`: `τ(G) > 1 → Hamiltonian` (via `3`-Fan Lemma eliminating `|C| ∈ {4, 5}` plus
     elementary longest-cycle analysis eliminating `|C| ∈ {6, 7, 8}`).
5. **Exact Non-Hamiltonian Witnesses for ALL `n = 3..11` (and uniform `τ = 1` family for all
   `n ≥ 7`)** + **Structural Reduction for `n = 10, 11`** (`κ ≥ 3`, `δ ≥ 3`, `4 ≤ α ≤ (n-1)/2`,
   `τ ≤ 3/2`), isolating ONLY the exhaustive `n = 10, 11` upper bounds (`11.7M`/`577M` graphs)
   as external compute certificates.
-/

@[expose] public section

namespace ChvatalToughness

open Finset

/-! ## Section 1: Göring's (2000) Proof of Menger's Vertex Theorem & Fan Lemma -/

section MengerAndFan

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `S` separates vertex set `A` from vertex set `B` in `G` if every `A`–`B` walk meets `S`. -/
def IsABSeparator (G : SimpleGraph V) (A B S : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ (p : G.Walk a b), ∃ x ∈ p.support, x ∈ S

/-- A family of `k` pairwise vertex-disjoint simple `A`–`B` paths in `G` (represented as lists). -/
def HasKDisjointABPaths (G : SimpleGraph V) (A B : Finset V) (k : ℕ) : Prop :=
  ∃ (P : Fin k → List V) (hne : ∀ i, P i ≠ []),
    (∀ i, (P i).Nodup) ∧
    (∀ i, (P i).IsChain G.Adj) ∧
    (∀ i, (P i).head (hne i) ∈ A) ∧
    (∀ i, (P i).getLast (hne i) ∈ B) ∧
    (∀ i j : Fin k, i ≠ j → ∀ x ∈ P i, x ∉ P j)

/-- Helper: truncate a nonempty list `L` at its first element in `C` (`∃ x ∈ L, x ∈ C`). -/
theorem list_take_first_mem {α : Type*} [DecidableEq α] {L : List α} (hne : L ≠ [])
    {C : Finset α} (hex : ∃ x ∈ L, x ∈ C) :
    ∃ (L' : List α) (hne' : L' ≠ []),
      L'.head hne' = L.head hne ∧
      L'.getLast hne' ∈ C ∧
      (∀ x ∈ L', x ∈ L) ∧
      (L.Nodup → L'.Nodup) ∧
      (∀ R : α → α → Prop, L.IsChain R → L'.IsChain R) ∧
      (∀ x ∈ L', x ∈ C → x = L'.getLast hne') := by
  classical
  have hex_i : ∃ n : ℕ, ∃ hn : n < L.length, L[n] ∈ C := by
    obtain ⟨x, hxL, hxC⟩ := hex
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hxL
    exact ⟨n, hn, hxC⟩
  let k := Nat.find hex_i
  obtain ⟨hk_lt, hk_C⟩ := Nat.find_spec hex_i
  let L' := L.take (k + 1)
  have hL'_len : L'.length = k + 1 := by simp [L']; omega
  have hne' : L' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast : L'.getLast hne' = L[k] := by
    rw [List.getLast_eq_getElem]
    simp only [L', hL'_len, Nat.add_sub_cancel, List.getElem_take]
  refine ⟨L', hne', ?_, hlast.symm ▸ hk_C, fun x hx => List.mem_of_mem_take hx,
    fun hnd => hnd.take, fun R hch => ?_, fun x hx hxC => ?_⟩
  · rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
    simp [L']
  · have hsp : L' ++ L.drop (k + 1) = L := List.take_append_drop (k + 1) L
    rw [← hsp] at hch
    exact (List.isChain_append.mp hch).1
  · obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
    have hik : i ≤ k := by rw [hL'_len] at hi; omega
    have hLi : L[i]'(by omega) = x := by
      have : L'[i] = L[i]'(by omega) := List.getElem_take
      exact this.symm.trans hix
    have hkle : k ≤ i := Nat.find_min' hex_i ⟨by omega, hLi.symm ▸ hxC⟩
    have hieq : i = k := by omega
    have hidx : L[i]'(by omega) = L[k] := by subst hieq; rfl
    exact hLi.symm.trans (hidx.trans hlast.symm)

/-- Helper: truncate a nonempty list `L` at its LAST element in `C` (`∃ x ∈ L, x ∈ C`). -/
theorem list_drop_last_mem {α : Type*} [DecidableEq α] {L : List α} (hne : L ≠ [])
    {C : Finset α} (hex : ∃ x ∈ L, x ∈ C) :
    ∃ (L' : List α) (hne' : L' ≠ []),
      L'.head hne' ∈ C ∧
      L'.getLast hne' = L.getLast hne ∧
      (∀ x ∈ L', x ∈ L) ∧
      (L.Nodup → L'.Nodup) ∧
      (∀ R : α → α → Prop, (∀ a b, R a b → R b a) → L.IsChain R → L'.IsChain R) ∧
      (∀ x ∈ L', x ∈ C → x = L'.head hne') := by
  have hrev_ne : L.reverse ≠ [] := by simp [hne]
  have hrev_ex : ∃ x ∈ L.reverse, x ∈ C := by
    obtain ⟨x, hxL, hxC⟩ := hex; exact ⟨x, List.mem_reverse.mpr hxL, hxC⟩
  obtain ⟨R, hRne, hRhead, hRlast, hRsub, hRnd, hRch, hRuniq⟩ := list_take_first_mem hrev_ne hrev_ex
  refine ⟨R.reverse, by simp [hRne], by rwa [List.head_reverse], ?_,
    fun x hx => List.mem_reverse.mp (hRsub x (List.mem_reverse.mp hx)),
    fun hnd => List.nodup_reverse.mpr (hRnd (List.nodup_reverse.mpr hnd)),
    fun Rel hsym hch => ?_, fun x hx hxC => ?_⟩
  · rw [List.getLast_reverse, hRhead, List.head_reverse]
  · rw [List.isChain_reverse]
    have hch' : L.reverse.IsChain Rel := (List.isChain_reverse.mpr (hch.imp fun _ _ h => hsym _ _ h))
    exact (hRch Rel hch').imp fun _ _ h => hsym _ _ h
  · rw [List.head_reverse]
    exact hRuniq x (List.mem_reverse.mp hx) hxC

/-- Helper: the support of any graph walk is an adjacency chain. -/
private theorem walk_isChain_support {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.IsChain G.Adj := by
  induction p with
  | nil => exact List.isChain_singleton _
  | cons h q ih =>
    cases q with
    | nil => exact List.isChain_cons_cons.mpr ⟨h, List.isChain_singleton _⟩
    | cons _ _ => exact List.isChain_cons_cons.mpr ⟨h, ih⟩

/-- Helper: any chain `L : List V` in `G` between `a = L.head` and `b = L.getLast` gives a walk
whose support is `L` (wrapper around `listToWalk`). -/
theorem walk_of_chain_list {G : SimpleGraph V} {L : List V} (hne : L ≠ []) (hch : L.IsChain G.Adj) :
    ∃ p : G.Walk (L.head hne) (L.getLast hne), p.support = L :=
  let ⟨p, hp⟩ := listToWalk L hne hch; ⟨p, hp⟩

/-- Helper: if `L` is a `Nodup` chain in `G` and `w ∈ L`, then taking the prefix up to `w`
yields a walk in `G` from `L.head` to `w` whose support is a subset of `L`, and if `L.getLast`
lies in that prefix then `w = L.getLast`. -/
private theorem prefix_walk_of_chain {G : SimpleGraph V} {L : List V} (hne : L ≠ [])
    (hnd : L.Nodup) (hch : L.IsChain G.Adj) {w : V} (hw : w ∈ L) :
    ∃ p : G.Walk (L.head hne) w,
      (∀ x ∈ p.support, x ∈ L) ∧ (L.getLast hne ∈ p.support → w = L.getLast hne) := by
  obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem hw
  let L' := L.take (k + 1)
  have hlen : L'.length = k + 1 := by simp [L']; omega
  have hne' : L' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hhd' : L'.head hne' = L.head hne := by
    rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [L']
  have hlt' : L'.getLast hne' = w := by
    rw [List.getLast_eq_getElem]; simp only [L', hlen, Nat.add_sub_cancel, List.getElem_take]; exact hkw
  have hch' : L'.IsChain G.Adj := by
    have hsp : L' ++ L.drop (k + 1) = L := List.take_append_drop (k + 1) L
    rw [← hsp] at hch; exact (List.isChain_append.mp hch).1
  obtain ⟨p0, hp0⟩ := walk_of_chain_list hne' hch'
  refine ⟨p0.copy hhd' hlt', fun x hx => ?_, fun hlast => ?_⟩
  · rw [SimpleGraph.Walk.support_copy, hp0] at hx
    exact List.mem_of_mem_take hx
  · rw [SimpleGraph.Walk.support_copy, hp0] at hlast
    obtain ⟨i, hi, hil⟩ := List.getElem_of_mem hlast
    have hi_le : i ≤ k := by rw [hlen] at hi; omega
    have hLi : L[i]'(by omega) = L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) := by
      have h1 : L'[i] = L[i]'(by omega) := List.getElem_take
      rw [← h1, hil, List.getLast_eq_getElem]
    have hieq := nodup_getElem_eq hnd (by omega) (by omega) hLi
    have hkeq : k = L.length - 1 := by omega
    rw [List.getLast_eq_getElem, ← hkw]; congr 1

/-- Helper: symmetric suffix walk from `w ∈ L` to `L.getLast hne`. -/
private theorem suffix_walk_of_chain {G : SimpleGraph V} {L : List V} (hne : L ≠ [])
    (hnd : L.Nodup) (hch : L.IsChain G.Adj) {w : V} (hw : w ∈ L) :
    ∃ p : G.Walk w (L.getLast hne),
      (∀ x ∈ p.support, x ∈ L) ∧ (L.head hne ∈ p.support → w = L.head hne) := by
  have hrev_ne : L.reverse ≠ [] := by simp [hne]
  have hrev_nd : L.reverse.Nodup := List.nodup_reverse.mpr hnd
  have hrev_ch : L.reverse.IsChain G.Adj := List.isChain_reverse.mpr (hch.imp fun _ _ h => h.symm)
  obtain ⟨p, hsub, hlast⟩ := prefix_walk_of_chain hrev_ne hrev_nd hrev_ch (List.mem_reverse.mpr hw)
  have hhd_rev : L.reverse.head hrev_ne = L.getLast hne := List.head_reverse hrev_ne
  have hlt_rev : L.reverse.getLast hrev_ne = L.head hne := List.getLast_reverse hrev_ne
  refine ⟨p.reverse.copy rfl hhd_rev, fun x hx => ?_, fun hhd => ?_⟩
  · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
    exact List.mem_reverse.mp (hsub x hx)
  · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hhd
    have := hlast (hlt_rev.symm ▸ hhd)
    rwa [hlt_rev] at this

/-- **Menger's Vertex Theorem (`menger_vertex_theorem`, Göring 2000 short proof)**:
For any finite simple graph `G` and vertex sets `A, B ⊆ V(G)`, if every `A`–`B` separator `S`
has `k ≤ S.card`, then there exist `k` pairwise vertex-disjoint `A`–`B` paths in `G`. -/
theorem menger_vertex_theorem (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (k : ℕ)
    (hsep : ∀ S : Finset V, IsABSeparator G A B S → k ≤ S.card) :
    HasKDisjointABPaths G A B k := by
  classical
  suffices hind : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = m →
      ∀ (A₀ B₀ : Finset V), (∀ S : Finset V, IsABSeparator H A₀ B₀ S → k ≤ S.card) →
      HasKDisjointABPaths H A₀ B₀ k from
    hind G.edgeFinset.card G rfl A B hsep
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro H _ hcardE A₀ B₀ hsepH
    by_cases hm0 : m = 0
    · -- Base case `E(H) = ∅`: `A₀ ∩ B₀` is an `A₀`–`B₀` separator!
      have hsepAB : IsABSeparator H A₀ B₀ (A₀ ∩ B₀) := by
        intro a ha b hb p
        cases p with
        | nil => exact ⟨a, by simp, Finset.mem_inter.mpr ⟨ha, hb⟩⟩
        | cons hadj _ =>
          have hpos : 0 < H.edgeFinset.card :=
            Finset.card_pos.mpr ⟨s(_, _), SimpleGraph.mem_edgeFinset.mpr hadj⟩
          omega
      have hk_le : k ≤ (A₀ ∩ B₀).card := hsepH (A₀ ∩ B₀) hsepAB
      let e := (Fintype.equivFin {x : V // x ∈ A₀ ∩ B₀}).symm
      have hcard_coe : Fintype.card {x : V // x ∈ A₀ ∩ B₀} = (A₀ ∩ B₀).card := Fintype.card_coe _
      let P : Fin k → List V := fun i => [(e ⟨i.val, by omega⟩).1]
      refine ⟨P, fun _ => by simp [P], fun _ => List.nodup_singleton _, fun _ => List.isChain_singleton _,
        fun i => by simp [P, (Finset.mem_inter.mp (e ⟨i.val, by omega⟩).2).1],
        fun i => by simp [P, (Finset.mem_inter.mp (e ⟨i.val, by omega⟩).2).2],
        fun i j hij x hxi hxj => ?_⟩
      simp only [P, List.mem_singleton] at hxi hxj
      have hsub := e.injective (Subtype.ext (hxi.symm.trans hxj))
      have hval : i.val = j.val :=
        congrArg (Fin.val : Fin (Fintype.card {x : V // x ∈ A₀ ∩ B₀}) → ℕ) hsub
      exact hij (Fin.ext hval)
    · -- Inductive step `m > 0`: delete an edge `e₀ = s(u, v) ∈ H.edgeFinset`.
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < H.edgeFinset.card)
      have he₀_set : e₀ ∈ H.edgeSet := SimpleGraph.mem_edgeFinset.mp he₀
      induction e₀ using Sym2.ind with
      | _ u v =>
        have huv : H.Adj u v := he₀_set
        have huv_ne : u ≠ v := H.ne_of_adj huv
        let H' := H.deleteEdges ({s(u, v)} : Set (Sym2 V))
        have hH'_le : H' ≤ H := SimpleGraph.deleteEdges_le _
        have hH'_edges : H'.edgeFinset = H.edgeFinset.erase s(u, v) := by
          ext e; simp only [H', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
            Set.mem_diff, Set.mem_singleton_iff, Finset.mem_erase, and_comm]
        have hH'_card : H'.edgeFinset.card = m - 1 := by
          rw [hH'_edges, Finset.card_erase_of_mem he₀, hcardE]
        -- Case 1: every `A₀`–`B₀` separator in `H'` still has size `≥ k` → apply IH directly!
        by_cases hall : ∀ S : Finset V, IsABSeparator H' A₀ B₀ S → k ≤ S.card
        · obtain ⟨P, hne, hnd, hch, hhd, hlt, hdisj⟩ := ih (m - 1) (by omega) H' hH'_card A₀ B₀ hall
          exact ⟨P, hne, hnd, fun i => (hch i).imp fun _ _ h => hH'_le h, hhd, hlt, hdisj⟩
        · -- Case 2: some `X` separates `A₀` from `B₀` in `H'` with `|X| < k`!
          push Not at hall
          obtain ⟨X, hXsep, hXlt⟩ := hall
          have hwalk_uses_uv : ∀ {a b : V} (p : H.Walk a b),
              (∀ x ∈ p.support, x ∉ X) → a ∈ A₀ → b ∈ B₀ → s(u, v) ∈ p.edges := by
            intro a b p hav ha hb
            by_contra hnot
            let hp' : H'.Walk a b := p.transfer H' fun e he => by
              rw [SimpleGraph.edgeSet_deleteEdges]
              exact ⟨p.edges_subset_edgeSet he, fun heq => hnot (heq ▸ he)⟩
            obtain ⟨x, hx, hxX⟩ := hXsep a ha b hb hp'
            rw [SimpleGraph.Walk.support_transfer] at hx
            exact hav x hx hxX
          have hsep_Xu : IsABSeparator H A₀ B₀ (insert u X) := by
            intro a ha b hb p
            by_cases hx : ∃ x ∈ p.support, x ∈ X
            · obtain ⟨x, hxp, hxX⟩ := hx; exact ⟨x, hxp, Finset.mem_insert_of_mem hxX⟩
            · push Not at hx
              have he := hwalk_uses_uv p hx ha hb
              exact ⟨u, SimpleGraph.Walk.fst_mem_support_of_mem_edges p he,
                Finset.mem_insert_self u X⟩
          have hsep_Xv : IsABSeparator H A₀ B₀ (insert v X) := by
            intro a ha b hb p
            by_cases hx : ∃ x ∈ p.support, x ∈ X
            · obtain ⟨x, hxp, hxX⟩ := hx; exact ⟨x, hxp, Finset.mem_insert_of_mem hxX⟩
            · push Not at hx
              have he := hwalk_uses_uv p hx ha hb
              exact ⟨v, SimpleGraph.Walk.snd_mem_support_of_mem_edges p he,
                Finset.mem_insert_self v X⟩
          have huX : u ∉ X := fun h => by
            have := hsepH (insert u X) hsep_Xu; rw [Finset.insert_eq_of_mem h] at this; omega
          have hvX : v ∉ X := fun h => by
            have := hsepH (insert v X) hsep_Xv; rw [Finset.insert_eq_of_mem h] at this; omega
          have hXcard : X.card = k - 1 := by
            have := hsepH (insert u X) hsep_Xu
            rw [Finset.card_insert_of_notMem huX] at this; omega
          have hk_pos : 1 ≤ k := by omega
          let C : Finset V := insert u (insert v X)
          have hC_card : C.card = k + 1 := by
            have hu_not : u ∉ insert v X := by simp [huv_ne, huX]
            rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hvX, hXcard]; omega
          -- Claim A: Every `A₀`–`C` separator `S` in `H'` is an `A₀`–`B₀` separator in `H`.
          have hsep_AC : ∀ S : Finset V, IsABSeparator H' A₀ C S → k ≤ S.card := by
            intro S hS
            apply hsepH S
            intro a ha b hb p
            let q : H.Walk a b := p.toPath.1
            have hq_nd : q.support.Nodup := p.toPath.2.support_nodup
            have hq_sub : ∀ x ∈ q.support, x ∈ p.support := fun x hx => p.support_toPath_subset_support hx
            by_cases huse : s(u, v) ∈ q.edges
            · have hex_uv : ∃ x ∈ q.support, x ∈ ({u, v} : Finset V) :=
                ⟨u, SimpleGraph.Walk.fst_mem_support_of_mem_edges q huse, by simp⟩
              obtain ⟨L', hne', hhd', hlt', hsub', hnd', hch', hfirst'⟩ :=
                list_take_first_mem (SimpleGraph.Walk.support_ne_nil q) hex_uv
              have hL'_nd : L'.Nodup := hnd' hq_nd
              have hL'_chain : L'.IsChain H'.Adj := by
                have hHch : L'.IsChain H.Adj := hch' H.Adj (walk_isChain_support q)
                refine List.isChain_iff_getElem.mpr fun i hi => ?_
                have hadjH := List.isChain_iff_getElem.mp hHch i hi
                refine (SimpleGraph.deleteEdges_adj ..).mpr ⟨hadjH, fun heq => ?_⟩
                rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
                have hi_lt : i < L'.length := by omega
                have hmem_iC : L'[i] ∈ ({u, v} : Finset V) := by
                  rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
                have hlast_i : L'[i] = L'[L'.length - 1]'(by omega) := by
                  rw [← List.getLast_eq_getElem]; exact hfirst' L'[i] (List.getElem_mem hi_lt) hmem_iC
                have := nodup_getElem_eq hL'_nd hi_lt (by omega) hlast_i
                omega
              obtain ⟨w, hw_supp⟩ := walk_of_chain_list hne' hL'_chain
              have hhead_a : L'.head hne' = a := hhd'.trans (SimpleGraph.Walk.head_support q)
              have hlast_C : L'.getLast hne' ∈ C := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hlt'
                rcases hlt' with h | h <;> simp [C, h]
              obtain ⟨y, hy, hyS⟩ := hS _ (hhead_a.symm ▸ ha) _ hlast_C w
              rw [hw_supp] at hy
              exact ⟨y, hq_sub y (hsub' y hy), hyS⟩
            · let hq' : H'.Walk a b := q.transfer H' fun e he => by
                rw [SimpleGraph.edgeSet_deleteEdges]
                exact ⟨q.edges_subset_edgeSet he, fun heq => huse (heq ▸ he)⟩
              obtain ⟨x, hx, hxX⟩ := hXsep a ha b hb hq'
              obtain ⟨y, hy, hyS⟩ := hS a ha x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxX))
                (hq'.takeUntil x hx)
              have hy_q : y ∈ q.support := by
                have := SimpleGraph.Walk.support_takeUntil_subset_support hq' hx hy
                rwa [SimpleGraph.Walk.support_transfer] at this
              exact ⟨y, hq_sub y hy_q, hyS⟩
          -- Claim B: Every `C`–`B₀` separator `S` in `H'` is an `A₀`–`B₀` separator in `H`.
          have hsep_CB : ∀ S : Finset V, IsABSeparator H' C B₀ S → k ≤ S.card := by
            intro S hS
            apply hsepH S
            intro a ha b hb p
            let q : H.Walk a b := p.toPath.1
            have hq_nd : q.support.Nodup := p.toPath.2.support_nodup
            have hq_sub : ∀ x ∈ q.support, x ∈ p.support := fun x hx => p.support_toPath_subset_support hx
            by_cases huse : s(u, v) ∈ q.edges
            · have hex_uv : ∃ x ∈ q.support, x ∈ ({u, v} : Finset V) :=
                ⟨u, SimpleGraph.Walk.fst_mem_support_of_mem_edges q huse, by simp⟩
              obtain ⟨L', hne', hhd', hlt', hsub', hnd', hch', hlast'⟩ :=
                list_drop_last_mem (SimpleGraph.Walk.support_ne_nil q) hex_uv
              have hL'_nd : L'.Nodup := hnd' hq_nd
              have hL'_chain : L'.IsChain H'.Adj := by
                have hHch : L'.IsChain H.Adj :=
                  hch' H.Adj (fun _ _ h => h.symm) (walk_isChain_support q)
                refine List.isChain_iff_getElem.mpr fun i hi => ?_
                have hadjH := List.isChain_iff_getElem.mp hHch i hi
                refine (SimpleGraph.deleteEdges_adj ..).mpr ⟨hadjH, fun heq => ?_⟩
                rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
                have hmem_i1C : L'[i + 1] ∈ ({u, v} : Finset V) := by
                  rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2]
                have hhd_i1 : L'[i + 1] = L'[0]'(by omega) := by
                  rw [← List.head_eq_getElem_zero]; exact hlast' L'[i + 1] (List.getElem_mem hi) hmem_i1C
                have := nodup_getElem_eq hL'_nd hi (by omega) hhd_i1
                omega
              obtain ⟨w, hw_supp⟩ := walk_of_chain_list hne' hL'_chain
              have hlast_b : L'.getLast hne' = b := hlt'.trans (SimpleGraph.Walk.getLast_support q)
              have hhead_C : L'.head hne' ∈ C := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hhd'
                rcases hhd' with h | h <;> simp [C, h]
              obtain ⟨y, hy, hyS⟩ := hS _ hhead_C _ (hlast_b.symm ▸ hb) w
              rw [hw_supp] at hy
              exact ⟨y, hq_sub y (hsub' y hy), hyS⟩
            · let hq' : H'.Walk a b := q.transfer H' fun e he => by
                rw [SimpleGraph.edgeSet_deleteEdges]
                exact ⟨q.edges_subset_edgeSet he, fun heq => huse (heq ▸ he)⟩
              obtain ⟨x, hx, hxX⟩ := hXsep a ha b hb hq'
              obtain ⟨y, hy, hyS⟩ := hS x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxX)) b hb
                (hq'.dropUntil x hx)
              have hy_q : y ∈ q.support := by
                have := SimpleGraph.Walk.support_dropUntil_subset_support hq' hx hy
                rwa [SimpleGraph.Walk.support_transfer] at this
              exact ⟨y, hq_sub y hy_q, hyS⟩
          -- Apply IH to `(H', A₀, C)` and `(H', C, B₀)`.
          obtain ⟨P₀, hP₀_ne, hP₀_nd, hP₀_ch, hP₀_hd, hP₀_lt, hP₀_disj⟩ :=
            ih (m - 1) (by omega) H' hH'_card A₀ C hsep_AC
          obtain ⟨Q₀, hQ₀_ne, hQ₀_nd, hQ₀_ch, hQ₀_hd, hQ₀_lt, hQ₀_disj⟩ :=
            ih (m - 1) (by omega) H' hH'_card C B₀ hsep_CB
          -- Truncate each `P₀ i` at its FIRST element in `C` and each `Q₀ j` at its LAST element in `C`.
          have hP_tr : ∀ i : Fin k, ∃ (L : List V) (hne : L ≠ []),
              L.head hne ∈ A₀ ∧ L.getLast hne ∈ C ∧ L.Nodup ∧ L.IsChain H'.Adj ∧
              (∀ x ∈ L, x ∈ P₀ i) ∧ (∀ x ∈ L, x ∈ C → x = L.getLast hne) := by
            intro i
            obtain ⟨L, hne, hhd, hlt, hsub, hnd, hch, huniq⟩ :=
              list_take_first_mem (hP₀_ne i) ⟨(P₀ i).getLast (hP₀_ne i), List.getLast_mem _, hP₀_lt i⟩
            exact ⟨L, hne, hhd.symm ▸ hP₀_hd i, hlt, hnd (hP₀_nd i), hch H'.Adj (hP₀_ch i), hsub, huniq⟩
          choose P hP_ne hP_hd hP_lt hP_nd hP_ch hP_sub hP_onlyC using hP_tr
          have hQ_tr : ∀ j : Fin k, ∃ (L : List V) (hne : L ≠ []),
              L.head hne ∈ C ∧ L.getLast hne ∈ B₀ ∧ L.Nodup ∧ L.IsChain H'.Adj ∧
              (∀ x ∈ L, x ∈ Q₀ j) ∧ (∀ x ∈ L, x ∈ C → x = L.head hne) := by
            intro j
            obtain ⟨L, hne, hhd, hlt, hsub, hnd, hch, huniq⟩ :=
              list_drop_last_mem (hQ₀_ne j) ⟨(Q₀ j).head (hQ₀_ne j), List.head_mem _, hQ₀_hd j⟩
            exact ⟨L, hne, hhd, hlt.symm ▸ hQ₀_lt j, hnd (hQ₀_nd j),
              hch H'.Adj (fun _ _ h => h.symm) (hQ₀_ch j), hsub, huniq⟩
          choose Q hQ_ne hQ_hd hQ_lt hQ_nd hQ_ch hQ_sub hQ_onlyC using hQ_tr
          have hP_disj : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → ∀ x ∈ P i₁, x ∉ P i₂ :=
            fun i₁ i₂ h x hx1 hx2 => hP₀_disj i₁ i₂ h x (hP_sub i₁ x hx1) (hP_sub i₂ x hx2)
          have hQ_disj : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ∀ x ∈ Q j₁, x ∉ Q j₂ :=
            fun j₁ j₂ h x hx1 hx2 => hQ₀_disj j₁ j₂ h x (hQ_sub j₁ x hx1) (hQ_sub j₂ x hx2)
          -- Key Göring observation: `P i` and `Q j` can ONLY intersect inside `X`!
          have hinter_X : ∀ (i j : Fin k) (w : V), w ∈ P i → w ∈ Q j → w ∈ X := by
            intro i j w hwP hwQ
            obtain ⟨p1, hp1_sub, hp1_last⟩ := prefix_walk_of_chain (hP_ne i) (hP_nd i) (hP_ch i) hwP
            obtain ⟨p2, hp2_sub, hp2_head⟩ := suffix_walk_of_chain (hQ_ne j) (hQ_nd j) (hQ_ch j) hwQ
            obtain ⟨z, hz_supp, hzX⟩ := hXsep _ (hP_hd i) _ (hQ_lt j) (p1.append p2)
            have hzC : z ∈ C := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzX)
            rw [SimpleGraph.Walk.support_append, List.mem_append] at hz_supp
            rcases hz_supp with hz1 | hz2
            · have hz_eq : z = (P i).getLast (hP_ne i) := hP_onlyC i z (hp1_sub z hz1) hzC
              have hw_eq : w = (P i).getLast (hP_ne i) := hp1_last (hz_eq ▸ hz1)
              rwa [hw_eq, ← hz_eq]
            · have hz_in_p2 : z ∈ p2.support := List.mem_of_mem_tail hz2
              have hz_eq : z = (Q j).head (hQ_ne j) := hQ_onlyC j z (hp2_sub z hz_in_p2) hzC
              have hw_eq : w = (Q j).head (hQ_ne j) := hp2_head (hz_eq ▸ hz_in_p2)
              rwa [hw_eq, ← hz_eq]
          let endP : Fin k → V := fun i => (P i).getLast (hP_ne i)
          let startQ : Fin k → V := fun j => (Q j).head (hQ_ne j)
          have hendP_inj : Function.Injective endP := fun i₁ i₂ h => by
            by_contra hne; exact hP_disj i₁ i₂ hne (endP i₁) (List.getLast_mem _) (h ▸ List.getLast_mem _)
          have hstartQ_inj : Function.Injective startQ := fun j₁ j₂ h => by
            by_contra hne; exact hQ_disj j₁ j₂ hne (startQ j₁) (List.head_mem _) (h ▸ List.head_mem _)
          let EP : Finset V := Finset.univ.image endP
          let EQ : Finset V := Finset.univ.image startQ
          have hEP_card : EP.card = k := by
            rw [Finset.card_image_of_injective _ hendP_inj, Finset.card_univ, Fintype.card_fin]
          have hEQ_card : EQ.card = k := by
            rw [Finset.card_image_of_injective _ hstartQ_inj, Finset.card_univ, Fintype.card_fin]
          have hEP_sub : EP ⊆ C := fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hP_lt i
          have hEQ_sub : EQ ⊆ C := fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hQ_hd j
          have hinter_sub_X : EP ∩ EQ ⊆ X := fun x hx => by
            rcases Finset.mem_inter.mp hx with ⟨hxP, hxQ⟩
            rcases Finset.mem_image.mp hxP with ⟨i, _, rfl⟩
            rcases Finset.mem_image.mp hxQ with ⟨j, _, hji⟩
            exact hinter_X i j (endP i) (List.getLast_mem _) (hji ▸ List.head_mem _)
          have hX_eq_inter : EP ∩ EQ = X := by
            apply Finset.eq_of_subset_of_card_le hinter_sub_X
            have hunion : (EP ∪ EQ).card ≤ C.card :=
              Finset.card_le_card (Finset.union_subset hEP_sub hEQ_sub)
            have hinc := Finset.card_union_add_card_inter EP EQ
            omega
          have hX_sub_EP : X ⊆ EP := by rw [← hX_eq_inter]; exact Finset.inter_subset_left
          have hX_sub_EQ : X ⊆ EQ := by rw [← hX_eq_inter]; exact Finset.inter_subset_right
          -- Every `i` with `endP i ∉ X` has `endP i ∈ {u, v}`, and the OTHER endpoint of `s(u, v)` is in `EQ`!
          have hmatch_ex : ∀ i : Fin k, ∃ j : Fin k,
              (endP i ∈ X ∧ startQ j = endP i) ∨
              (endP i ∉ X ∧ H.Adj (endP i) (startQ j) ∧ startQ j ∉ X) := by
            intro i
            by_cases hxi : endP i ∈ X
            · rcases Finset.mem_image.mp (hX_sub_EQ hxi) with ⟨j, _, hj⟩
              exact ⟨j, Or.inl ⟨hxi, hj⟩⟩
            · have hiC : endP i ∈ C := hP_lt i
              have hi_uv : endP i = u ∨ endP i = v := by
                simp only [C, Finset.mem_insert] at hiC
                rcases hiC with h | h | h
                · exact Or.inl h
                · exact Or.inr h
                · exact (hxi h).elim
              -- Since `|EQ| = k`, `|X| = k - 1`, `X ⊆ EQ`, pick `w ∈ EQ \ X` (`w ∈ {u, v}` and `w ≠ endP i`!).
              have hEQ_sdiff : (EQ \ X).Nonempty := by
                rw [Finset.nonempty_iff_ne_empty]
                intro hemp
                have : EQ ⊆ X := Finset.sdiff_eq_empty_iff_subset.mp hemp
                have := Finset.card_le_card this; omega
              obtain ⟨w, hw⟩ := hEQ_sdiff
              have hwEQ : w ∈ EQ := (Finset.mem_sdiff.mp hw).1
              have hwX : w ∉ X := (Finset.mem_sdiff.mp hw).2
              have hw_ne : w ≠ endP i := by
                intro heq
                have : w ∈ EP ∩ EQ := Finset.mem_inter.mpr ⟨heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i), hwEQ⟩
                rw [hX_eq_inter] at this; exact hwX this
              have hw_uv : w = u ∨ w = v := by
                have hwC := hEQ_sub hwEQ
                simp only [C, Finset.mem_insert] at hwC
                rcases hwC with h | h | h
                · exact Or.inl h
                · exact Or.inr h
                · exact (hwX h).elim
              have hadj_w : H.Adj (endP i) w := by
                rcases hi_uv with rfl | rfl <;> rcases hw_uv with rfl | rfl
                · exact (hw_ne rfl).elim
                · exact huv
                · exact huv.symm
                · exact (hw_ne rfl).elim
              rcases Finset.mem_image.mp hwEQ with ⟨j, _, rfl⟩
              exact ⟨j, Or.inr ⟨hxi, hadj_w, hwX⟩⟩
          choose σ hσ using hmatch_ex
          have hσ_inj : Function.Injective σ := by
            intro i₁ i₂ h
            rcases hσ i₁ with ⟨hx1, h1⟩ | ⟨hnx1, _, hqnx1⟩ <;>
              rcases hσ i₂ with ⟨hx2, h2⟩ | ⟨hnx2, _, hqnx2⟩
            · exact hendP_inj (h1.symm.trans ((congrArg startQ h).trans h2))
            · exact (hqnx2 (h ▸ h1.symm ▸ hx1)).elim
            · exact (hqnx1 (h.symm ▸ h2.symm ▸ hx2)).elim
            · -- Both `endP i₁, endP i₂ ∈ EP \ X`, which has size `k - (k - 1) = 1`!
              have hcard1 : (EP \ X).card = 1 := by
                rw [Finset.card_sdiff_of_subset hX_sub_EP, hEP_card, hXcard]; omega
              obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
              have h1m : endP i₁ ∈ EP \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hnx1⟩
              have h2m : endP i₂ ∈ EP \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hnx2⟩
              rw [hz, Finset.mem_singleton] at h1m h2m
              exact hendP_inj (h1m.trans h2m.symm)
          -- Glue `R i := if endP i ∈ X then P i ++ (Q (σ i)).tail else P i ++ Q (σ i)`!
          let R : Fin k → List V := fun i =>
            if endP i ∈ X then P i ++ (Q (σ i)).tail else P i ++ Q (σ i)
          have hR_ne : ∀ i, R i ≠ [] := fun i => by
            dsimp only [R]; split_ifs <;> simp [hP_ne i]
          have hR_sub : ∀ i x, x ∈ R i → x ∈ P i ∨ x ∈ Q (σ i) := fun i x hx => by
            dsimp only [R] at hx; split_ifs at hx
            · rcases List.mem_append.mp hx with h | h
              · exact Or.inl h
              · exact Or.inr (List.mem_of_mem_tail h)
            · exact List.mem_append.mp hx
          refine ⟨R, hR_ne, ?_, ?_, ?_, ?_, ?_⟩
          · -- `Nodup` of `R i`
            intro i
            dsimp only [R]
            by_cases hxi : endP i ∈ X
            · rw [if_pos hxi]
              have hq_eq : startQ (σ i) = endP i := by
                rcases hσ i with ⟨_, h⟩ | ⟨hnx, _, _⟩
                · exact h
                · exact (hnx hxi).elim
              refine List.nodup_append.mpr ⟨hP_nd i, (hQ_nd (σ i)).tail, fun x hxP y hyQt hxy => ?_⟩
              subst hxy
              have hxX : x ∈ X := hinter_X i (σ i) x hxP (List.mem_of_mem_tail hyQt)
              have hx_eq : x = startQ (σ i) := hQ_onlyC (σ i) x (List.mem_of_mem_tail hyQt)
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxX))
              cases hq : Q (σ i) with
              | nil => exact hQ_ne (σ i) hq
              | cons q0 qs =>
                have hnd_q := hQ_nd (σ i); rw [hq, List.nodup_cons] at hnd_q
                have : x = q0 := by simpa [startQ, hq] using hx_eq
                rw [hq, List.tail_cons, this] at hyQt
                exact hnd_q.1 hyQt
            · rw [if_neg hxi]
              refine List.nodup_append.mpr ⟨hP_nd i, hQ_nd (σ i), fun x hxP y hyQ hxy => ?_⟩
              subst hxy
              have hxX : x ∈ X := hinter_X i (σ i) x hxP hyQ
              have hx_eq : x = endP i := hP_onlyC i x hxP
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxX))
              exact hxi (hx_eq ▸ hxX)
          · -- `IsChain H.Adj` of `R i`
            intro i
            have hPi_H : (P i).IsChain H.Adj := (hP_ch i).imp fun _ _ h => hH'_le h
            have hQi_H : (Q (σ i)).IsChain H.Adj := (hQ_ch (σ i)).imp fun _ _ h => hH'_le h
            dsimp only [R]
            by_cases hxi : endP i ∈ X
            · rw [if_pos hxi]
              have hq_eq : startQ (σ i) = endP i := by
                rcases hσ i with ⟨_, h⟩ | ⟨hnx, _, _⟩
                · exact h
                · exact (hnx hxi).elim
              cases hq : Q (σ i) with
              | nil => exact (hQ_ne (σ i) hq).elim
              | cons q0 qs =>
                rw [List.tail_cons]
                cases qs with
                | nil => simpa using hPi_H
                | cons q1 qs' =>
                  rw [hq, List.isChain_cons_cons] at hQi_H
                  rw [List.isChain_append]
                  refine ⟨hPi_H, hQi_H.2, fun a ha b hb => ?_⟩
                  have ha' : a = endP i := Option.some.inj (ha.symm.trans (List.getLast?_eq_some_getLast (hP_ne i)))
                  have hb' : b = q1 := Option.some.inj (hb.symm.trans rfl)
                  have hq0 : q0 = endP i := by simpa [startQ, hq] using hq_eq
                  rw [ha', hb', ← hq0]; exact hQi_H.1
            · rw [if_neg hxi]
              have hadj_pq : H.Adj (endP i) (startQ (σ i)) := by
                rcases hσ i with ⟨hx, _⟩ | ⟨_, ha, _⟩
                · exact (hxi hx).elim
                · exact ha
              rw [List.isChain_append]
              refine ⟨hPi_H, hQi_H, fun a ha b hb => ?_⟩
              have ha' : a = endP i := Option.some.inj (ha.symm.trans (List.getLast?_eq_some_getLast (hP_ne i)))
              have hb' : b = startQ (σ i) := Option.some.inj (hb.symm.trans (List.head?_eq_some_head (hQ_ne (σ i))))
              rw [ha', hb']; exact hadj_pq
          · -- Head of `R i` is in `A₀`
            intro i
            have : (R i).head (hR_ne i) = (P i).head (hP_ne i) := by
              dsimp only [R]; split_ifs <;> exact List.head_append_of_ne_nil (hP_ne i)
            rw [this]; exact hP_hd i
          · -- Last of `R i` is in `B₀`
            intro i
            have : (R i).getLast (hR_ne i) = (Q (σ i)).getLast (hQ_ne (σ i)) := by
              by_cases hxi : endP i ∈ X
              · have hRi : R i = P i ++ (Q (σ i)).tail := by simp [R, hxi]
                have hq_eq : startQ (σ i) = endP i := by
                  rcases hσ i with ⟨_, h⟩ | ⟨hnx, _, _⟩
                  · exact h
                  · exact (hnx hxi).elim
                have hq_pos : 0 < (Q (σ i)).length := List.length_pos_of_ne_nil (hQ_ne (σ i))
                by_cases hlen1 : (Q (σ i)).length = 1
                · have ht_nil : (Q (σ i)).tail = [] :=
                    List.eq_nil_of_length_eq_zero (by simp [hlen1])
                  have hRi' : R i = P i := by simp [hRi, ht_nil]
                  have hlast_hd : (Q (σ i)).getLast (hQ_ne (σ i)) = (Q (σ i)).head (hQ_ne (σ i)) := by
                    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]; congr 1; omega
                  rw [hlast_hd]
                  change (R i).getLast (hR_ne i) = startQ (σ i)
                  rw [hq_eq]
                  simp only [hRi', endP]
                · have ht_ne : (Q (σ i)).tail ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
                  simp only [hRi, List.getLast_append_of_ne_nil _ ht_ne, List.getLast_eq_getElem,
                    List.getElem_tail, List.length_tail]
                  congr 1; omega
              · have hRi : R i = P i ++ Q (σ i) := by simp [R, hxi]
                simp only [hRi, List.getLast_append_of_ne_nil _ (hQ_ne (σ i))]
            rw [this]; exact hQ_lt (σ i)
          · -- Pairwise disjointness of `R i` and `R j` (`i ≠ j`)
            intro i j hij x hxi hxj
            rcases hR_sub i x hxi with hxPi | hxQi <;> rcases hR_sub j x hxj with hxPj | hxQj
            · exact hP_disj i j hij x hxPi hxPj
            · have hxX : x ∈ X := hinter_X i (σ j) x hxPi hxQj
              have hxC : x ∈ C := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxX)
              have he1 : x = endP i := hP_onlyC i x hxPi hxC
              have he2 : x = startQ (σ j) := hQ_onlyC (σ j) x hxQj hxC
              rcases hσ i with ⟨_, hsi⟩ | ⟨hnxi, _, _⟩
              · exact hij (hσ_inj (hstartQ_inj (hsi.trans (he1.symm.trans he2))))
              · exact hnxi (he1 ▸ hxX)
            · have hxX : x ∈ X := hinter_X j (σ i) x hxPj hxQi
              have hxC : x ∈ C := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxX)
              have he1 : x = endP j := hP_onlyC j x hxPj hxC
              have he2 : x = startQ (σ i) := hQ_onlyC (σ i) x hxQi hxC
              rcases hσ j with ⟨_, hsj⟩ | ⟨hnxj, _, _⟩
              · exact hij (hσ_inj (hstartQ_inj (he2.symm.trans (he1.trans hsj.symm))))
              · exact hnxj (he1 ▸ hxX)
            · exact hQ_disj (σ i) (σ j) (fun h => hij (hσ_inj h)) x hxQi hxQj

/-- `G` is `k`-vertex-connected if `|V| ≥ k + 1` and deleting any `< k` vertices leaves a connected graph. -/
def IsKConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  k + 1 ≤ Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce (S : Set V)ᶜ).Connected

theorem IsKConnected.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (hG : IsKConnected G k₂) :
    IsKConnected G k₁ :=
  ⟨by have := hG.1; omega, fun S hS => hG.2 S (by omega)⟩

/-- Every `k`-connected graph has minimum degree `≥ k`. -/
theorem IsKConnected.min_degree {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hG : IsKConnected G k) (v : V) : k ≤ G.degree v := by
  by_contra hlt
  push Not at hlt
  let S : Finset V := G.neighborFinset v
  have hScard : S.card < k := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
  have hvS : v ∉ S := by simp [S]
  have hex_other : ∃ w : V, w ∉ insert v S := by
    have hlt_n : (insert v S).card < Fintype.card V := by
      rw [Finset.card_insert_of_notMem hvS]; have := hG.1; omega
    by_contra hall; push Not at hall
    have : insert v S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [this, Finset.card_univ] at hlt_n; omega
  obtain ⟨w, hw⟩ := hex_other
  have hwv : w ≠ v := fun h => hw (h ▸ Finset.mem_insert_self v S)
  have hwS : w ∉ S := fun h => hw (Finset.mem_insert_of_mem h)
  have hconn := hG.2 S hScard
  obtain ⟨p⟩ := hconn ⟨v, hvS⟩ ⟨w, hwS⟩
  cases p with
  | nil => exact hwv rfl
  | @cons _ y _ hvy _ =>
    have hyS : y.1 ∈ S := (SimpleGraph.mem_neighborFinset G v y.1).mpr hvy
    exact y.2 hyS

/-- **Dirac's Fan Lemma (`fan_lemma`)**:
In a `k`-connected graph `G`, for any vertex `x ∉ U` with `k ≤ |U|`, there exist `k` simple paths
from `x` to `k` distinct vertices of `U` that meet `U` ONLY at their endpoints and are pairwise
vertex-disjoint outside `{x}` (each having length `≥ 2`). -/
theorem fan_lemma (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hG : IsKConnected G k) {U : Finset V} {x : V} (hxU : x ∉ U) (hkU : k ≤ U.card) :
    ∃ (F : Fin k → List V) (hne : ∀ i, F i ≠ []),
      (∀ i, 2 ≤ (F i).length) ∧
      (∀ i, (F i).Nodup) ∧
      (∀ i, (F i).IsChain G.Adj) ∧
      (∀ i, (F i).head (hne i) = x) ∧
      (∀ i, (F i).getLast (hne i) ∈ U) ∧
      (∀ i, ∀ w ∈ F i, w ∈ U → w = (F i).getLast (hne i)) ∧
      (∀ i j : Fin k, i ≠ j → ∀ w ∈ F i, w ∈ F j → w = x) := by
  classical
  let Vx := {v : V // v ≠ x}
  let Gx : SimpleGraph Vx := G.induce ({x} : Set V)ᶜ
  let A : Finset Vx := Finset.univ.filter fun v : Vx => G.Adj x v.1
  let B : Finset Vx := Finset.univ.filter fun v : Vx => v.1 ∈ U
  have hsep_Gx : ∀ S' : Finset Vx, IsABSeparator Gx A B S' → k ≤ S'.card := by
    intro S' hS'
    by_contra hlt; push Not at hlt
    let S : Finset V := S'.image Subtype.val
    have hScard : S.card < k := by rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hlt
    have hxS : x ∉ S := by
      intro h; rcases Finset.mem_image.mp h with ⟨v, _, hv⟩; exact v.2 hv
    have hex_b : ∃ b ∈ U, b ∉ S := by
      by_contra hall; push Not at hall
      have : U.card ≤ S.card := Finset.card_le_card fun b hb => hall b hb
      omega
    obtain ⟨b, hbU, hbS⟩ := hex_b
    have hbx : b ≠ x := fun h => hxU (h ▸ hbU)
    have hconn := hG.2 S hScard
    obtain ⟨p0⟩ := hconn ⟨x, hxS⟩ ⟨b, hbS⟩
    let p := p0.toPath.1
    have hp_nd : p.support.Nodup := p0.toPath.2.support_nodup
    cases hp : p with
    | nil => exact hbx rfl
    | @cons _ a _ hxa q =>
      have ha_adj : G.Adj x a.1 := hxa
      have ha_ne_x : a.1 ≠ x := G.ne_of_adj ha_adj.symm
      have hq_not_x : ∀ y ∈ q.support, y.1 ≠ x := by
        intro y hy heq
        rw [hp, SimpleGraph.Walk.support_cons, List.nodup_cons] at hp_nd
        have hy_eq : y = ⟨x, hxS⟩ := Subtype.ext heq
        exact hp_nd.1 (hy_eq ▸ hy)
      have hq_not_S : ∀ y ∈ q.support, y.1 ∉ S := fun y _ => y.2
      -- Convert `q` into a `Gx`-walk from `⟨a.1, ha_ne_x⟩ ∈ A` to `⟨b, hbx⟩ ∈ B` avoiding `S'`!
      have hq_ch : (q.support.map Subtype.val).IsChain G.Adj := by
        have h1 := walk_isChain_support q
        rw [List.isChain_iff_getElem] at h1 ⊢
        intro i hi; simp only [List.length_map] at hi
        simp only [List.getElem_map]; exact h1 i hi
      let Lq : List Vx := q.support.attach.map fun y => ⟨y.1.1, hq_not_x y.1 y.2⟩
      have hLq_ne : Lq ≠ [] := by simp [Lq]
      have hLq_ch : Lq.IsChain Gx.Adj := by
        have h1 := walk_isChain_support q
        rw [List.isChain_iff_getElem] at h1 ⊢
        intro i hi
        simp only [Lq, List.length_map, List.length_attach] at hi
        simp only [Lq, List.getElem_map, List.getElem_attach]
        exact h1 i hi
      obtain ⟨wq, hwq_supp⟩ := walk_of_chain_list hLq_ne hLq_ch
      have hLq_hd : Lq.head hLq_ne = ⟨a.1, ha_ne_x⟩ := by
        rw [List.head_eq_getElem_zero]; simp only [Lq, List.getElem_map, List.getElem_attach]
        apply Subtype.ext
        have hq0 : q.support[0] = a := by
          rw [← List.head_eq_getElem_zero]; exact SimpleGraph.Walk.head_support q
        exact congrArg (Subtype.val : ↑(S : Set V)ᶜ → V) hq0
      have hLq_lt : Lq.getLast hLq_ne = ⟨b, hbx⟩ := by
        rw [List.getLast_eq_getElem]; simp only [Lq, List.length_map, List.length_attach,
          List.getElem_map, List.getElem_attach]
        apply Subtype.ext
        have hql : q.support[q.support.length - 1] = ⟨b, hbS⟩ := by
          rw [← List.getLast_eq_getElem]; exact SimpleGraph.Walk.getLast_support q
        exact congrArg (Subtype.val : ↑(S : Set V)ᶜ → V) hql
      have haA : Lq.head hLq_ne ∈ A := by rw [hLq_hd]; simp [A, ha_adj]
      have hbB : Lq.getLast hLq_ne ∈ B := by rw [hLq_lt]; simp [B, hbU]
      obtain ⟨z, hz_supp, hzS'⟩ := hS' _ haA _ hbB wq
      rw [hwq_supp] at hz_supp
      rcases List.mem_map.mp hz_supp with ⟨⟨y, hyq⟩, _, rfl⟩
      exact hq_not_S y hyq (Finset.mem_image_of_mem Subtype.val hzS')
  obtain ⟨P0, hP0_ne, hP0_nd, hP0_ch, hP0_hd, hP0_lt, hP0_disj⟩ :=
    menger_vertex_theorem Gx A B k hsep_Gx
  -- Truncate each `P0 i` at its FIRST element in `B` and prepend `x`.
  have hP_tr : ∀ i : Fin k, ∃ (L : List Vx) (hne : L ≠ []),
      L.head hne ∈ A ∧ L.getLast hne ∈ B ∧ L.Nodup ∧ L.IsChain Gx.Adj ∧
      (∀ w ∈ L, w ∈ P0 i) ∧ (∀ w ∈ L, w ∈ B → w = L.getLast hne) := by
    intro i
    obtain ⟨L, hne, hhd, hlt, hsub, hnd, hch, huniq⟩ :=
      list_take_first_mem (hP0_ne i) ⟨(P0 i).getLast (hP0_ne i), List.getLast_mem _, hP0_lt i⟩
    exact ⟨L, hne, hhd.symm ▸ hP0_hd i, hlt, hnd (hP0_nd i), hch Gx.Adj (hP0_ch i), hsub, huniq⟩
  choose P hP_ne hP_hd hP_lt hP_nd hP_ch hP_sub hP_onlyB using hP_tr
  let F : Fin k → List V := fun i => x :: (P i).map Subtype.val
  have hF_ne : ∀ i, F i ≠ [] := fun _ => List.cons_ne_nil _ _
  refine ⟨F, hF_ne, ?_, ?_, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · intro i
    have hpos : 0 < (P i).length := List.length_pos_of_ne_nil (hP_ne i)
    simp only [F, List.length_cons, List.length_map]; omega
  · intro i
    refine List.nodup_cons.mpr ⟨?_, (hP_nd i).map Subtype.val_injective⟩
    intro hx_in; rcases List.mem_map.mp hx_in with ⟨v, _, hv⟩; exact v.2 hv
  · intro i
    have hPm : ((P i).map Subtype.val).IsChain G.Adj := by
      have h1 := hP_ch i
      rw [List.isChain_iff_getElem] at h1 ⊢
      intro t ht; simp only [List.length_map] at ht
      simp only [List.getElem_map]; exact h1 t ht
    cases hp : P i with
    | nil => exact (hP_ne i hp).elim
    | cons a as =>
      simp only [F, hp, List.map_cons, List.isChain_cons_cons]
      refine ⟨?_, by simpa [hp] using hPm⟩
      have haA : a ∈ A := by have := hP_hd i; simpa [hp] using this
      exact (Finset.mem_filter.mp haA).2
  · intro i
    have hmap_ne : (P i).map Subtype.val ≠ [] := fun h => hP_ne i (List.map_eq_nil_iff.mp h)
    have hlast : (F i).getLast (hF_ne i) = ((P i).getLast (hP_ne i)).1 := by
      simp only [F, List.getLast_cons hmap_ne]
      exact List.getLast_map hmap_ne
    rw [hlast]; exact (Finset.mem_filter.mp (hP_lt i)).2
  · intro i w hwF hwU
    have hmap_ne : (P i).map Subtype.val ≠ [] := fun h => hP_ne i (List.map_eq_nil_iff.mp h)
    have hlast : (F i).getLast (hF_ne i) = ((P i).getLast (hP_ne i)).1 := by
      simp only [F, List.getLast_cons hmap_ne]; exact List.getLast_map hmap_ne
    rw [hlast]
    rcases List.mem_cons.mp hwF with rfl | hwm
    · exact (hxU hwU).elim
    · rcases List.mem_map.mp hwm with ⟨v, hvP, rfl⟩
      have hvB : v ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwU⟩
      exact congrArg Subtype.val (hP_onlyB i v hvP hvB)
  · intro i j hij w hwi hwj
    rcases List.mem_cons.mp hwi with rfl | hmi
    · rfl
    · rcases List.mem_cons.mp hwj with rfl | hmj
      · rfl
      · rcases List.mem_map.mp hmi with ⟨vi, hvi, rfl⟩
        rcases List.mem_map.mp hmj with ⟨vj, hvj, hvEq⟩
        have hEq : vi = vj := Subtype.ext hvEq.symm
        exact (hP0_disj i j hij vi (hP_sub i vi hvi) (hEq ▸ hP_sub j vj hvj)).elim

end MengerAndFan

/-! ## Section 2: Cycle Lists, Longest Path → Cycle, Unified Splicing, & Unconditional Chvátal–Erdős -/

section ChvatalErdos

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A simple cycle in `G` of length `≥ 3`, represented as a `Nodup` list `C` with cyclic adjacency. -/
def IsCycleList (G : SimpleGraph V) (C : List V) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧ ∀ i : Fin C.length, G.Adj C[i] C[cycNext i]

/-- A spanning `IsCycleList` gives `G.IsHamiltonian`. -/
theorem IsCycleList.isHamiltonian {G : SimpleGraph V} {C : List V}
    (hC : IsCycleList G C) (hspan : C.length = Fintype.card V) : G.IsHamiltonian := by
  have hmem : ∀ v : V, v ∈ C := by
    have hto : C.toFinset.card = Fintype.card V := by
      rw [List.toFinset_card_of_nodup hC.2.1, hspan]
    have huniv : C.toFinset = Finset.univ := Finset.eq_univ_of_card _ hto
    intro v; exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ v)
  refine isHamiltonian_of_cyclic_list C hC.1 hC.2.1 hmem ?_ ?_
  · refine List.isChain_iff_getElem.mpr fun i hi => ?_
    have hcyc : (cycNext ⟨i, by omega⟩ : Fin C.length).val = i + 1 := by
      simp [cycNext, Nat.mod_eq_of_lt hi]
    have h := hC.2.2 ⟨i, by omega⟩
    simpa [hcyc] using h
  · have h3 := hC.1
    have hlast_ne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
    have h := hC.2.2 ⟨C.length - 1, by omega⟩
    have hcyc : (cycNext ⟨C.length - 1, by omega⟩ : Fin C.length).val = 0 := by
      simp only [cycNext]
      have : C.length - 1 + 1 = C.length := by omega
      rw [this, Nat.mod_self]
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    simpa [hcyc] using h

/-- Rotating a cycle list preserves `IsCycleList` and its length. -/
theorem IsCycleList.rotate {G : SimpleGraph V} {C : List V} (hC : IsCycleList G C) (r : ℕ) :
    IsCycleList G (C.rotate r) := by
  have hlen : (C.rotate r).length = C.length := List.length_rotate C r
  have h3 := hC.1
  have hpos : 0 < C.length := by omega
  refine ⟨by omega, List.nodup_rotate.mpr hC.2.1, fun i => ?_⟩
  have h1 : (C.rotate r)[i] = C[(i.val + r) % C.length]'(Nat.mod_lt _ hpos) := by
    change (C.rotate r)[i.val]'i.isLt = _; rw [List.getElem_rotate]
  have h2 : (C.rotate r)[cycNext i] = C[((cycNext i).val + r) % C.length]'(Nat.mod_lt _ hpos) := by
    change (C.rotate r)[(cycNext i).val]'(cycNext i).isLt = _; rw [List.getElem_rotate]
  rw [h1, h2]
  let idx : Fin C.length := ⟨(i.val + r) % C.length, Nat.mod_lt _ hpos⟩
  have hnext : (cycNext idx).val = ((cycNext i).val + r) % C.length := by
    simp only [cycNext, idx, hlen]
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1; omega
  have hadj := hC.2.2 idx
  simpa [idx, hnext] using hadj

/-- Reversing a cycle list preserves `IsCycleList` and its length. -/
theorem IsCycleList.reverse {G : SimpleGraph V} {C : List V} (hC : IsCycleList G C) :
    IsCycleList G C.reverse := by
  have hlen : C.reverse.length = C.length := List.length_reverse
  have h3 : 3 ≤ C.length := hC.1
  refine ⟨by omega, List.nodup_reverse.mpr hC.2.1, fun i => ?_⟩
  have hi : i.val < C.length := by omega
  have h1 : C.reverse[i] = C[C.length - 1 - i.val]'(by omega) := List.getElem_reverse i.isLt
  have h2 : C.reverse[cycNext i] = C[C.length - 1 - (cycNext i).val]'(by omega) :=
    List.getElem_reverse (cycNext i).isLt
  rw [h1, h2]
  let idx : Fin C.length := ⟨C.length - 1 - (cycNext i).val, by omega⟩
  have hnext : (cycNext idx).val = C.length - 1 - i.val := by
    simp only [cycNext, idx, hlen]
    by_cases hlast : i.val + 1 = C.length
    · rw [hlast, Nat.mod_self, Nat.sub_zero]
      have : C.length - 1 + 1 = C.length := by omega
      rw [this, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < C.length)]
      have h1' : C.length - 1 - (i.val + 1) + 1 = C.length - 1 - i.val := by omega
      rw [h1', Nat.mod_eq_of_lt (by omega)]
  have hadj := (hC.2.2 idx).symm
  simpa [idx, hnext] using hadj

/-- Standard adjacency of `C[i]` and `C[cycPrev i]` on any `IsCycleList`. -/
theorem IsCycleList.adj_cycPrev {G : SimpleGraph V} {C : List V} (hC : IsCycleList G C)
    (i : Fin C.length) : G.Adj C[i] C[cycPrev i] := by
  have h := (hC.2.2 (cycPrev i)).symm
  simpa only [cycNext_cycPrev] using h

/-- **Longest Path → Cycle of length `≥ d + 1`**:
If every vertex has degree `≥ d` with `2 ≤ d`, then `G` contains a simple cycle of length `≥ d + 1`. -/
theorem exists_cycle_length_ge_minDeg_add_one {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : 2 ≤ d) (hmin : ∀ v : V, d ≤ G.degree v) [Nonempty V] :
    ∃ C : List V, IsCycleList G C ∧ d + 1 ≤ C.length := by
  classical
  -- Consider all lengths `k ≤ |V|` realized by some `Nodup` `G.Adj`-chain `L`.
  let validLen : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k =>
    ∃ L : List V, L.length = k ∧ L.Nodup ∧ L.IsChain G.Adj
  have h1_mem : 1 ∈ validLen := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Fintype.card_pos (α := V); omega),
      [Classical.arbitrary V], rfl, List.nodup_singleton _, List.isChain_singleton _⟩
  let m := validLen.max' ⟨1, h1_mem⟩
  have hm_mem : m ∈ validLen := Finset.max'_mem validLen ⟨1, h1_mem⟩
  have hm_max : ∀ k ∈ validLen, k ≤ m := fun k hk => Finset.le_max' validLen k hk
  have hm_ge1 : 1 ≤ m := hm_max 1 h1_mem
  obtain ⟨L, hL_len, hL_nd, hL_ch⟩ := (Finset.mem_filter.mp hm_mem).2
  have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  let v₀ := L.head hL_ne
  -- Every neighbor `w` of `v₀` MUST lie in `L` (else `w :: L` is a longer simple path!).
  have hnb_in_L : ∀ w ∈ G.neighborFinset v₀, w ∈ L := by
    intro w hw
    by_contra hnot
    have hadj : G.Adj w v₀ := ((SimpleGraph.mem_neighborFinset G v₀ w).mp hw).symm
    have hnd' : (w :: L).Nodup := List.nodup_cons.mpr ⟨hnot, hL_nd⟩
    have hch' : (w :: L).IsChain G.Adj := by
      cases hL : L with
      | nil => exact (hL_ne hL).elim
      | cons a as =>
        rw [List.isChain_cons_cons]
        have ha : a = v₀ := by simpa [v₀, hL]
        exact ⟨ha.symm ▸ hadj, hL ▸ hL_ch⟩
    have hlen_le : (w :: L).length ≤ Fintype.card V := by
      have := List.toFinset_card_of_nodup hnd'
      have hcard := Finset.card_le_univ (w :: L).toFinset
      rw [this] at hcard; exact hcard
    simp only [List.length_cons] at hlen_le
    have hmem' : m + 1 ∈ validLen := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), w :: L, by simp [hL_len], hnd', hch'⟩
    have := hm_max (m + 1) hmem'
    omega
  -- Map each neighbor `w ∈ N(v₀)` to its index in `L` (which is `≥ 1` since `w ≠ v₀`).
  let nbIdx : Finset (Fin L.length) := Finset.univ.filter fun i : Fin L.length => G.Adj v₀ L[i]
  have hnb_card : d ≤ nbIdx.card := by
    have hdeg := hmin v₀
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
    have hsub : G.neighborFinset v₀ ⊆ nbIdx.image (fun i : Fin L.length => L[i]) := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hnb_in_L w hw)
      exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset G v₀ _).mp hw⟩, rfl⟩
    exact hdeg.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
  -- Since `0 ∉ nbIdx` (`¬G.Adj v₀ v₀`), `nbIdx ⊆ {1, ..., maxIdx}`, so `d ≤ maxIdx`!
  have hnb_ne : nbIdx.Nonempty := Finset.card_pos.mp (by omega)
  let imax := nbIdx.max' hnb_ne
  have himax_mem : imax ∈ nbIdx := Finset.max'_mem nbIdx hnb_ne
  have himax_adj : G.Adj v₀ L[imax] := (Finset.mem_filter.mp himax_mem).2
  have himax_ge : d ≤ imax.val := by
    have hsub_range : nbIdx.image Fin.val ⊆ Finset.Icc 1 imax.val := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
      refine Finset.mem_Icc.mpr ⟨?_, Finset.le_max' nbIdx i hi⟩
      by_contra h0
      have hi0 : i.val = 0 := by omega
      have hLi : L[i] = v₀ := by
        change L[i.val]'i.isLt = L.head hL_ne
        rw [List.head_eq_getElem_zero]; congr 1
      exact G.loopless.irrefl v₀ (hLi ▸ (Finset.mem_filter.mp hi).2)
    have hcard_img : (nbIdx.image Fin.val).card = nbIdx.card :=
      Finset.card_image_of_injective _ Fin.val_injective
    have hcard_Icc : (Finset.Icc 1 imax.val).card = imax.val := by simp
    have hle := Finset.card_le_card hsub_range
    rw [hcard_img, hcard_Icc] at hle; omega
  -- Take `C := L.take (imax.val + 1)` → cycle of length `imax.val + 1 ≥ d + 1 ≥ 3`!
  let C := L.take (imax.val + 1)
  have hC_len : C.length = imax.val + 1 := by simp [C]
  refine ⟨C, ⟨by omega, hL_nd.take, fun i => ?_⟩, by omega⟩
  have hC_ch : C.IsChain G.Adj := by
    have hsp : C ++ L.drop (imax.val + 1) = L := List.take_append_drop (imax.val + 1) L
    rw [← hsp] at hL_ch; exact (List.isChain_append.mp hL_ch).1
  by_cases hlast : i.val + 1 = C.length
  · have hcyc : (cycNext i).val = 0 := by simp [cycNext, hlast]
    have hi_eq : i.val = imax.val := by omega
    have h1 : C[i] = L[imax] := by
      change (L.take (imax.val + 1))[i.val]'i.isLt = L[imax.val]'imax.isLt
      rw [List.getElem_take]; congr 1
    have h2 : C[cycNext i] = v₀ := by
      change (L.take (imax.val + 1))[(cycNext i).val]'(cycNext i).isLt = L.head hL_ne
      rw [List.getElem_take, List.head_eq_getElem_zero]; congr 1
    rw [h1, h2]; exact himax_adj.symm
  · have hlt : i.val + 1 < C.length := by omega
    have hcyc : (cycNext i).val = i.val + 1 := by simp [cycNext, Nat.mod_eq_of_lt hlt]
    have h := List.isChain_iff_getElem.mp hC_ch i.val hlt
    simpa [hcyc] using h

/-- **Unified Arc-Replacement Splice (`cycle_replace_arc_at_0_d`)**:
Given a cycle `C` (`m = C.length`), `1 ≤ d < m`, and a simple path `Q` from `C[0]` to `C[d]`
(`Q.length ≥ d + 2`, internal vertices `Q.tail.dropLast` disjoint from `C`), replacing the
`d`-edge arc `C[0] — ... — C[d]` by `Q` produces a STRICTLY LONGER cycle `C'` (`C.length < C'.length`). -/
theorem cycle_replace_arc_at_0_d {G : SimpleGraph V} {C Q : List V} (hC : IsCycleList G C)
    {d : ℕ} (hd1 : 1 ≤ d) (hdm : d < C.length)
    (hQ_len : d + 2 ≤ Q.length) (hQ_nd : Q.Nodup) (hQ_ch : Q.IsChain G.Adj)
    (hQ_hd : Q.head (List.ne_nil_of_length_pos (by omega)) = C[0]'(by have := hC.1; omega))
    (hQ_lt : Q.getLast (List.ne_nil_of_length_pos (by omega)) = C[d]'hdm)
    (hQ_int : ∀ (i : ℕ) (_ : 1 ≤ i) (hil : i + 1 < Q.length), Q[i]'(by omega) ∉ C) :
    ∃ C' : List V, IsCycleList G C' ∧ C.length < C'.length := by
  have h3 := hC.1
  let A := Q.dropLast
  let B := C.drop d
  let C' := A ++ B
  have hA_len : A.length = Q.length - 1 := List.length_dropLast
  have hB_len : B.length = C.length - d := List.length_drop
  have hC'_len : C'.length = (Q.length - 1) + (C.length - d) := by
    simp only [C', List.length_append, hA_len, hB_len]
  have hQ_ne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hA_ne : A ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hB_ne : B ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hA_sub : A ++ [Q.getLast hQ_ne] = Q := List.dropLast_append_getLast hQ_ne
  -- Helper: elements of `A` are `C[0]` (at index 0) or internal vertices of `Q` (not in `C`).
  have hA_nodup : A.Nodup := by
    rw [← hA_sub] at hQ_nd; exact (List.nodup_append.mp hQ_nd).1
  have hB_nodup : B.Nodup := hC.2.1.drop
  have hAB_disj : ∀ x ∈ A, x ∉ B := by
    intro x hxA hxB
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxA
    have hiQ : i < Q.length := by omega
    have hAi : A[i] = Q[i] := by
      have hlt_app : i < (A ++ [Q.getLast hQ_ne]).length := by rw [hA_sub]; exact hiQ
      have h1 : (A ++ [Q.getLast hQ_ne])[i]'hlt_app = A[i]'hi := List.getElem_append_left hi
      simpa [hA_sub] using h1.symm
    rw [hAi] at hxB
    by_cases hi0 : i = 0
    · subst hi0
      have hQ0 : Q[0] = C[0]'(by omega) := by rw [← List.head_eq_getElem_zero]; exact hQ_hd
      rw [hQ0] at hxB
      obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hxB
      simp only [B, List.getElem_drop] at hjEq
      have := nodup_getElem_eq hC.2.1 (by omega) (by omega) hjEq.symm
      omega
    · exact hQ_int i (by omega) (by omega) (List.mem_of_mem_drop hxB)
  have hC'_nd : C'.Nodup := List.nodup_append.mpr ⟨hA_nodup, hB_nodup, fun x hx y hy hxy => hAB_disj x hx (hxy ▸ hy)⟩
  have hA_ch : A.IsChain G.Adj := by
    rw [← hA_sub] at hQ_ch; exact (List.isChain_append.mp hQ_ch).1
  have hB_ch : B.IsChain G.Adj := by
    refine List.isChain_iff_getElem.mpr fun j hj => ?_
    simp only [B, List.length_drop] at hj
    simp only [B, List.getElem_drop]
    have h := hC.2.2 ⟨d + j, by omega⟩
    have hcyc : (cycNext ⟨d + j, by omega⟩ : Fin C.length).val = d + (j + 1) := by
      simp only [cycNext]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    simpa [hcyc] using h
  have hC'_ch : C'.IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨hA_ch, hB_ch, fun a ha b hb => ?_⟩
    have ha' : a = A.getLast hA_ne := Option.some.inj (ha.symm.trans (List.getLast?_eq_some_getLast hA_ne))
    have hb' : b = B.head hB_ne := Option.some.inj (hb.symm.trans (List.head?_eq_some_head hB_ne))
    have hB0 : B.head hB_ne = Q.getLast hQ_ne := by
      rw [List.head_eq_getElem_zero]; simp only [B, List.getElem_drop, Nat.add_zero]; exact hQ_lt.symm
    rw [ha', hb', hB0]
    rw [← hA_sub] at hQ_ch
    exact (List.isChain_append.mp hQ_ch).2.2 (A.getLast hA_ne) (List.getLast?_eq_some_getLast hA_ne)
      (Q.getLast hQ_ne) rfl
  refine ⟨C', ⟨by omega, hC'_nd, fun i => ?_⟩, by omega⟩
  by_cases hlast : i.val + 1 = C'.length
  · have hcyc : (cycNext i).val = 0 := by simp [cycNext, hlast]
    have h1 : C'[i] = C[C.length - 1]'(by omega) := by
      have hge : A.length ≤ i.val := by omega
      change (A ++ B)[i.val]'i.isLt = C[C.length - 1]'(by omega)
      rw [List.getElem_append_right hge]; simp only [B, List.getElem_drop]; congr 1; omega
    have h2 : C'[cycNext i] = C[0]'(by omega) := by
      have hlt0 : (cycNext i).val < A.length := by omega
      have hget : C'[cycNext i] = A[(cycNext i).val]'hlt0 := by
        change (A ++ B)[(cycNext i).val]'(cycNext i).isLt = _; exact List.getElem_append_left hlt0
      have hAcyc : A[(cycNext i).val]'hlt0 = A[0]'(by omega) := by congr 1
      have hA0 : A[0]'(by omega) = Q[0]'(by omega) := by
        have hlt_app : 0 < (A ++ [Q.getLast hQ_ne]).length := by rw [hA_sub]; omega
        have h1 : (A ++ [Q.getLast hQ_ne])[0]'hlt_app = A[0]'(by omega) := List.getElem_append_left (by omega)
        simpa [hA_sub] using h1.symm
      rw [hget, hAcyc, hA0, ← List.head_eq_getElem_zero]; exact hQ_hd
    rw [h1, h2]
    have h := hC.2.2 ⟨C.length - 1, by omega⟩
    have hc0 : (cycNext ⟨C.length - 1, by omega⟩ : Fin C.length).val = 0 := by
      simp only [cycNext]
      have : C.length - 1 + 1 = C.length := by omega
      rw [this, Nat.mod_self]
    simpa [hc0] using h
  · have hlt : i.val + 1 < C'.length := by omega
    have hcyc : (cycNext i).val = i.val + 1 := by simp [cycNext, Nat.mod_eq_of_lt hlt]
    simpa [hcyc] using List.isChain_iff_getElem.mp hC'_ch i.val hlt

/-- **Unified Crossover Splice (`cycle_crossover_at_0_d`)**:
Given a cycle `C` (`m = C.length`), `2 ≤ d` with `d + 1 < m`, a path `Q` (`Q.length ≥ 3`) from
`C[0]` to `C[d]` with internal vertices outside `C`, and a path `R` (`R.length ≥ 2`) from `C[1]`
to `C[d + 1]` with internal vertices outside `C` and disjoint from `Q`'s internal vertices:
splicing `Q.dropLast ++ (C.drop 1 |>.take d).reverse ++ R.tail.dropLast ++ C.drop (d + 1)`
produces a STRICTLY LONGER cycle `C'` (`C.length < C'.length`). -/
theorem cycle_crossover_at_0_d {G : SimpleGraph V} {C Q R : List V} (hC : IsCycleList G C)
    {d : ℕ} (hd2 : 2 ≤ d) (hd1m : d + 1 < C.length)
    (hQ_len : 3 ≤ Q.length) (hQ_nd : Q.Nodup) (hQ_ch : Q.IsChain G.Adj)
    (hQ_hd : Q.head (List.ne_nil_of_length_pos (by omega)) = C[0]'(by have := hC.1; omega))
    (hQ_lt : Q.getLast (List.ne_nil_of_length_pos (by omega)) = C[d]'(by omega))
    (hQ_int : ∀ (i : ℕ) (_ : 1 ≤ i) (hil : i + 1 < Q.length), Q[i]'(by omega) ∉ C)
    (hR_len : 2 ≤ R.length) (hR_nd : R.Nodup) (hR_ch : R.IsChain G.Adj)
    (hR_hd : R.head (List.ne_nil_of_length_pos (by omega)) = C[1]'(by omega))
    (hR_lt : R.getLast (List.ne_nil_of_length_pos (by omega)) = C[d + 1]'hd1m)
    (hR_int : ∀ (i : ℕ) (_ : 1 ≤ i) (hil : i + 1 < R.length), R[i]'(by omega) ∉ C)
    (hQR_disj : ∀ (i : ℕ) (_ : 1 ≤ i) (hil : i + 1 < Q.length)
      (j : ℕ) (_ : 1 ≤ j) (hjl : j + 1 < R.length), Q[i]'(by omega) ≠ R[j]'(by omega)) :
    ∃ C' : List V, IsCycleList G C' ∧ C.length < C'.length := by
  have h3 := hC.1
  have hQ_ne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hR_ne : R ≠ [] := List.ne_nil_of_length_pos (by omega)
  let A := Q.dropLast
  let M := ((C.drop 1).take d).reverse
  let S := R.tail.dropLast
  let D := C.drop (d + 1)
  let C' := A ++ M ++ S ++ D
  have hA_len : A.length = Q.length - 1 := List.length_dropLast
  have hM_len : M.length = d := by simp [M]; omega
  have hS_len : S.length = R.length - 2 := by simp [S]; omega
  have hD_len : D.length = C.length - (d + 1) := List.length_drop
  have hC'_len : C'.length = (Q.length - 1) + d + (R.length - 2) + (C.length - (d + 1)) := by
    simp only [C', List.length_append, hA_len, hM_len, hS_len, hD_len]
  have hA_sub : A ++ [Q.getLast hQ_ne] = Q := List.dropLast_append_getLast hQ_ne
  have hA_ne : A ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hM_ne : M ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hD_ne : D ≠ [] := List.ne_nil_of_length_pos (by omega)
  -- Element characterizations for `A`, `M`, `S`, `D`:
  have hM_get : ∀ t (ht : t < M.length), M[t] = C[d - t]'(by omega) := by
    intro t ht
    simp only [M, List.getElem_reverse, List.length_take, List.length_drop, List.getElem_take,
      List.getElem_drop]
    congr 1; omega
  have hM_mem_iff : ∀ x, x ∈ M ↔ ∃ (k : ℕ) (_ : 1 ≤ k) (hkd : k ≤ d), C[k]'(by omega) = x := by
    intro x; constructor
    · intro hx; obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      exact ⟨d - t, by omega, by omega, (hM_get t ht).symm⟩
    · rintro ⟨k, hk1, hkd, rfl⟩
      have hget := hM_get (d - k) (by omega)
      have hCk : C[d - (d - k)]'(by omega) = C[k]'(by omega) := by congr 1; omega
      rw [← hCk, ← hget]; exact List.getElem_mem _
  have hD_mem_iff : ∀ x, x ∈ D ↔ ∃ (k : ℕ) (_ : d + 1 ≤ k) (hkm : k < C.length), C[k]'hkm = x := by
    intro x; constructor
    · intro hx; obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      simp only [D, List.length_drop] at ht
      exact ⟨d + 1 + t, by omega, by omega, by simp [D]⟩
    · rintro ⟨k, hkd, hkm, rfl⟩
      have hget : D[k - (d + 1)]'(by rw [hD_len]; omega) = C[k] := by
        simp only [D, List.getElem_drop]; congr 1; omega
      rw [← hget]; exact List.getElem_mem _
  have hS_get : ∀ t (ht : t < S.length), S[t] = R[t + 1]'(by omega) := by
    intro t ht
    have h1 : S[t] = R.tail[t]'(by simp only [S, List.length_dropLast] at ht; omega) := by
      have hrt_ne : R.tail ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      have hsp : S ++ [R.tail.getLast hrt_ne] = R.tail := List.dropLast_append_getLast hrt_ne
      have hlt_app : t < (S ++ [R.tail.getLast hrt_ne]).length := by
        rw [hsp]; simp only [S, List.length_dropLast] at ht; omega
      have h2 : (S ++ [R.tail.getLast hrt_ne])[t]'hlt_app = S[t]'ht := List.getElem_append_left ht
      have h3 : (S ++ [R.tail.getLast hrt_ne])[t]'hlt_app =
          R.tail[t]'(by simp only [S, List.length_dropLast] at ht; omega) := by
        simp only [hsp]
      exact h2.symm.trans h3
    rw [h1, List.getElem_tail]
  have hS_notC : ∀ x ∈ S, x ∉ C := fun x hx => by
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
    rw [hS_get t ht]; exact hR_int (t + 1) (by omega) (by omega)
  have hA_mem : ∀ x ∈ A, x = C[0]'(by omega) ∨ ∃ (i : ℕ) (_ : 1 ≤ i) (hil : i + 1 < Q.length), Q[i]'(by omega) = x := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hAi : A[i] = Q[i]'(by omega) := by
      have hlt_app : i < (A ++ [Q.getLast hQ_ne]).length := by rw [hA_sub]; omega
      have h1 : (A ++ [Q.getLast hQ_ne])[i]'hlt_app = A[i]'hi := List.getElem_append_left hi
      simpa [hA_sub] using h1.symm
    rw [hAi]
    by_cases hi0 : i = 0
    · left; subst hi0; rw [← List.head_eq_getElem_zero]; exact hQ_hd
    · right; exact ⟨i, by omega, by omega, rfl⟩
  -- `Nodup` of each of the 4 blocks:
  have hA_nd : A.Nodup := by rw [← hA_sub] at hQ_nd; exact (List.nodup_append.mp hQ_nd).1
  have hM_nd : M.Nodup := List.nodup_reverse.mpr hC.2.1.drop.take
  have hS_nd : S.Nodup := by
    have hrt : R.tail.Nodup := hR_nd.tail
    have hsp := List.dropLast_append_getLast (List.ne_nil_of_length_pos (by simp; omega) : R.tail ≠ [])
    rw [← hsp] at hrt; exact (List.nodup_append.mp hrt).1
  have hD_nd : D.Nodup := hC.2.1.drop
  -- Pairwise disjointness among `A, M, S, D`:
  have hAM_disj : ∀ x ∈ A, x ∉ M := fun x hxA hxM => by
    obtain ⟨k, hk1, hkd, rfl⟩ := (hM_mem_iff x).mp hxM
    rcases hA_mem _ hxA with h0 | ⟨i, hi1, hil, hiq⟩
    · have := nodup_getElem_eq hC.2.1 (by omega) (by omega) h0; omega
    · exact hQ_int i hi1 hil (hiq.symm ▸ List.getElem_mem _)
  have hAS_disj : ∀ x ∈ A, x ∉ S := fun x hxA hxS => by
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hxS
    rw [hS_get t ht] at hxA
    rcases hA_mem _ hxA with h0 | ⟨i, hi1, hil, hiq⟩
    · exact hR_int (t + 1) (by omega) (by omega) (h0.symm ▸ List.getElem_mem _)
    · exact hQR_disj i hi1 hil (t + 1) (by omega) (by omega) hiq
  have hAD_disj : ∀ x ∈ A, x ∉ D := fun x hxA hxD => by
    obtain ⟨k, hkd, hkm, rfl⟩ := (hD_mem_iff x).mp hxD
    rcases hA_mem _ hxA with h0 | ⟨i, hi1, hil, hiq⟩
    · have := nodup_getElem_eq hC.2.1 hkm (by omega) h0; omega
    · exact hQ_int i hi1 hil (hiq.symm ▸ List.getElem_mem _)
  have hMS_disj : ∀ x ∈ M, x ∉ S := fun x hxM hxS => by
    obtain ⟨k, _, _, rfl⟩ := (hM_mem_iff x).mp hxM
    exact hS_notC _ hxS (List.getElem_mem _)
  have hMD_disj : ∀ x ∈ M, x ∉ D := fun x hxM hxD => by
    obtain ⟨k1, _, hk1d, rfl⟩ := (hM_mem_iff x).mp hxM
    obtain ⟨k2, hk2d, hk2m, heq⟩ := (hD_mem_iff _).mp hxD
    have := nodup_getElem_eq hC.2.1 hk2m (by omega) heq; omega
  have hSD_disj : ∀ x ∈ S, x ∉ D := fun x hxS hxD => by
    obtain ⟨k, _, _, rfl⟩ := (hD_mem_iff x).mp hxD
    exact hS_notC _ hxS (List.getElem_mem _)
  have hC'_nd : C'.Nodup := by
    dsimp only [C']
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hA_nd, hM_nd,
      fun x hx y hy hxy => hAM_disj x hx (hxy ▸ hy)⟩, hS_nd, fun x hx y hy hxy => ?_⟩, hD_nd,
      fun x hx y hy hxy => ?_⟩
    · rcases List.mem_append.mp hx with h | h
      · exact hAS_disj x h (hxy ▸ hy)
      · exact hMS_disj x h (hxy ▸ hy)
    · rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h1 | h1
        · exact hAD_disj x h1 (hxy ▸ hy)
        · exact hMD_disj x h1 (hxy ▸ hy)
      · exact hSD_disj x h (hxy ▸ hy)
  -- Chains for `A, M, S, D` and all boundary edges:
  have hA_ch : A.IsChain G.Adj := by rw [← hA_sub] at hQ_ch; exact (List.isChain_append.mp hQ_ch).1
  have hM_ch : M.IsChain G.Adj := by
    refine List.isChain_iff_getElem.mpr fun t ht => ?_
    rw [hM_get t (by omega), hM_get (t + 1) ht]
    have h := (hC.2.2 ⟨d - (t + 1), by omega⟩).symm
    have hcyc : (cycNext ⟨d - (t + 1), by omega⟩ : Fin C.length).val = d - t := by
      simp only [cycNext]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    simpa [hcyc] using h
  have hS_ch : S.IsChain G.Adj := by
    refine List.isChain_iff_getElem.mpr fun t ht => ?_
    rw [hS_get t (by omega), hS_get (t + 1) ht]
    exact List.isChain_iff_getElem.mp hR_ch (t + 1) (by omega)
  have hD_ch : D.IsChain G.Adj := by
    refine List.isChain_iff_getElem.mpr fun t ht => ?_
    simp only [D, List.length_drop] at ht; simp only [D, List.getElem_drop]
    have h := hC.2.2 ⟨d + 1 + t, by omega⟩
    have hcyc : (cycNext ⟨d + 1 + t, by omega⟩ : Fin C.length).val = d + 1 + (t + 1) := by
      simp only [cycNext]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    simpa [hcyc] using h
  have hM_hd : M.head hM_ne = C[d]'(by omega) := by
    rw [List.head_eq_getElem_zero, hM_get 0 (by omega)]; simp
  have hM_lt : M.getLast hM_ne = C[1]'(by omega) := by
    rw [List.getLast_eq_getElem, hM_get (M.length - 1) (by omega)]; congr 1; omega
  have hD_hd : D.head hD_ne = C[d + 1]'hd1m := by
    rw [List.head_eq_getElem_zero]; simp [D]
  -- Boundary `A.getLast — M.head`:
  have hAM_edge : G.Adj (A.getLast hA_ne) (M.head hM_ne) := by
    rw [hM_hd, ← hQ_lt]
    rw [← hA_sub] at hQ_ch
    exact (List.isChain_append.mp hQ_ch).2.2 (A.getLast hA_ne) (List.getLast?_eq_some_getLast hA_ne)
      (Q.getLast hQ_ne) rfl
  -- Chain of `(A ++ M) ++ (S ++ D)`:
  have hAM_ch : (A ++ M).IsChain G.Adj := by
    rw [List.isChain_append]; refine ⟨hA_ch, hM_ch, fun a ha b hb => ?_⟩
    rw [Option.some.inj (ha.symm.trans (List.getLast?_eq_some_getLast hA_ne)),
      Option.some.inj (hb.symm.trans (List.head?_eq_some_head hM_ne))]
    exact hAM_edge
  have hSD_ch : (S ++ D).IsChain G.Adj := by
    by_cases hS_empty : S = []
    · simpa [hS_empty] using hD_ch
    · have hS_pos : 0 < S.length := List.length_pos_of_ne_nil hS_empty
      rw [List.isChain_append]; refine ⟨hS_ch, hD_ch, fun a ha b hb => ?_⟩
      rw [Option.some.inj (ha.symm.trans (List.getLast?_eq_some_getLast hS_empty)),
        Option.some.inj (hb.symm.trans (List.head?_eq_some_head hD_ne)), hD_hd, ← hR_lt]
      rw [List.getLast_eq_getElem, hS_get (S.length - 1) (by omega), List.getLast_eq_getElem]
      have hlenR : S.length - 1 + 1 = R.length - 2 := by omega
      have hlenR2 : R.length - 2 + 1 = R.length - 1 := by omega
      have hch := List.isChain_iff_getElem.mp hR_ch (R.length - 2) (by omega)
      simpa [hlenR, hlenR2] using hch
  have hC'_ch : C'.IsChain G.Adj := by
    have hre : C' = (A ++ M) ++ (S ++ D) := by simp [C', List.append_assoc]
    rw [hre, List.isChain_append]
    refine ⟨hAM_ch, hSD_ch, fun a ha b hb => ?_⟩
    have ha' : a = C[1]'(by omega) := by
      have hgl : (A ++ M).getLast (by simp [hM_ne]) = M.getLast hM_ne := List.getLast_append_of_ne_nil _ hM_ne
      rw [Option.some.inj (ha.symm.trans (List.getLast?_eq_some_getLast (by simp [hM_ne]))), hgl, hM_lt]
    by_cases hS_empty : S = []
    · have hb' : b = C[d + 1]'hd1m := by
        have hhd : (S ++ D).head (by simp [hD_ne]) = D.head hD_ne := by simp [hS_empty]
        rw [Option.some.inj (hb.symm.trans (List.head?_eq_some_head (by simp [hD_ne]))), hhd, hD_hd]
      have hR2 : R.length = 2 := by
        have := congrArg List.length hS_empty; simp only [List.length_nil] at this; omega
      rw [ha', hb', ← hR_hd, ← hR_lt, List.head_eq_getElem_zero, List.getLast_eq_getElem]
      have hch := List.isChain_iff_getElem.mp hR_ch 0 (by omega)
      simpa [hR2] using hch
    · have hb' : b = R[1]'(by omega) := by
        have hhd : (S ++ D).head (by simp [hD_ne]) = S.head hS_empty := List.head_append_of_ne_nil hS_empty
        rw [Option.some.inj (hb.symm.trans (List.head?_eq_some_head (by simp [hD_ne]))), hhd,
          List.head_eq_getElem_zero, hS_get 0 (List.length_pos_of_ne_nil hS_empty)]
      rw [ha', hb', ← hR_hd, List.head_eq_getElem_zero]
      exact List.isChain_iff_getElem.mp hR_ch 0 (by omega)
  refine ⟨C', ⟨by omega, hC'_nd, fun i => ?_⟩, by omega⟩
  by_cases hlast : i.val + 1 = C'.length
  · have hcyc : (cycNext i).val = 0 := by simp [cycNext, hlast]
    have h1 : C'[i] = C[C.length - 1]'(by omega) := by
      have hge : (A ++ M ++ S).length ≤ i.val := by
        simp only [List.length_append, hA_len, hM_len, hS_len]; omega
      change (A ++ M ++ S ++ D)[i.val]'i.isLt = C[C.length - 1]'(by omega)
      rw [List.getElem_append_right hge]; simp only [D, List.getElem_drop]; congr 1
      simp only [List.length_append, hA_len, hM_len, hS_len]; omega
    have h2 : C'[cycNext i] = C[0]'(by omega) := by
      have hlt0 : (cycNext i).val < A.length := by omega
      have hre : C' = A ++ (M ++ S ++ D) := by simp [C', List.append_assoc]
      have hget : C'[cycNext i] = A[(cycNext i).val]'hlt0 := by
        have hlt_app : (cycNext i).val < (A ++ (M ++ S ++ D)).length := by rw [← hre]; exact (cycNext i).isLt
        have h1 : (A ++ (M ++ S ++ D))[(cycNext i).val]'hlt_app = A[(cycNext i).val]'hlt0 :=
          List.getElem_append_left hlt0
        simpa [hre] using h1
      have hAcyc : A[(cycNext i).val]'hlt0 = A[0]'(by omega) := by congr 1
      have hA0 : A[0]'(by omega) = Q[0]'(by omega) := by
        have hlt_app : 0 < (A ++ [Q.getLast hQ_ne]).length := by rw [hA_sub]; omega
        have h1 : (A ++ [Q.getLast hQ_ne])[0]'hlt_app = A[0]'(by omega) := List.getElem_append_left (by omega)
        simpa [hA_sub] using h1.symm
      rw [hget, hAcyc, hA0, ← List.head_eq_getElem_zero]; exact hQ_hd
    rw [h1, h2]
    have h := hC.2.2 ⟨C.length - 1, by omega⟩
    have hc0 : (cycNext ⟨C.length - 1, by omega⟩ : Fin C.length).val = 0 := by
      simp only [cycNext]
      have : C.length - 1 + 1 = C.length := by omega
      rw [this, Nat.mod_self]
    simpa [hc0] using h
  · have hlt : i.val + 1 < C'.length := by omega
    have hcyc : (cycNext i).val = i.val + 1 := by simp [cycNext, Nat.mod_eq_of_lt hlt]
    simpa [hcyc] using List.isChain_iff_getElem.mp hC'_ch i.val hlt

/-- Helper: concatenate two fan paths `F_a, F_b` (both starting at `x`, pairwise meeting only at `x`,
meeting `C` only at their endpoints `u_a, u_b`) into a simple path `Q = F_a.reverse ++ F_b.tail`
from `u_a` to `u_b` of length `≥ 3` with all internal vertices outside `C`. -/
theorem fan_pair_path {G : SimpleGraph V} {C Fa Fb : List V} {x : V} (hxC : x ∉ C)
    (hFa_len : 2 ≤ Fa.length) (hFb_len : 2 ≤ Fb.length)
    (hFa_nd : Fa.Nodup) (hFb_nd : Fb.Nodup)
    (hFa_ch : Fa.IsChain G.Adj) (hFb_ch : Fb.IsChain G.Adj)
    (hFa_hd : Fa.head (List.ne_nil_of_length_pos (by omega)) = x)
    (hFb_hd : Fb.head (List.ne_nil_of_length_pos (by omega)) = x)
    (hFa_onlyC : ∀ w ∈ Fa, w ∈ C → w = Fa.getLast (List.ne_nil_of_length_pos (by omega)))
    (hFb_onlyC : ∀ w ∈ Fb, w ∈ C → w = Fb.getLast (List.ne_nil_of_length_pos (by omega)))
    (hdisj : ∀ w ∈ Fa, w ∈ Fb → w = x) :
    let Q := Fa.reverse ++ Fb.tail
    3 ≤ Q.length ∧ Q.Nodup ∧ Q.IsChain G.Adj ∧
    Q.head (List.ne_nil_of_length_pos (by simp [Q]; omega)) = Fa.getLast (List.ne_nil_of_length_pos (by omega)) ∧
    Q.getLast (List.ne_nil_of_length_pos (by simp [Q]; omega)) = Fb.getLast (List.ne_nil_of_length_pos (by omega)) ∧
    (∀ (i : ℕ) (_ : 1 ≤ i) (hil : i + 1 < Q.length), Q[i]'(by omega) ∉ C) := by
  have hFa_ne : Fa ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hFb_ne : Fb ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hFbt_ne : Fb.tail ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  let Q := Fa.reverse ++ Fb.tail
  change 3 ≤ Q.length ∧ Q.Nodup ∧ Q.IsChain G.Adj ∧
    Q.head (List.ne_nil_of_length_pos (by simp [Q]; omega)) = Fa.getLast (List.ne_nil_of_length_pos (by omega)) ∧
    Q.getLast (List.ne_nil_of_length_pos (by simp [Q]; omega)) = Fb.getLast (List.ne_nil_of_length_pos (by omega)) ∧
    (∀ (i : ℕ) (_ : 1 ≤ i) (hil : i + 1 < Q.length), Q[i]'(by omega) ∉ C)
  have hQ_len : Q.length = Fa.length + (Fb.length - 1) := by simp [Q]
  have hQ_ne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hQ_nd : Q.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr hFa_nd, hFb_nd.tail, fun a ha b hb hab => ?_⟩
    subst hab
    have hax : a = x := hdisj a (List.mem_reverse.mp ha) (List.mem_of_mem_tail hb)
    cases hfb : Fb with
    | nil => exact hFb_ne hfb
    | cons y ys =>
      rw [hfb, List.nodup_cons] at hFb_nd
      have hyx : y = x := by simpa [hfb] using hFb_hd
      rw [hfb, List.tail_cons, hax, ← hyx] at hb
      exact hFb_nd.1 hb
  have hQ_ch : Q.IsChain G.Adj := by
    have hFr_ch : Fa.reverse.IsChain G.Adj := List.isChain_reverse.mpr (hFa_ch.imp fun _ _ h => h.symm)
    cases hfb : Fb with
    | nil => exact (hFb_ne hfb).elim
    | cons y ys =>
      cases ys with
      | nil => simp [hfb] at hFb_len
      | cons z zs =>
        rw [hfb, List.isChain_cons_cons] at hFb_ch
        have hyx : y = x := by simpa [hfb] using hFb_hd
        rw [show Q = Fa.reverse ++ (z :: zs) by simp [Q, hfb], List.isChain_append]
        refine ⟨hFr_ch, hFb_ch.2, fun a ha b hb => ?_⟩
        have ha' : a = x := by
          have := Option.some.inj (ha.symm.trans (List.getLast?_eq_some_getLast (by simp [hFa_ne])))
          rw [this, List.getLast_reverse, hFa_hd]
        have hb' : b = z := Option.some.inj (hb.symm.trans rfl)
        rw [ha', hb', ← hyx]; exact hFb_ch.1
  have hQ_hd : Q.head hQ_ne = Fa.getLast hFa_ne := by
    rw [List.head_append_of_ne_nil (by simp [hFa_ne]), List.head_reverse]
  have hQ_lt : Q.getLast hQ_ne = Fb.getLast hFb_ne := by
    rw [List.getLast_append_of_ne_nil _ hFbt_ne, List.getLast_eq_getElem, List.getLast_eq_getElem,
      List.getElem_tail]
    congr 1; simp; omega
  refine ⟨by omega, hQ_nd, hQ_ch, hQ_hd, hQ_lt, fun i hi1 hil hmemC => ?_⟩
  by_cases hlt : i < Fa.length
  · have hget : Q[i] = Fa.reverse[i]'(by rw [List.length_reverse]; omega) :=
      List.getElem_append_left (as := Fa.reverse) (bs := Fb.tail) (by rw [List.length_reverse]; omega)
    rw [hget] at hmemC
    have hmem_Fa : Fa.reverse[i]'(by rw [List.length_reverse]; omega) ∈ Fa := List.mem_reverse.mp (List.getElem_mem _)
    have heq := hFa_onlyC _ hmem_Fa hmemC
    have hget0 : Fa.reverse[0]'(by rw [List.length_reverse]; omega) = Fa.getLast hFa_ne := by
      rw [← List.head_eq_getElem_zero (hl := List.reverse_ne_nil_iff.mpr hFa_ne), List.head_reverse]
    have := nodup_getElem_eq (List.nodup_reverse.mpr hFa_nd) (by rw [List.length_reverse]; omega)
      (by rw [List.length_reverse]; omega) (heq.trans hget0.symm)
    omega
  · have hget : Q[i] = Fb.tail[i - Fa.length]'(by simp; omega) := by
      have hlen_le : Fa.reverse.length ≤ i := by rw [List.length_reverse]; omega
      change (Fa.reverse ++ Fb.tail)[i]'(by rw [List.length_append, List.length_reverse]; simp; omega) = _
      rw [List.getElem_append_right hlen_le]
      congr 1; rw [List.length_reverse]
    rw [hget, List.getElem_tail] at hmemC
    have heq := hFb_onlyC _ (List.getElem_mem _) hmemC
    rw [List.getLast_eq_getElem] at heq
    have := nodup_getElem_eq hFb_nd (by omega) (by omega) heq
    omega

/-- **Unconditional Chvátal–Erdős Theorem (1972) (`chvatal_erdos_hamiltonian`)**:
Every finite `k`-connected graph `G` on `n ≥ 3` vertices with `α(G) ≤ k` is Hamiltonian. -/
theorem chvatal_erdos_hamiltonian (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hn : 3 ≤ Fintype.card V) (hconn : IsKConnected G k)
    (halpha : ∀ I : Finset V, IsIndepFinset G I → I.card ≤ k) :
    G.IsHamiltonian := by
  classical
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  -- Handle `k ≤ 1` directly (`k = 0` impossible; `k = 1` forces `G` complete → Hamiltonian).
  by_cases hk1 : k ≤ 1
  · have hcomp : ∀ u v : V, u ≠ v → G.Adj u v := by
      intro u v huv
      by_contra hna
      have hI : IsIndepFinset G ({u, v} : Finset V) := by
        intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact G.loopless.irrefl _ hab
        · exact hna hab
        · exact hna hab.symm
        · exact G.loopless.irrefl _ hab
      have hle := halpha {u, v} hI
      rw [Finset.card_pair huv] at hle; omega
    exact isHamiltonian_of_complete hn hcomp
  have hk2 : 2 ≤ k := by omega
  -- Pick a longest cycle `C` (`3 ≤ C.length ≤ |V|`).
  let cycLens : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun m =>
    ∃ C : List V, IsCycleList G C ∧ C.length = m
  have hex3 : ∃ m ∈ cycLens, 3 ≤ m := by
    obtain ⟨C, hC, hlen⟩ := exists_cycle_length_ge_minDeg_add_one hk2 (hconn.min_degree)
    have hleV : C.length ≤ Fintype.card V := by
      have := List.toFinset_card_of_nodup hC.2.1
      have hcard := Finset.card_le_univ C.toFinset
      rw [this] at hcard; exact hcard
    exact ⟨C.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), C, hC, rfl⟩, by omega⟩
  obtain ⟨m0, hm0_mem, _⟩ := hex3
  let m := cycLens.max' ⟨m0, hm0_mem⟩
  have hm_mem : m ∈ cycLens := Finset.max'_mem cycLens ⟨m0, hm0_mem⟩
  have hm_max : ∀ C' : List V, IsCycleList G C' → C'.length ≤ m := by
    intro C' hC'
    have hleV : C'.length ≤ Fintype.card V := by
      have := List.toFinset_card_of_nodup hC'.2.1
      have hcard := Finset.card_le_univ C'.toFinset
      rw [this] at hcard; exact hcard
    exact Finset.le_max' cycLens C'.length (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), C', hC', rfl⟩)
  obtain ⟨C, hC, hC_len⟩ := (Finset.mem_filter.mp hm_mem).2
  by_cases hspan : C.length = Fintype.card V
  · exact hC.isHamiltonian hspan
  -- Otherwise `C.length < Fintype.card V`; pick `x ∉ C` and apply the Fan Lemma!
  have hex_x : ∃ x : V, x ∉ C := by
    by_contra hall; push Not at hall
    have : C.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v => List.mem_toFinset.mpr (hall v)
    have hcard := congrArg Finset.card this
    rw [List.toFinset_card_of_nodup hC.2.1, Finset.card_univ] at hcard
    exact hspan hcard
  obtain ⟨x, hxC⟩ := hex_x
  have hC_card : C.toFinset.card = C.length := List.toFinset_card_of_nodup hC.2.1
  let r := min k C.length
  have hr_le_k : r ≤ k := min_le_left _ _
  have hr_le_C : r ≤ C.toFinset.card := by rw [hC_card]; exact min_le_right _ _
  obtain ⟨F, hF_ne, hF_len, hF_nd, hF_ch, hF_hd, hF_lt, hF_onlyC, hF_disj⟩ :=
    fan_lemma G (hconn.mono hr_le_k) (fun h => hxC (List.mem_toFinset.mp h)) hr_le_C
  -- Map each fan path `F i` to its endpoint index `idx i : Fin C.length`.
  have hidx_ex : ∀ i : Fin r, ∃ t : Fin C.length, C[t] = (F i).getLast (hF_ne i) := fun i => by
    obtain ⟨t, ht, heq⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hF_lt i))
    exact ⟨⟨t, ht⟩, heq⟩
  choose idx hidx using hidx_ex
  have hidx_inj : Function.Injective idx := fun i j h => by
    by_contra hij
    have hsame : (F i).getLast (hF_ne i) = (F j).getLast (hF_ne j) := (hidx i).symm.trans ((congrArg (fun t : Fin C.length => C[t]) h).trans (hidx j))
    have hx_eq := hF_disj i j hij _ (List.getLast_mem (hF_ne i)) (hsame ▸ List.getLast_mem (hF_ne j))
    exact hxC (hx_eq ▸ List.mem_toFinset.mp (hF_lt i))
  -- No two fan paths can land at consecutive vertices `t` and `cycNext t` of `C`!
  have hno_consec : ∀ i j : Fin r, idx j ≠ cycNext (idx i) := by
    intro i j heq
    have hij : i ≠ j := fun h => by
      subst h; exact cycNext_ne_self (by have := hC.1; omega) (idx i) heq.symm
    let Crot := C.rotate (idx i).val
    have hCrot : IsCycleList G Crot := hC.rotate (idx i).val
    have hCrot_len : Crot.length = C.length := List.length_rotate C _
    have hCrot_0 : Crot[0]'(by have := hC.1; omega) = (F i).getLast (hF_ne i) := by
      simp only [Crot, List.getElem_rotate, zero_add, Nat.mod_eq_of_lt (idx i).isLt]; exact hidx i
    have hCrot_1 : Crot[1]'(by have := hC.1; omega) = (F j).getLast (hF_ne j) := by
      simp only [Crot, List.getElem_rotate]
      have h1 : (1 + (idx i).val) % C.length = (cycNext (idx i)).val := by simp [cycNext, add_comm]
      have h2 : C[(1 + (idx i).val) % C.length]'(Nat.mod_lt _ (by have := hC.1; omega)) = C[idx j] := by
        congr 1; rw [h1, ← heq]
      exact h2.trans (hidx j)
    have hQ := fan_pair_path (C := Crot) (by rwa [List.mem_rotate]) (hF_len i) (hF_len j)
      (hF_nd i) (hF_nd j) (hF_ch i) (hF_ch j) (hF_hd i) (hF_hd j)
      (fun w hw hwc => hF_onlyC i w hw (List.mem_toFinset.mpr ((List.mem_rotate).mp hwc)))
      (fun w hw hwc => hF_onlyC j w hw (List.mem_toFinset.mpr ((List.mem_rotate).mp hwc)))
      (hF_disj i j hij)
    obtain ⟨hQ3, hQnd, hQch, hQhd, hQlt, hQint⟩ := hQ
    obtain ⟨C', hC', hgt⟩ := cycle_replace_arc_at_0_d hCrot (d := 1) le_rfl (by have := hC.1; omega)
      hQ3 hQnd hQch (hQhd.trans hCrot_0.symm) (hQlt.trans hCrot_1.symm) hQint
    have hle := hm_max C' hC'
    omega
  -- Consequently `k ≤ C.length` (otherwise `r = C.length` forces every vertex of `C` to be hit, including `0` and `1`!).
  have hk_le_C : k ≤ C.length := by
    by_contra hlt; push Not at hlt
    have hr_eq : r = C.length := min_eq_right (by omega)
    have hsurj : Function.Surjective idx := by
      have hcard_img : (Finset.univ.image idx).card = Fintype.card (Fin C.length) := by
        rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin,
          Fintype.card_fin, hr_eq]
      have huniv : Finset.univ.image idx = Finset.univ := Finset.eq_univ_of_card _ hcard_img
      intro t; rcases Finset.mem_image.mp (huniv ▸ Finset.mem_univ t) with ⟨i, _, hi⟩; exact ⟨i, hi⟩
    obtain ⟨i0, hi0⟩ := hsurj ⟨0, by have := hC.1; omega⟩
    obtain ⟨i1, hi1⟩ := hsurj (cycNext ⟨0, by have := hC.1; omega⟩)
    exact hno_consec i0 i1 (hi1.trans (by rw [hi0]))
  have hr_eq_k : r = k := min_eq_left hk_le_C
  -- Define `v i := C[cycNext (idx i)]` and prove `{x} ∪ {v i | i : Fin r}` is an independent set of size `k + 1`!
  let v : Fin r → V := fun i => C[cycNext (idx i)]
  have hv_inj : Function.Injective v := fun i j h =>
    hidx_inj (cycNext_injective (Fin.ext (nodup_getElem_eq hC.2.1 (cycNext (idx i)).isLt (cycNext (idx j)).isLt h)))
  have hv_ne_x : ∀ i : Fin r, v i ≠ x := fun i h => hxC (h ▸ List.getElem_mem _)
  -- Neither `G.Adj x (v i)` nor `G.Adj (v i) (v j)` (`i ≠ j`) can hold!
  have hno_xv : ∀ i : Fin r, ¬G.Adj x (v i) := by
    intro i hadj
    let Crot := C.rotate (idx i).val
    have hCrot : IsCycleList G Crot := hC.rotate (idx i).val
    have hCrot_len : Crot.length = C.length := List.length_rotate C _
    have hCrot_0 : Crot[0]'(by have := hC.1; omega) = (F i).getLast (hF_ne i) := by
      simp only [Crot, List.getElem_rotate, zero_add, Nat.mod_eq_of_lt (idx i).isLt]; exact hidx i
    have hCrot_1 : Crot[1]'(by have := hC.1; omega) = v i := by
      simp only [Crot, List.getElem_rotate, v]
      congr 1; simp [cycNext, add_comm]
    -- Path `Q := (F i).reverse ++ [v i]` from `Crot[0]` to `Crot[1]` of length `≥ 3`!
    let Q := (F i).reverse ++ [v i]
    have hQ_len : 3 ≤ Q.length := by have := hF_len i; simp [Q]; omega
    have hv_not_Fi : v i ∉ F i := by
      intro hm
      have heq := hF_onlyC i (v i) hm (List.mem_toFinset.mpr (List.getElem_mem _))
      have := nodup_getElem_eq hC.2.1 (cycNext (idx i)).isLt (idx i).isLt (heq.trans (hidx i).symm)
      exact cycNext_ne_self (by have := hC.1; omega) (idx i) (Fin.ext this)
    have hQ_nd : Q.Nodup := List.nodup_append.mpr
      ⟨List.nodup_reverse.mpr (hF_nd i), List.nodup_singleton _,
       fun a ha b hb hab => by
         subst hab; rw [List.mem_singleton] at hb; subst hb
         exact hv_not_Fi (List.mem_reverse.mp ha)⟩
    have hQ_ch : Q.IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨List.isChain_reverse.mpr ((hF_ch i).imp fun _ _ h => h.symm), List.isChain_singleton _,
        fun a ha b hb => ?_⟩
      have ha' : a = x := by
        have := Option.some.inj (ha.symm.trans (List.getLast?_eq_some_getLast (by simp [hF_ne i])))
        rw [this, List.getLast_reverse, hF_hd i]
      have hb' : b = v i := Option.some.inj (hb.symm.trans rfl)
      rw [ha', hb']; exact hadj
    have hQ_hd : Q.head (List.ne_nil_of_length_pos (by omega)) = Crot[0]'(by omega) := by
      rw [List.head_append_of_ne_nil (by simp [hF_ne i]), List.head_reverse, hCrot_0]
    have hQ_lt : Q.getLast (List.ne_nil_of_length_pos (by omega)) = Crot[1]'(by omega) := by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton, hCrot_1]
    have hQ_int : ∀ (t : ℕ) (_ : 1 ≤ t) (htl : t + 1 < Q.length), Q[t]'(by omega) ∉ Crot := by
      intro t ht1 htl hmem
      have htF : t < (F i).length := by simp [Q] at htl; omega
      have hget : Q[t] = (F i).reverse[t]'(by rw [List.length_reverse]; omega) :=
        List.getElem_append_left (as := (F i).reverse) (bs := [v i]) (by rw [List.length_reverse]; omega)
      rw [hget] at hmem
      have hmC : (F i).reverse[t]'(by rw [List.length_reverse]; omega) ∈ C := (List.mem_rotate).mp hmem
      have heq := hF_onlyC i _ (List.mem_reverse.mp (List.getElem_mem _)) (List.mem_toFinset.mpr hmC)
      have h0 : (F i).reverse[0]'(by rw [List.length_reverse]; omega) = (F i).getLast (hF_ne i) := by
        rw [← List.head_eq_getElem_zero (hl := List.reverse_ne_nil_iff.mpr (hF_ne i)), List.head_reverse]
      have := nodup_getElem_eq (List.nodup_reverse.mpr (hF_nd i)) (by rw [List.length_reverse]; omega)
        (by rw [List.length_reverse]; omega) (heq.trans h0.symm)
      omega
    obtain ⟨C', hC', hgt⟩ := cycle_replace_arc_at_0_d hCrot (d := 1) le_rfl (by have := hC.1; omega)
      hQ_len hQ_nd hQ_ch hQ_hd hQ_lt hQ_int
    have hle := hm_max C' hC'
    omega
  have hno_vv : ∀ i j : Fin r, i ≠ j → ¬G.Adj (v i) (v j) := by
    intro i j hij hadj
    let Crot := C.rotate (idx i).val
    have hCrot : IsCycleList G Crot := hC.rotate (idx i).val
    have hCrot_len : Crot.length = C.length := List.length_rotate C _
    let d := ((idx j).val + C.length - (idx i).val) % C.length
    have hd_lt : d < C.length := Nat.mod_lt _ (by have := hC.1; omega)
    have hd_rot : (d + (idx i).val) % C.length = (idx j).val := by
      have hi_lt := (idx i).isLt; have hj_lt := (idx j).isLt
      by_cases hle : (idx i).val ≤ (idx j).val
      · have hd_eq : d = (idx j).val - (idx i).val := by
          dsimp only [d]; rw [show (idx j).val + C.length - (idx i).val = ((idx j).val - (idx i).val) + C.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hd_eq, Nat.sub_add_cancel hle, Nat.mod_eq_of_lt hj_lt]
      · have hd_eq : d = (idx j).val + C.length - (idx i).val := by
          dsimp only [d]; exact Nat.mod_eq_of_lt (by omega)
        rw [hd_eq, show (idx j).val + C.length - (idx i).val + (idx i).val = (idx j).val + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
    have hd_ne0 : d ≠ 0 := fun h => hij (hidx_inj (Fin.ext (by
      rw [h, zero_add, Nat.mod_eq_of_lt (idx i).isLt] at hd_rot; exact hd_rot)))
    have hd_ne1 : d ≠ 1 := fun h => hno_consec i j (Fin.ext (by
      rw [h, add_comm] at hd_rot; exact hd_rot.symm))
    have hd_ne_last : d + 1 ≠ C.length := fun h => hno_consec j i (Fin.ext (by
      simp only [cycNext]
      have : (idx j).val + 1 = ((d + (idx i).val) % C.length) + 1 := by rw [hd_rot]
      rw [this, Nat.mod_add_mod]
      have h1 : d + (idx i).val + 1 = (idx i).val + C.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (idx i).isLt]))
    have hd2 : 2 ≤ d := by omega
    have hd1m : d + 1 < Crot.length := by omega
    have hCrot_0 : Crot[0]'(by omega) = (F i).getLast (hF_ne i) := by
      simp only [Crot, List.getElem_rotate, zero_add, Nat.mod_eq_of_lt (idx i).isLt]; exact hidx i
    have hCrot_1 : Crot[1]'(by omega) = v i := by
      simp only [Crot, List.getElem_rotate, v]; congr 1; simp [cycNext, add_comm]
    have hCrot_d : Crot[d]'(by omega) = (F j).getLast (hF_ne j) := by
      simp only [Crot, List.getElem_rotate]
      have : C[(d + (idx i).val) % C.length]'(Nat.mod_lt _ (by have := hC.1; omega)) = C[idx j] := by
        congr 1
      exact this.trans (hidx j)
    have hCrot_d1 : Crot[d + 1]'hd1m = v j := by
      simp only [Crot, List.getElem_rotate, v]; congr 1
      simp only [cycNext]
      rw [← hd_rot, Nat.mod_add_mod]; congr 1; omega
    obtain ⟨hQ3, hQnd, hQch, hQhd, hQlt, hQint⟩ :=
      fan_pair_path (C := Crot) (by rwa [List.mem_rotate]) (hF_len i) (hF_len j)
        (hF_nd i) (hF_nd j) (hF_ch i) (hF_ch j) (hF_hd i) (hF_hd j)
        (fun w hw hwc => hF_onlyC i w hw (List.mem_toFinset.mpr ((List.mem_rotate).mp hwc)))
        (fun w hw hwc => hF_onlyC j w hw (List.mem_toFinset.mpr ((List.mem_rotate).mp hwc)))
        (hF_disj i j hij)
    let R : List V := [v i, v j]
    have hR_nd : R.Nodup := by
      simp only [R, List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil, not_false_eq_true, and_true]
      exact fun h => hij (hv_inj h)
    have hR_ch : R.IsChain G.Adj := by simp [R, hadj]
    obtain ⟨C', hC', hgt⟩ := cycle_crossover_at_0_d hCrot hd2 hd1m
      hQ3 hQnd hQch (hQhd.trans hCrot_0.symm) (hQlt.trans hCrot_d.symm) hQint
      (by simp [R]) hR_nd hR_ch (by simp [R, hCrot_1]) (by simp [R, hCrot_d1])
      (fun t ht1 htl => by simp [R] at htl; omega)
      (fun _ _ _ t ht1 htl => by simp [R] at htl; omega)
    have hle := hm_max C' hC'
    omega
  -- Contradiction with `halpha`: `I := insert x (Finset.univ.image v)` is independent of size `k + 1`!
  let I : Finset V := insert x (Finset.univ.image v)
  have hI_ind : IsIndepFinset G I := by
    intro a ha b hb hab
    simp only [I, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    rcases ha with rfl | ⟨i, rfl⟩ <;> rcases hb with rfl | ⟨j, rfl⟩
    · exact G.loopless.irrefl _ hab
    · exact hno_xv j hab
    · exact hno_xv i hab.symm
    · by_cases hij : i = j
      · subst hij; exact G.loopless.irrefl _ hab
      · exact hno_vv i j hij hab
  have hx_not_img : x ∉ Finset.univ.image v := by
    intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact hv_ne_x i hi
  have hI_card : I.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hx_not_img, Finset.card_image_of_injective _ hv_inj,
      Finset.card_univ, Fintype.card_fin, hr_eq_k]
  have hle := halpha I hI_ind
  omega

/-- **Unconditional Chvátal–Erdős Toughness Envelope (`chvatal_erdos_nonham_toughness_bound_uncond`)**:
Removes the external `hce` hypothesis from `BBVRigidity.chvatal_erdos_nonham_toughness_bound`!
Every non-Hamiltonian `t`-tough graph on `n ≥ 3` vertices satisfies `t ≤ chvatalErdosEnvelope n`. -/
theorem chvatal_erdos_nonham_toughness_bound_uncond {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℚ} (hn : 3 ≤ Fintype.card V) (hnh : ¬G.IsHamiltonian) (htough : IsTough G t) :
    t ≤ chvatalErdosEnvelope (Fintype.card V) := by
  classical
  apply chvatal_erdos_nonham_toughness_bound hn _ htough
  by_cases hconn : G.Connected
  · right
    -- Every non-Hamiltonian graph is NOT complete, so it has a separating set of size `≤ n - 2`.
    have hnot_comp : ∃ u v : V, u ≠ v ∧ ¬G.Adj u v := by
      by_contra hall; push Not at hall
      exact hnh (isHamiltonian_of_complete hn hall)
    obtain ⟨u, v, huv, hnuv⟩ := hnot_comp
    have hex_sep : ∃ S : Finset V, IsSeparatingSet G S ∧ S.card ≤ Fintype.card V - 2 := by
      refine ⟨({u, v} : Finset V)ᶜ, ?_, ?_⟩
      · have hI : IsIndepFinset G ({u, v} : Finset V) := by
          intro a ha b hb hab
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact G.loopless.irrefl _ hab
          · exact hnuv hab
          · exact hnuv hab.symm
          · exact G.loopless.irrefl _ hab
        unfold IsSeparatingSet
        rw [compAfterDelete_compl_indep hI, Finset.card_pair huv]
      · rw [Finset.card_compl, Finset.card_pair huv]
    -- Take a MINIMUM separating set `S` (size `k := S.card`, `1 ≤ k ≤ n - 2`), so `G` is `k`-connected!
    let sepSizes : Finset ℕ := (Finset.range (Fintype.card V)).filter fun k =>
      ∃ S : Finset V, IsSeparatingSet G S ∧ S.card = k
    have hsep_ne : sepSizes.Nonempty := by
      obtain ⟨S, hS, hSle⟩ := hex_sep
      exact ⟨S.card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), S, hS, rfl⟩⟩
    let k := sepSizes.min' hsep_ne
    have hk_mem : k ∈ sepSizes := Finset.min'_mem sepSizes hsep_ne
    obtain ⟨S, hS_sep, hS_card⟩ := (Finset.mem_filter.mp hk_mem).2
    have hk_min : ∀ S' : Finset V, IsSeparatingSet G S' → k ≤ S'.card := fun S' hS' => by
      have hlt : S'.card < Fintype.card V := by
        by_contra hge
        have huniv : S' = Finset.univ := Finset.eq_univ_of_card _ (by
          have := Finset.card_le_univ S'; omega)
        have hemp : IsEmpty ↑(S' : Set V)ᶜ := by rw [huniv]; simp
        have h0 : compAfterDelete G S' = 0 := by
          unfold compAfterDelete numComponents
          rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
          exact ⟨fun c => hemp.false c.nonempty_supp.some⟩
        unfold IsSeparatingSet at hS'; omega
      exact Finset.min'_le sepSizes S'.card (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, S', hS', rfl⟩)
    have hk_le : k ≤ Fintype.card V - 2 := by
      obtain ⟨S₀, hS₀, hS₀le⟩ := hex_sep; exact (hk_min S₀ hS₀).trans hS₀le
    have hk_ge1 : 1 ≤ k := by
      by_contra h0
      have hS_emp : S = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hS_emp] at hS_sep
      have h1 : compAfterDelete G ∅ = 1 := by
        unfold compAfterDelete
        have e : G.induce ((∅ : Finset V) : Set V)ᶜ ≃g G :=
          { toFun := Subtype.val, invFun := fun v => ⟨v, by simp⟩,
            left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
        rw [show numComponents (G.induce ((∅ : Finset V) : Set V)ᶜ) = numComponents G from
          Nat.card_congr e.connectedComponentEquiv]
        exact numComponents_eq_one_of_connected hconn
      unfold IsSeparatingSet at hS_sep; omega
    have hGk : IsKConnected G k := by
      refine ⟨by omega, fun S' hS' => ?_⟩
      have hne_comp : (S' : Set V)ᶜ.Nonempty := by
        have hlt : S'.card < Fintype.card V := by omega
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have huniv : S' = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x => by
          by_contra hx; exact Set.eq_empty_iff_forall_notMem.mp hemp x hx
        rw [huniv, Finset.card_univ] at hlt; omega
      haveI : Nonempty ↑(S' : Set V)ᶜ := hne_comp.to_subtype
      have hpos : 0 < compAfterDelete G S' := by
        unfold compAfterDelete
        rw [numComponents_eq_fintype_card, Fintype.card_pos_iff]
        exact ⟨(G.induce (S' : Set V)ᶜ).connectedComponentMk (Classical.arbitrary _)⟩
      have hlt2 : compAfterDelete G S' < 2 := by
        by_contra hge2; exact absurd (hk_min S' (by unfold IsSeparatingSet; omega)) (by omega)
      exact connected_of_numComponents_eq_one (by unfold compAfterDelete at hpos hlt2; omega)
    -- By unconditional Chvátal–Erdős, `¬G.IsHamiltonian` + `IsKConnected G k` yields an independent set `I` with `k + 1 ≤ I.card`!
    have hex_I : ∃ I : Finset V, IsIndepFinset G I ∧ k + 1 ≤ I.card := by
      by_contra hall; push Not at hall
      exact hnh (chvatal_erdos_hamiltonian G k hn hGk fun I hI => by have := hall I hI; omega)
    obtain ⟨I, hI, hIge⟩ := hex_I
    exact ⟨S, I, hS_sep, by omega, by omega, hI, by omega⟩
  · exact Or.inl hconn

end ChvatalErdos

/-! ## Section 3: Unconditional Exact Upper Bounds for `n = 3, 4, 5, 6, 7, 8, 9` -/

section SmallOrderUpperBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: if every `x ∈ X` (`X ∩ S = ∅`) has all its neighbors inside `S`, and some `y ∉ S ∪ X`,
then `G - S` has at least `|X| + 1` connected components. -/
theorem compAfterDelete_ge_of_isolated_and_other {G : SimpleGraph V}
    {S X : Finset V} (hdisj : Disjoint X S)
    (hisol : ∀ x ∈ X, ∀ w : V, G.Adj x w → w ∈ S)
    {y : V} (hyS : y ∉ S) (hyX : y ∉ X) :
    X.card + 1 ≤ compAfterDelete G S := by
  classical
  let H := G.induce (S : Set V)ᶜ
  let f : ↑(S : Set V)ᶜ → Option V := fun v => if v.1 ∈ X then some v.1 else none
  have hadj_eq : ∀ u v : ↑(S : Set V)ᶜ, H.Adj u v → f u = f v := by
    intro u v huv
    have huX : u.1 ∉ X := fun h => v.2 (hisol u.1 h v.1 huv)
    have hvX : v.1 ∉ X := fun h => u.2 (hisol v.1 h u.1 huv.symm)
    simp [f, huX, hvX]
  have hle := card_image_le_numComponents_of_adj_eq f hadj_eq
  have hsub : insert (none : Option V) (X.image some) ⊆ Finset.univ.image f := by
    intro o ho
    rcases Finset.mem_insert.mp ho with rfl | hmem
    · exact Finset.mem_image.mpr ⟨⟨y, hyS⟩, Finset.mem_univ _, by simp [f, hyX]⟩
    · rcases Finset.mem_image.mp hmem with ⟨x, hxX, rfl⟩
      have hxS : x ∉ S := Finset.disjoint_left.mp hdisj hxX
      exact Finset.mem_image.mpr ⟨⟨x, hxS⟩, Finset.mem_univ _, by simp [f, hxX]⟩
  have hcard : (insert (none : Option V) (X.image some)).card = X.card + 1 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (Option.some_injective V)]
  unfold compAfterDelete
  calc X.card + 1 = (insert (none : Option V) (X.image some)).card := hcard.symm
    _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ numComponents H := hle

/-- Helper: `compAfterDelete G S + S.card ≤ Fintype.card V`. -/
theorem compAfterDelete_add_card_le (G : SimpleGraph V) (S : Finset V) :
    compAfterDelete G S + S.card ≤ Fintype.card V := by
  classical
  obtain ⟨Isub, _, hIcard⟩ := exists_indepFinset_card_eq_numComponents (G.induce (S : Set V)ᶜ)
  have hle : Isub.card ≤ Fintype.card ↑(S : Set V)ᶜ := Finset.card_le_univ Isub
  have hcard_c : Fintype.card ↑(S : Set V)ᶜ = Fintype.card V - S.card := by
    have h1 : Fintype.card {x : V // x ∉ S} = Fintype.card V - S.card := by
      have := Fintype.card_subtype_compl (fun x : V => x ∈ S)
      rw [Fintype.card_coe] at this; exact this
    exact h1
  have hSle : S.card ≤ Fintype.card V := Finset.card_le_univ S
  unfold compAfterDelete; omega

/-- Helper: a `t`-tough graph with `k / 2 < t` and `k + 1 ≤ |V|` is `k`-connected. -/
theorem isKConnected_of_isTough {G : SimpleGraph V} {t : ℚ} {k : ℕ}
    (hcard : k + 1 ≤ Fintype.card V) (ht : (k : ℚ) / 2 < t) (hG : IsTough G t) :
    IsKConnected G k := by
  classical
  refine ⟨hcard, fun S hS => ?_⟩
  have hne : (S : Set V)ᶜ.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x => by
      by_contra hx; exact Set.eq_empty_iff_forall_notMem.mp hemp x hx
    rw [huniv, Finset.card_univ] at hS; omega
  haveI : Nonempty ↑(S : Set V)ᶜ := hne.to_subtype
  have hpos : 0 < compAfterDelete G S := by
    unfold compAfterDelete; rw [numComponents_eq_fintype_card, Fintype.card_pos_iff]
    exact ⟨(G.induce (S : Set V)ᶜ).connectedComponentMk (Classical.arbitrary _)⟩
  have hlt2 : compAfterDelete G S < 2 := by
    by_contra hge2; push Not at hge2
    have h := hG S hge2
    have h2 : (2 : ℚ) ≤ (compAfterDelete G S : ℚ) := by exact_mod_cast hge2
    have ht_pos : (0 : ℚ) < t := lt_of_le_of_lt (by positivity) ht
    have hSk : (S.card : ℚ) ≤ (k : ℚ) - 1 := by
      have : S.card + 1 ≤ k := by omega
      have hq : (S.card : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast this
      linarith
    nlinarith
  exact connected_of_numComponents_eq_one (by unfold compAfterDelete at hpos hlt2; omega)

/-- Helper: if `S` is a cut leaving `A` (nonempty) disconnected from `B` (nonempty), i.e. no edge
between `A` and `B`, `A ∩ S = ∅`, `B ∩ S = ∅`, `A ∩ B = ∅`, and `A ∪ B ∪ S = univ`, then `G - S`
is disconnected (contradicting `IsKConnected G k` whenever `S.card < k`). -/
theorem not_isKConnected_of_cut_partition {G : SimpleGraph V} {k : ℕ}
    {S A B : Finset V} (hSk : S.card < k) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAS : Disjoint A S) (hBS : Disjoint B S) (hAB : Disjoint A B)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) (hcov : ∀ v : V, v ∈ S ∨ v ∈ A ∨ v ∈ B) :
    ¬IsKConnected G k := by
  intro hconn
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have haS : a ∉ S := Finset.disjoint_left.mp hAS ha
  have hbS : b ∉ S := Finset.disjoint_left.mp hBS hb
  obtain ⟨p⟩ := hconn.2 S hSk ⟨a, haS⟩ ⟨b, hbS⟩
  -- Every vertex reachable from `⟨a, haS⟩` in `G - S` stays in `A`!
  have hstay : ∀ {u v : ↑(S : Set V)ᶜ}, (G.induce (S : Set V)ᶜ).Walk u v → u.1 ∈ A → v.1 ∈ A := by
    intro u v w huA
    induction w with
    | nil => exact huA
    | @cons x y z hxy _ ih =>
      apply ih
      rcases hcov y.1 with hyS | hyA | hyB
      · exact (y.2 hyS).elim
      · exact hyA
      · exact (hno x.1 huA y.1 hyB hxy).elim
  exact Finset.disjoint_left.mp hAB (hstay p ha) hb

/-- **Unconditional Exact Upper Bound for `n = 6` (`τ^NH(6) ≤ 2/3`)**:
Every graph on `6` vertices with `IsTough G t` and `2 / 3 < t` is Hamiltonian! -/
theorem nonham_toughness_le_two_thirds_of_card_eq_6 {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℚ} (hcard : Fintype.card V = 6) (hnh : ¬G.IsHamiltonian) (htough : IsTough G t) :
    t ≤ 2 / 3 := by
  classical
  by_contra hgt; push Not at hgt
  -- Step 1: On 6 vertices, `τ > 2/3` automatically implies `IsTough G 1`!
  have h1tough : IsTough G 1 := by
    intro S hS
    rw [one_mul]; norm_cast
    have hc2 : 2 ≤ compAfterDelete G S := hS
    have hsum := compAfterDelete_add_card_le G S
    have ht_ineq := htough S hS
    have hc_le3 : compAfterDelete G S ≤ 3 := by
      by_contra h4; push Not at h4
      have hS2 : S.card ≤ 2 := by omega
      have hq1 : (4 : ℚ) ≤ (compAfterDelete G S : ℚ) := by exact_mod_cast (show 4 ≤ compAfterDelete G S by omega)
      have hq2 : (S.card : ℚ) ≤ 2 := by exact_mod_cast hS2
      nlinarith
    interval_cases hcv : compAfterDelete G S
    · -- `c = 2`: `S.card ≥ 2 * t > 4/3 → S.card ≥ 2`.
      norm_num at ht_ineq
      have hq : (4 : ℚ) / 3 < (S.card : ℚ) := by linarith
      have : (1 : ℚ) < (S.card : ℚ) := by linarith
      have h1 : 1 < S.card := by exact_mod_cast this
      omega
    · -- `c = 3`: `S.card ≥ 3 * t > 2 → S.card ≥ 3`.
      norm_num at ht_ineq
      have hq : (2 : ℚ) < (S.card : ℚ) := by linarith
      have h2 : 2 < S.card := by exact_mod_cast hq
      omega
  -- Step 2: `G` is `2`-connected (`δ ≥ 2`). If `α ≤ 2`, Chvátal–Erdős gives a Hamilton cycle!
  have h2conn : IsKConnected G 2 := by
    refine ⟨by omega, fun S hS => ?_⟩
    have hne : (S : Set V)ᶜ.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x => by
        by_contra hx; exact Set.eq_empty_iff_forall_notMem.mp hemp x hx
      rw [huniv, Finset.card_univ] at hS; omega
    haveI : Nonempty ↑(S : Set V)ᶜ := hne.to_subtype
    have hpos : 0 < compAfterDelete G S := by
      unfold compAfterDelete; rw [numComponents_eq_fintype_card, Fintype.card_pos_iff]
      exact ⟨(G.induce (S : Set V)ᶜ).connectedComponentMk (Classical.arbitrary _)⟩
    have hlt2 : compAfterDelete G S < 2 := by
      by_contra hge2; push Not at hge2
      have h := h1tough S hge2
      rw [one_mul] at h
      have hnat : compAfterDelete G S ≤ S.card := by exact_mod_cast h
      omega
    exact connected_of_numComponents_eq_one (by unfold compAfterDelete at hpos hlt2; omega)
  have halpha_le3 : ∀ I : Finset V, IsIndepFinset G I → I.card ≤ 3 := by
    intro I hI
    by_contra h4; push Not at h4
    have h := h1tough.le_of_indepFinset hI (by omega)
    rw [one_mul, hcard] at h
    have hnat : I.card ≤ 6 - I.card := by exact_mod_cast h
    omega
  have hex3 : ∃ A : Finset V, IsIndepFinset G A ∧ A.card = 3 := by
    by_contra hno; push Not at hno
    exact hnh (chvatal_erdos_hamiltonian G 2 (by omega) h2conn fun I hI => by
      have hle := halpha_le3 I hI
      have hne := hno I hI
      omega)
  obtain ⟨A, hA_ind, hA_card⟩ := hex3
  let B : Finset V := Aᶜ
  have hB_card : B.card = 3 := by rw [Finset.card_compl, hcard, hA_card]
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hx hxB; exact (Finset.mem_compl.mp hxB) hx
  -- Every `a ∈ A` has `N(a) ⊆ B` and `|N(a)| ≥ 2`, so misses AT MOST ONE `b ∈ B`.
  have ha_sub_B : ∀ a ∈ A, G.neighborFinset a ⊆ B := fun a ha b hb => by
    rw [Finset.mem_compl]
    exact fun hbA => hA_ind a ha b hbA ((SimpleGraph.mem_neighborFinset G a b).mp hb)
  have ha_miss_le1 : ∀ a ∈ A, (B.filter fun b => ¬G.Adj a b).card ≤ 1 := by
    intro a ha
    have hdeg : 2 ≤ (G.neighborFinset a).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact h2conn.min_degree a
    have hpart : (B.filter fun b => G.Adj a b) ∪ (B.filter fun b => ¬G.Adj a b) = B := by
      ext b; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdj : Disjoint (B.filter fun b => G.Adj a b) (B.filter fun b => ¬G.Adj a b) := by
      rw [Finset.disjoint_left]; intro b h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have heq_nb : B.filter (fun b => G.Adj a b) = G.neighborFinset a := by
      ext b; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.2, fun h => ⟨ha_sub_B a ha ((SimpleGraph.mem_neighborFinset G a b).mpr h), h⟩⟩
    have hsum := Finset.card_union_of_disjoint hdj
    rw [hpart, heq_nb, hB_card] at hsum; omega
  -- No two distinct `a₁, a₂ ∈ A` can BOTH miss the SAME `b ∈ B` (else `B.erase b` leaves 3 components `{a₁}, {a₂}, {b}`!).
  have hno_shared_miss : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → ∀ b ∈ B, ¬G.Adj a₁ b → G.Adj a₂ b := by
    intro a₁ ha₁ a₂ ha₂ hne b hb hna₁
    by_contra hna₂
    let S := B.erase b
    have hScard : S.card = 2 := by rw [Finset.card_erase_of_mem hb, hB_card]
    have hdisjX : Disjoint ({a₁, a₂} : Finset V) S := by
      rw [Finset.disjoint_left]; intro x hx hxS
      have hxB : x ∈ B := Finset.mem_of_mem_erase hxS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.disjoint_left.mp hAB_disj ha₁ hxB
      · exact Finset.disjoint_left.mp hAB_disj ha₂ hxB
    have hisol : ∀ x ∈ ({a₁, a₂} : Finset V), ∀ w : V, G.Adj x w → w ∈ S := by
      intro x hx w hxw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · refine Finset.mem_erase.mpr ⟨fun h => hna₁ (h ▸ hxw),
          ha_sub_B x ha₁ ((SimpleGraph.mem_neighborFinset G x w).mpr hxw)⟩
      · refine Finset.mem_erase.mpr ⟨fun h => hna₂ (h ▸ hxw),
          ha_sub_B x ha₂ ((SimpleGraph.mem_neighborFinset G x w).mpr hxw)⟩
    have hbS : b ∉ S := Finset.notMem_erase b B
    have hbX : b ∉ ({a₁, a₂} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => Finset.disjoint_left.mp hAB_disj ha₁ (h ▸ hb),
        fun h => Finset.disjoint_left.mp hAB_disj ha₂ (h ▸ hb)⟩
    have hc3 := compAfterDelete_ge_of_isolated_and_other hdisjX hisol hbS hbX
    rw [Finset.card_pair hne] at hc3
    have h1 := h1tough S (by unfold IsSeparatingSet; omega)
    rw [one_mul, hScard] at h1
    have hnat : compAfterDelete G S ≤ 2 := by exact_mod_cast h1
    omega
  -- Enumerate `A = {a0, a1, a2}` and `B = {b0, b1, b2}` and align them so `∀ i ≠ j, G.Adj (a i) (b j)`!
  let eA : Fin 3 ≃ {x : V // x ∈ A} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA_card])).symm
  let eB0 : Fin 3 ≃ {x : V // x ∈ B} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB_card])).symm
  let a : Fin 3 → V := fun i => (eA i).1
  let b0 : Fin 3 → V := fun j => (eB0 j).1
  have ha_inj : Function.Injective a := fun i j h => eA.injective (Subtype.ext h)
  have hb0_inj : Function.Injective b0 := fun i j h => eB0.injective (Subtype.ext h)
  -- Since each `a i` misses at most one `b0 j` and no two `a i` miss the same `b0 j`, there is a
  -- permutation `π : Fin 3 → Fin 3` (`Function.Bijective π`) such that `∀ i j, i ≠ j → G.Adj (a i) (b0 (π j))`!
  have hperm : ∃ π : Fin 3 → Fin 3, Function.Injective π ∧ ∀ i j : Fin 3, i ≠ j → G.Adj (a i) (b0 (π j)) := by
    -- Pick for each `i` the (at most one) `j` missed by `a i`.
    have hex_ok : ∀ (p0 p1 p2 : Fin 3), p0 ≠ p1 → p0 ≠ p2 → p1 ≠ p2 →
        (∀ j, j ≠ p0 → G.Adj (a 0) (b0 j)) →
        (∀ j, j ≠ p1 → G.Adj (a 1) (b0 j)) →
        (∀ j, j ≠ p2 → G.Adj (a 2) (b0 j)) →
        ∃ π : Fin 3 → Fin 3, Function.Injective π ∧ ∀ i j : Fin 3, i ≠ j → G.Adj (a i) (b0 (π j)) := by
      intro p0 p1 p2 h01 h02 h12 ha0 ha1 ha2
      let π : Fin 3 → Fin 3 := fun i => if i = 0 then p0 else if i = 1 then p1 else p2
      refine ⟨π, ?_, ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp [π] at hij ⊢ <;>
          first | exact (h01 hij).elim | exact (h02 hij).elim | exact (h12 hij).elim |
                  exact (h01 hij.symm).elim | exact (h02 hij.symm).elim | exact (h12 hij.symm).elim
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp [π] at hij ⊢
        · exact ha0 p1 h01.symm
        · exact ha0 p2 h02.symm
        · exact ha1 p0 h01
        · exact ha1 p2 h12.symm
        · exact ha2 p0 h02
        · exact ha2 p1 h12
    -- Each `a i` misses at most one `j : Fin 3`.
    have hmiss_uniq : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 3, ¬G.Adj (a i) (b0 j₁) → ¬G.Adj (a i) (b0 j₂) → j₁ = j₂ := by
      intro i j₁ j₂ h1 h2
      by_contra hne
      have hpair : ({b0 j₁, b0 j₂} : Finset V) ⊆ B.filter (fun b => ¬G.Adj (a i) b) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨(eB0 j₁).2, h1⟩
        · exact Finset.mem_filter.mpr ⟨(eB0 j₂).2, h2⟩
      have h2le : 2 ≤ (B.filter (fun b => ¬G.Adj (a i) b)).card := by
        calc 2 = ({b0 j₁, b0 j₂} : Finset V).card := (Finset.card_pair fun h => hne (hb0_inj h)).symm
          _ ≤ _ := Finset.card_le_card hpair
      have := ha_miss_le1 (a i) (eA i).2; omega
    have hno_same : ∀ i₁ i₂ j : Fin 3, i₁ ≠ i₂ → ¬G.Adj (a i₁) (b0 j) → G.Adj (a i₂) (b0 j) :=
      fun i₁ i₂ j hne h => hno_shared_miss (a i₁) (eA i₁).2 (a i₂) (eA i₂).2 (fun he => hne (ha_inj he))
        (b0 j) (eB0 j).2 h
    -- Assign `p0, p1, p2` greedily by whether each `a i` misses a vertex or not.
    have hex_third : ∀ u v : Fin 3, u ≠ v → ∃ w : Fin 3, u ≠ w ∧ v ≠ w := by decide
    by_cases h0 : ∃ j0, ¬G.Adj (a 0) (b0 j0)
    · obtain ⟨p0, hp0⟩ := h0
      by_cases h1 : ∃ j1, ¬G.Adj (a 1) (b0 j1)
      · obtain ⟨p1, hp1⟩ := h1
        have h01 : p0 ≠ p1 := fun h => hp1 (h ▸ hno_same 0 1 p0 (by decide) hp0)
        -- The unique remaining element of `Fin 3 \ {p0, p1}` is `p2`!
        obtain ⟨p2, hp2_0, hp2_1⟩ := hex_third p0 p1 h01
        refine hex_ok p0 p1 p2 h01 hp2_0 hp2_1
          (fun j hj => by by_contra h; exact hj (hmiss_uniq 0 j p0 h hp0))
          (fun j hj => by by_contra h; exact hj (hmiss_uniq 1 j p1 h hp1))
          (fun j hj => by
            by_contra h
            have hfin3 : ∀ x y z w : Fin 3, x ≠ y → x ≠ z → y ≠ z → w ≠ z → w = x ∨ w = y := by decide
            rcases hfin3 p0 p1 p2 j h01 hp2_0 hp2_1 hj with hjp0 | hjp1
            · rw [hjp0] at h; exact h (hno_same 0 2 p0 (by decide) hp0)
            · rw [hjp1] at h; exact h (hno_same 1 2 p1 (by decide) hp1))
      · push Not at h1
        by_cases h2 : ∃ j2, ¬G.Adj (a 2) (b0 j2)
        · obtain ⟨p2, hp2⟩ := h2
          have h02 : p0 ≠ p2 := fun h => hp2 (h ▸ hno_same 0 2 p0 (by decide) hp0)
          obtain ⟨p1, h01, h21⟩ := hex_third p0 p2 h02
          exact hex_ok p0 p1 p2 h01 h02 h21.symm
            (fun j hj => by by_contra h; exact hj (hmiss_uniq 0 j p0 h hp0))
            (fun j _ => h1 j)
            (fun j hj => by by_contra h; exact hj (hmiss_uniq 2 j p2 h hp2))
        · push Not at h2
          obtain ⟨p1, p2, h01, h02, h12⟩ : ∃ p1 p2 : Fin 3, p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 := by
            fin_cases p0
            · exact ⟨1, 2, by decide, by decide, by decide⟩
            · exact ⟨0, 2, by decide, by decide, by decide⟩
            · exact ⟨0, 1, by decide, by decide, by decide⟩
          exact hex_ok p0 p1 p2 h01 h02 h12
            (fun j hj => by by_contra h; exact hj (hmiss_uniq 0 j p0 h hp0))
            (fun j _ => h1 j) (fun j _ => h2 j)
    · push Not at h0
      by_cases h1 : ∃ j1, ¬G.Adj (a 1) (b0 j1)
      · obtain ⟨p1, hp1⟩ := h1
        by_cases h2 : ∃ j2, ¬G.Adj (a 2) (b0 j2)
        · obtain ⟨p2, hp2⟩ := h2
          have h12 : p1 ≠ p2 := fun h => hp2 (h ▸ hno_same 1 2 p1 (by decide) hp1)
          obtain ⟨p0, h10, h20⟩ := hex_third p1 p2 h12
          exact hex_ok p0 p1 p2 h10.symm h20.symm h12 (fun j _ => h0 j)
            (fun j hj => by by_contra h; exact hj (hmiss_uniq 1 j p1 h hp1))
            (fun j hj => by by_contra h; exact hj (hmiss_uniq 2 j p2 h hp2))
        · push Not at h2
          obtain ⟨p0, p2, h01, h02, h12⟩ : ∃ p0 p2 : Fin 3, p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 := by
            fin_cases p1
            · exact ⟨1, 2, by decide, by decide, by decide⟩
            · exact ⟨0, 2, by decide, by decide, by decide⟩
            · exact ⟨0, 1, by decide, by decide, by decide⟩
          exact hex_ok p0 p1 p2 h01 h02 h12 (fun j _ => h0 j)
            (fun j hj => by by_contra h; exact hj (hmiss_uniq 1 j p1 h hp1)) (fun j _ => h2 j)
      · push Not at h1
        by_cases h2 : ∃ j2, ¬G.Adj (a 2) (b0 j2)
        · obtain ⟨p2, hp2⟩ := h2
          obtain ⟨p0, p1, h01, h02, h12⟩ : ∃ p0 p1 : Fin 3, p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 := by
            fin_cases p2
            · exact ⟨1, 2, by decide, by decide, by decide⟩
            · exact ⟨0, 2, by decide, by decide, by decide⟩
            · exact ⟨0, 1, by decide, by decide, by decide⟩
          exact hex_ok p0 p1 p2 h01 h02 h12 (fun j _ => h0 j) (fun j _ => h1 j)
            (fun j hj => by by_contra h; exact hj (hmiss_uniq 2 j p2 h hp2))
        · push Not at h2
          exact hex_ok 0 1 2 (by decide) (by decide) (by decide)
            (fun j _ => h0 j) (fun j _ => h1 j) (fun j _ => h2 j)
  obtain ⟨π, hπ_inj, hπ_adj⟩ := hperm
  let b : Fin 3 → V := fun j => b0 (π j)
  have hb_inj : Function.Injective b := fun i j h => hπ_inj (hb0_inj h)
  have hab_ne : ∀ i j : Fin 3, a i ≠ b j := fun i j h =>
    Finset.disjoint_left.mp hAB_disj (eA i).2 ((show (eA i).1 = (eB0 (π j)).1 from h) ▸ (eB0 (π j)).2)
  -- Explicit Hamiltonian 6-cycle `[a 0, b 1, a 2, b 0, a 1, b 2]`!
  let C : List V := [a 0, b 1, a 2, b 0, a 1, b 2]
  have hC_nd : C.Nodup := by
    simp only [C, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨hab_ne 0 1, fun h => by have := ha_inj h; omega, hab_ne 0 0,
             fun h => by have := ha_inj h; omega, hab_ne 0 2⟩,
            ⟨(hab_ne 2 1).symm, fun h => by have := hb_inj h; omega,
             (hab_ne 1 1).symm, fun h => by have := hb_inj h; omega⟩,
            ⟨hab_ne 2 0, fun h => by have := ha_inj h; omega, hab_ne 2 2⟩,
            ⟨(hab_ne 1 0).symm, fun h => by have := hb_inj h; omega⟩,
            hab_ne 1 2⟩
  have hC_cyc : IsCycleList G C := by
    refine ⟨by simp [C], hC_nd, fun i => ?_⟩
    fin_cases i
    · exact hπ_adj 0 1 (by decide)
    · exact (hπ_adj 2 1 (by decide)).symm
    · exact hπ_adj 2 0 (by decide)
    · exact (hπ_adj 1 0 (by decide)).symm
    · exact hπ_adj 1 2 (by decide)
    · simp only [C, cycNext, List.length_cons, List.length_nil, List.getElem_cons_succ, List.getElem_cons_zero]
      exact (hπ_adj 0 2 (by decide)).symm
  exact hnh (hC_cyc.isHamiltonian (by simp [C, hcard]))

/-! ### Longest-cycle facts (Facts 1–5) & Exact Upper Bound for `n = 9` -/

/-- Helper: cyclic shift `cycAdd i d` on `Fin m`. -/
def cycAdd {m : ℕ} (i : Fin m) (d : ℕ) : Fin m :=
  ⟨(i.val + d) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem cycAdd_one {m : ℕ} (i : Fin m) : cycAdd i 1 = cycNext i := rfl

/-- Fact 1: On a longest cycle `C`, an external vertex `x ∉ C` has no two consecutive neighbors on `C`. -/
theorem longest_cycle_no_consec {G : SimpleGraph V} {C : List V} (hC : IsCycleList G C)
    (hmax : ∀ C' : List V, IsCycleList G C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (i : Fin C.length)
    (h1 : G.Adj x C[i]) : ¬G.Adj x C[cycNext i] := by
  intro h2
  let Crot := C.rotate i.val
  have hCrot : IsCycleList G Crot := hC.rotate i.val
  have h3 := hC.1
  have hC0 : Crot[0]'(by simp [Crot]; omega) = C[i] := by
    change (C.rotate i.val)[0]'(by simp; omega) = C[i.val]'i.isLt
    rw [List.getElem_rotate]; congr 1; simp [Nat.mod_eq_of_lt i.isLt]
  have hC1 : Crot[1]'(by simp [Crot]; omega) = C[cycNext i] := by
    change (C.rotate i.val)[1]'(by simp; omega) = C[(cycNext i).val]'(cycNext i).isLt
    rw [List.getElem_rotate]; congr 1; simp [cycNext, add_comm]
  let Q : List V := [C[i], x, C[cycNext i]]
  have hne01 : C[i] ≠ C[cycNext i] := G.ne_of_adj (hC.2.2 i)
  have hQ_nd : Q.Nodup := by
    simp only [Q, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨fun h => hxC (h ▸ List.getElem_mem _), hne01⟩,
      fun (h : x = C[cycNext i]) => hxC (h.symm ▸ List.getElem_mem _)⟩
  have hQ_ch : Q.IsChain G.Adj := by
    simp only [Q, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨h1.symm, h2⟩
  obtain ⟨C', hC', hgt⟩ := cycle_replace_arc_at_0_d hCrot (d := 1) le_rfl (by simp [Crot]; omega)
    (by simp [Q]) hQ_nd hQ_ch (by simp [Q, hC0]) (by simp [Q, hC1])
    (fun t ht1 htl => by
      simp only [Q, List.length_cons, List.length_nil] at htl
      have ht : t = 1 := by omega
      subst ht; simp only [Q, List.getElem_cons_succ, List.getElem_cons_zero]
      rwa [List.mem_rotate])
  have := hmax C' hC'; simp only [Crot, List.length_rotate] at hgt; omega

/-- Fact 2: On a longest cycle `C`, an external edge `x — y` (`x, y ∉ C`) cannot attach to `C[i]`
and `C[cycAdd i d]` for `d ∈ {1, 2}` (when `d < C.length`). -/
theorem longest_cycle_no_edge_dist12 {G : SimpleGraph V} {C : List V} (hC : IsCycleList G C)
    (hmax : ∀ C' : List V, IsCycleList G C' → C'.length ≤ C.length)
    {x y : V} (hxC : x ∉ C) (hyC : y ∉ C) (hxy : G.Adj x y)
    (i : Fin C.length) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hdm : d < C.length)
    (h1 : G.Adj x C[i]) : ¬G.Adj y C[cycAdd i d] := by
  intro h2
  let Crot := C.rotate i.val
  have hCrot : IsCycleList G Crot := hC.rotate i.val
  have h3 := hC.1
  have hC0 : Crot[0]'(by simp [Crot]; omega) = C[i] := by
    change (C.rotate i.val)[0]'(by simp; omega) = C[i.val]'i.isLt
    rw [List.getElem_rotate]; congr 1; simp [Nat.mod_eq_of_lt i.isLt]
  have hCd : Crot[d]'(by simp [Crot]; omega) = C[cycAdd i d] := by
    change (C.rotate i.val)[d]'(by simp; omega) = C[(cycAdd i d).val]'(cycAdd i d).isLt
    rw [List.getElem_rotate]; congr 1; simp [cycAdd, add_comm]
  have hne0d : C[i] ≠ C[cycAdd i d] := by
    intro heq
    have := nodup_getElem_eq hC.2.1 i.isLt (cycAdd i d).isLt heq
    have hi_lt := i.isLt
    simp only [cycAdd] at this
    by_cases hwrap : i.val + d < C.length
    · rw [Nat.mod_eq_of_lt hwrap] at this; omega
    · have hmod : (i.val + d) % C.length = i.val + d - C.length := by
        have h1' : i.val + d = (i.val + d - C.length) + C.length := by omega
        conv_lhs => rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at this; omega
  let Q : List V := [C[i], x, y, C[cycAdd i d]]
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hQ_nd : Q.Nodup := by
    simp only [Q, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨fun h => hxC (h ▸ List.getElem_mem _), fun h => hyC (h ▸ List.getElem_mem _), hne0d⟩,
           ⟨hxy_ne, fun (h : x = C[cycAdd i d]) => hxC (h.symm ▸ List.getElem_mem _)⟩,
           fun (h : y = C[cycAdd i d]) => hyC (h.symm ▸ List.getElem_mem _)⟩
  have hQ_ch : Q.IsChain G.Adj := by
    simp only [Q, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨h1.symm, hxy, h2⟩
  obtain ⟨C', hC', hgt⟩ := cycle_replace_arc_at_0_d hCrot hd1 (by simp [Crot]; omega)
    (by simp [Q]; omega) hQ_nd hQ_ch (by simp [Q, hC0]) (by simp [Q, hCd])
    (fun t ht1 htl => by
      simp only [Q, List.length_cons, List.length_nil] at htl
      have ht_le : t ≤ 2 := by omega
      interval_cases t
      · simp only [Q, List.getElem_cons_succ, List.getElem_cons_zero]; rwa [List.mem_rotate]
      · simp only [Q, List.getElem_cons_succ, List.getElem_cons_zero]; rwa [List.mem_rotate])
  have := hmax C' hC'; simp only [Crot, List.length_rotate] at hgt; omega

/-- Fact 3: On a longest cycle `C`, an external 2-path `x — w — y` (`x, w, y ∉ C` pairwise distinct)
cannot attach to `C[i]` and `C[cycAdd i d]` for `d ∈ {1, 2, 3}` (when `d < C.length`). -/
theorem longest_cycle_no_P3_dist123 {G : SimpleGraph V} {C : List V} (hC : IsCycleList G C)
    (hmax : ∀ C' : List V, IsCycleList G C' → C'.length ≤ C.length)
    {x w y : V} (hxC : x ∉ C) (hwC : w ∉ C) (hyC : y ∉ C)
    (hxy : x ≠ y) (hxw : G.Adj x w) (hwy : G.Adj w y)
    (i : Fin C.length) {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (hdm : d < C.length)
    (h1 : G.Adj x C[i]) : ¬G.Adj y C[cycAdd i d] := by
  intro h2
  let Crot := C.rotate i.val
  have hCrot : IsCycleList G Crot := hC.rotate i.val
  have h3 := hC.1
  have hC0 : Crot[0]'(by simp [Crot]; omega) = C[i] := by
    change (C.rotate i.val)[0]'(by simp; omega) = C[i.val]'i.isLt
    rw [List.getElem_rotate]; congr 1; simp [Nat.mod_eq_of_lt i.isLt]
  have hCd : Crot[d]'(by simp [Crot]; omega) = C[cycAdd i d] := by
    change (C.rotate i.val)[d]'(by simp; omega) = C[(cycAdd i d).val]'(cycAdd i d).isLt
    rw [List.getElem_rotate]; congr 1; simp [cycAdd, add_comm]
  have hne0d : C[i] ≠ C[cycAdd i d] := by
    intro heq
    have := nodup_getElem_eq hC.2.1 i.isLt (cycAdd i d).isLt heq
    have hi_lt := i.isLt
    simp only [cycAdd] at this
    by_cases hwrap : i.val + d < C.length
    · rw [Nat.mod_eq_of_lt hwrap] at this; omega
    · have hmod : (i.val + d) % C.length = i.val + d - C.length := by
        have h1' : i.val + d = (i.val + d - C.length) + C.length := by omega
        conv_lhs => rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at this; omega
  let Q : List V := [C[i], x, w, y, C[cycAdd i d]]
  have hxw_ne : x ≠ w := G.ne_of_adj hxw
  have hwy_ne : w ≠ y := G.ne_of_adj hwy
  have hQ_nd : Q.Nodup := by
    simp only [Q, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨fun h => hxC (h ▸ List.getElem_mem _), fun h => hwC (h ▸ List.getElem_mem _),
            fun h => hyC (h ▸ List.getElem_mem _), hne0d⟩,
           ⟨hxw_ne, hxy, fun (h : x = C[cycAdd i d]) => hxC (h.symm ▸ List.getElem_mem _)⟩,
           ⟨hwy_ne, fun (h : w = C[cycAdd i d]) => hwC (h.symm ▸ List.getElem_mem _)⟩,
           fun (h : y = C[cycAdd i d]) => hyC (h.symm ▸ List.getElem_mem _)⟩
  have hQ_ch : Q.IsChain G.Adj := by
    simp only [Q, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨h1.symm, hxw, hwy, h2⟩
  obtain ⟨C', hC', hgt⟩ := cycle_replace_arc_at_0_d hCrot hd1 (by simp [Crot]; omega)
    (by simp [Q]; omega) hQ_nd hQ_ch (by simp [Q, hC0]) (by simp [Q, hCd])
    (fun t ht1 htl => by
      simp only [Q, List.length_cons, List.length_nil] at htl
      have ht_le : t ≤ 3 := by omega
      interval_cases t
      · simp only [Q, List.getElem_cons_succ, List.getElem_cons_zero]; rwa [List.mem_rotate]
      · simp only [Q, List.getElem_cons_succ, List.getElem_cons_zero]; rwa [List.mem_rotate]
      · simp only [Q, List.getElem_cons_succ, List.getElem_cons_zero]; rwa [List.mem_rotate])
  have := hmax C' hC'; simp only [Crot, List.length_rotate] at hgt; omega

/-- Fact 4 (forward): On a longest cycle `C`, for any `x ∉ C` adjacent to distinct `C[i], C[j]`,
their successors `C[cycNext i]` and `C[cycNext j]` are NON-adjacent! -/
theorem longest_cycle_no_succ_adj {G : SimpleGraph V} {C : List V} (hC : IsCycleList G C)
    (hmax : ∀ C' : List V, IsCycleList G C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) {i j : Fin C.length} (hij : i ≠ j)
    (hi : G.Adj x C[i]) (hj : G.Adj x C[j]) : ¬G.Adj C[cycNext i] C[cycNext j] := by
  intro hadj
  let Crot := C.rotate i.val
  have hCrot : IsCycleList G Crot := hC.rotate i.val
  have h3 := hC.1
  let d := (j.val + C.length - i.val) % C.length
  have hd_lt : d < C.length := Nat.mod_lt _ (by omega)
  have hd_rot : (d + i.val) % C.length = j.val := by
    by_cases hle : i.val ≤ j.val
    · have hd_eq : d = j.val - i.val := by
        dsimp only [d]; rw [show j.val + C.length - i.val = (j.val - i.val) + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hd_eq, Nat.sub_add_cancel hle, Nat.mod_eq_of_lt j.isLt]
    · have hd_eq : d = j.val + C.length - i.val := Nat.mod_eq_of_lt (by omega)
      rw [hd_eq, show j.val + C.length - i.val + i.val = j.val + C.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hd_ne0 : d ≠ 0 := fun h => hij (Fin.ext (by rw [h, zero_add, Nat.mod_eq_of_lt i.isLt] at hd_rot; exact hd_rot))
  have hd_ne1 : d ≠ 1 := fun h => longest_cycle_no_consec hC hmax hxC i hi (by
    have hj_eq : j = cycNext i := Fin.ext (by simp only [cycNext]; rw [← hd_rot, h, add_comm])
    simpa only [hj_eq] using hj)
  have hd_ne_last : d + 1 ≠ C.length := fun h => longest_cycle_no_consec hC hmax hxC j hj (by
    have hi_eq : i = cycNext j := Fin.ext (by
      simp only [cycNext]; rw [← hd_rot, Nat.mod_add_mod]
      rw [show d + i.val + 1 = i.val + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
    simpa only [hi_eq] using hi)
  have hd2 : 2 ≤ d := by omega
  have hd1m : d + 1 < Crot.length := by simp [Crot]; omega
  have hC0 : Crot[0]'(by simp [Crot]; omega) = C[i] := by
    change (C.rotate i.val)[0]'(by simp; omega) = C[i.val]'i.isLt
    rw [List.getElem_rotate]; congr 1; simp [Nat.mod_eq_of_lt i.isLt]
  have hC1 : Crot[1]'(by simp [Crot]; omega) = C[cycNext i] := by
    change (C.rotate i.val)[1]'(by simp; omega) = C[(cycNext i).val]'(cycNext i).isLt
    rw [List.getElem_rotate]; congr 1; simp [cycNext, add_comm]
  have hCd : Crot[d]'(by simp [Crot]; omega) = C[j] := by
    change (C.rotate i.val)[d]'(by simp; omega) = C[j.val]'j.isLt
    rw [List.getElem_rotate]; congr 1
  have hCd1 : Crot[d + 1]'hd1m = C[cycNext j] := by
    change (C.rotate i.val)[d + 1]'hd1m = C[(cycNext j).val]'(cycNext j).isLt
    rw [List.getElem_rotate]; congr 1
    simp only [cycNext]; rw [← hd_rot, Nat.mod_add_mod]; congr 1; omega
  let Q : List V := [C[i], x, C[j]]
  let R : List V := [C[cycNext i], C[cycNext j]]
  have hQ_nd : Q.Nodup := by
    simp only [Q, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨fun h => hxC (h ▸ List.getElem_mem _), fun h => hij (Fin.ext (nodup_getElem_eq hC.2.1 i.isLt j.isLt h))⟩,
           fun (h : x = C[j]) => hxC (h.symm ▸ List.getElem_mem _)⟩
  have hR_nd : R.Nodup := by
    simp only [R, List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil, not_false_eq_true, and_true]
    exact G.ne_of_adj hadj
  obtain ⟨C', hC', hgt⟩ := cycle_crossover_at_0_d hCrot hd2 hd1m
    (by simp [Q]) hQ_nd (by simp only [Q, List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hi.symm, hj⟩) (by simp [Q, hC0]) (by simp [Q, hCd])
    (fun t ht1 htl => by
      simp only [Q, List.length_cons, List.length_nil] at htl
      have ht : t = 1 := by omega
      subst ht; simp [Q]; rwa [List.mem_rotate])
    (by simp [R]) hR_nd (by simp only [R, List.isChain_cons_cons, List.isChain_singleton, and_true]; exact hadj) (by simp [R, hC1]) (by simp [R, hCd1])
    (fun _ ht1 htl => by simp [R] at htl; omega)
    (fun _ _ _ _ ht1 htl => by simp [R] at htl; omega)
  have := hmax C' hC'; simp only [Crot, List.length_rotate] at hgt; omega

/-- Fact 4 (backward): On a longest cycle `C`, for any `x ∉ C` adjacent to distinct `C[i], C[j]`,
their predecessors `C[cycPrev i]` and `C[cycPrev j]` are NON-adjacent! (Via `C.reverse`.) -/
theorem longest_cycle_no_pred_adj {G : SimpleGraph V} {C : List V} (hC : IsCycleList G C)
    (hmax : ∀ C' : List V, IsCycleList G C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) {i j : Fin C.length} (hij : i ≠ j)
    (hi : G.Adj x C[i]) (hj : G.Adj x C[j]) : ¬G.Adj C[cycPrev i] C[cycPrev j] := by
  have h3 := hC.1
  let i' : Fin C.reverse.length := ⟨C.length - 1 - i.val, by simp; omega⟩
  let j' : Fin C.reverse.length := ⟨C.length - 1 - j.val, by simp; omega⟩
  have hi' : C.reverse[i'] = C[i] := by
    change C.reverse[i'.val]'i'.isLt = C[i.val]'i.isLt
    rw [List.getElem_reverse]; congr 1; simp only [i']; omega
  have hj' : C.reverse[j'] = C[j] := by
    change C.reverse[j'.val]'j'.isLt = C[j.val]'j.isLt
    rw [List.getElem_reverse]; congr 1; simp only [j']; omega
  have hrev_next : ∀ k : Fin C.length,
      C.reverse[cycNext (⟨C.length - 1 - k.val, by simp; omega⟩ : Fin C.reverse.length)] = C[cycPrev k] := by
    intro k
    change C.reverse[(cycNext (⟨C.length - 1 - k.val, by simp; omega⟩ : Fin C.reverse.length)).val]'_ =
      C[(cycPrev k).val]'(cycPrev k).isLt
    rw [List.getElem_reverse]; congr 1
    simp only [cycNext, cycPrev, List.length_reverse]
    by_cases hk0 : k.val = 0
    · rw [hk0, Nat.sub_zero, Nat.zero_add]
      have h1 : C.length - 1 + 1 = C.length := by omega
      rw [h1, Nat.mod_self, Nat.sub_zero, Nat.mod_eq_of_lt (by omega)]
    · have hlt : C.length - 1 - k.val + 1 < C.length := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have h2 : k.val + C.length - 1 = (k.val - 1) + C.length := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have h := longest_cycle_no_succ_adj hC.reverse (fun C' hC' => by simpa using hmax C' hC')
    (by rwa [List.mem_reverse]) (fun he => hij (Fin.ext (by
      have := congrArg Fin.val he; simp only [i', j'] at this; omega)))
    (hi'.symm ▸ hi) (hj'.symm ▸ hj)
  rwa [hrev_next i, hrev_next j] at h

/-- Fact 5 (forward): On a longest cycle `C`, for distinct `x, y ∉ C`, if `x` is adjacent to
distinct `C[i], C[j]` and `y` is adjacent to `C[cycNext i]`, then `¬G.Adj y C[cycNext j]`! -/
theorem longest_cycle_no_two_crossover {G : SimpleGraph V} {C : List V} (hC : IsCycleList G C)
    (hmax : ∀ C' : List V, IsCycleList G C' → C'.length ≤ C.length)
    {x y : V} (hxC : x ∉ C) (hyC : y ∉ C) (hxy : x ≠ y)
    {i j : Fin C.length} (hij : i ≠ j)
    (hxi : G.Adj x C[i]) (hxj : G.Adj x C[j]) (hyi : G.Adj y C[cycNext i]) :
    ¬G.Adj y C[cycNext j] := by
  intro hyj
  let Crot := C.rotate i.val
  have hCrot : IsCycleList G Crot := hC.rotate i.val
  have h3 := hC.1
  let d := (j.val + C.length - i.val) % C.length
  have hd_lt : d < C.length := Nat.mod_lt _ (by omega)
  have hd_rot : (d + i.val) % C.length = j.val := by
    by_cases hle : i.val ≤ j.val
    · have hd_eq : d = j.val - i.val := by
        dsimp only [d]; rw [show j.val + C.length - i.val = (j.val - i.val) + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hd_eq, Nat.sub_add_cancel hle, Nat.mod_eq_of_lt j.isLt]
    · have hd_eq : d = j.val + C.length - i.val := Nat.mod_eq_of_lt (by omega)
      rw [hd_eq, show j.val + C.length - i.val + i.val = j.val + C.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hd_ne0 : d ≠ 0 := fun h => hij (Fin.ext (by rw [h, zero_add, Nat.mod_eq_of_lt i.isLt] at hd_rot; exact hd_rot))
  have hd_ne1 : d ≠ 1 := fun h => longest_cycle_no_consec hC hmax hxC i hxi (by
    have hj_eq : j = cycNext i := Fin.ext (by simp only [cycNext]; rw [← hd_rot, h, add_comm])
    simpa only [hj_eq] using hxj)
  have hd_ne_last : d + 1 ≠ C.length := fun h => longest_cycle_no_consec hC hmax hxC j hxj (by
    have hi_eq : i = cycNext j := Fin.ext (by
      simp only [cycNext]; rw [← hd_rot, Nat.mod_add_mod]
      rw [show d + i.val + 1 = i.val + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
    simpa only [hi_eq] using hxi)
  have hd2 : 2 ≤ d := by omega
  have hd1m : d + 1 < Crot.length := by simp [Crot]; omega
  have hC0 : Crot[0]'(by simp [Crot]; omega) = C[i] := by
    change (C.rotate i.val)[0]'(by simp; omega) = C[i.val]'i.isLt
    rw [List.getElem_rotate]; congr 1; simp [Nat.mod_eq_of_lt i.isLt]
  have hC1 : Crot[1]'(by simp [Crot]; omega) = C[cycNext i] := by
    change (C.rotate i.val)[1]'(by simp; omega) = C[(cycNext i).val]'(cycNext i).isLt
    rw [List.getElem_rotate]; congr 1; simp [cycNext, add_comm]
  have hCd : Crot[d]'(by simp [Crot]; omega) = C[j] := by
    change (C.rotate i.val)[d]'(by simp; omega) = C[j.val]'j.isLt
    rw [List.getElem_rotate]; congr 1
  have hCd1 : Crot[d + 1]'hd1m = C[cycNext j] := by
    change (C.rotate i.val)[d + 1]'hd1m = C[(cycNext j).val]'(cycNext j).isLt
    rw [List.getElem_rotate]; congr 1
    simp only [cycNext]; rw [← hd_rot, Nat.mod_add_mod]; congr 1; omega
  let Q : List V := [C[i], x, C[j]]
  let R : List V := [C[cycNext i], y, C[cycNext j]]
  have hQ_nd : Q.Nodup := by
    simp only [Q, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨fun h => hxC (h ▸ List.getElem_mem _), fun h => hij (Fin.ext (nodup_getElem_eq hC.2.1 i.isLt j.isLt h))⟩,
           fun (h : x = C[j]) => hxC (h.symm ▸ List.getElem_mem _)⟩
  have hR_nd : R.Nodup := by
    simp only [R, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨fun h => hyC (h ▸ List.getElem_mem _),
            fun h => hij (cycNext_injective (Fin.ext (nodup_getElem_eq hC.2.1 (cycNext i).isLt (cycNext j).isLt h)))⟩,
           fun (h : y = C[cycNext j]) => hyC (h.symm ▸ List.getElem_mem _)⟩
  obtain ⟨C', hC', hgt⟩ := cycle_crossover_at_0_d hCrot hd2 hd1m
    (by simp [Q]) hQ_nd (by simp only [Q, List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hxi.symm, hxj⟩) (by simp [Q, hC0]) (by simp [Q, hCd])
    (fun t ht1 htl => by
      simp only [Q, List.length_cons, List.length_nil] at htl
      have ht : t = 1 := by omega
      subst ht; simp [Q]; rwa [List.mem_rotate])
    (by simp [R]) hR_nd (by simp only [R, List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hyi.symm, hyj⟩) (by simp [R, hC1]) (by simp [R, hCd1])
    (fun t ht1 htl => by
      simp only [R, List.length_cons, List.length_nil] at htl
      have ht : t = 1 := by omega
      subst ht; simp [R]; rwa [List.mem_rotate])
    (fun a ha1 hal b hb1 hbl => by
      simp only [Q, R, List.length_cons, List.length_nil] at hal hbl
      have ha : a = 1 := by omega
      have hb : b = 1 := by omega
      subst ha; subst hb; simpa [Q, R] using hxy)
  have := hmax C' hC'; simp only [Crot, List.length_rotate] at hgt; omega

/-- Fact 5 (backward): symmetric predecessor crossover via `C.reverse`. -/
theorem longest_cycle_no_two_crossover_prev {G : SimpleGraph V} {C : List V} (hC : IsCycleList G C)
    (hmax : ∀ C' : List V, IsCycleList G C' → C'.length ≤ C.length)
    {x y : V} (hxC : x ∉ C) (hyC : y ∉ C) (hxy : x ≠ y)
    {i j : Fin C.length} (hij : i ≠ j)
    (hxi : G.Adj x C[i]) (hxj : G.Adj x C[j]) (hyi : G.Adj y C[cycPrev i]) :
    ¬G.Adj y C[cycPrev j] := by
  have h3 := hC.1
  let i' : Fin C.reverse.length := ⟨C.length - 1 - i.val, by simp; omega⟩
  let j' : Fin C.reverse.length := ⟨C.length - 1 - j.val, by simp; omega⟩
  have hi' : C.reverse[i'] = C[i] := by
    change C.reverse[i'.val]'i'.isLt = C[i.val]'i.isLt
    rw [List.getElem_reverse]; congr 1; simp only [i']; omega
  have hj' : C.reverse[j'] = C[j] := by
    change C.reverse[j'.val]'j'.isLt = C[j.val]'j.isLt
    rw [List.getElem_reverse]; congr 1; simp only [j']; omega
  have hrev_next : ∀ k : Fin C.length,
      C.reverse[cycNext (⟨C.length - 1 - k.val, by simp; omega⟩ : Fin C.reverse.length)] = C[cycPrev k] := by
    intro k
    change C.reverse[(cycNext (⟨C.length - 1 - k.val, by simp; omega⟩ : Fin C.reverse.length)).val]'_ =
      C[(cycPrev k).val]'(cycPrev k).isLt
    rw [List.getElem_reverse]; congr 1
    simp only [cycNext, cycPrev, List.length_reverse]
    by_cases hk0 : k.val = 0
    · rw [hk0, Nat.sub_zero, Nat.zero_add]
      have h1 : C.length - 1 + 1 = C.length := by omega
      rw [h1, Nat.mod_self, Nat.sub_zero, Nat.mod_eq_of_lt (by omega)]
    · have hlt : C.length - 1 - k.val + 1 < C.length := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have h2 : k.val + C.length - 1 = (k.val - 1) + C.length := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have h := longest_cycle_no_two_crossover hC.reverse (fun C' hC' => by simpa using hmax C' hC')
    (by rwa [List.mem_reverse]) (by rwa [List.mem_reverse]) hxy
    (fun he => hij (Fin.ext (by have := congrArg Fin.val he; simp only [i', j'] at this; omega)))
    (hi'.symm ▸ hxi) (hj'.symm ▸ hxj) ((hrev_next i).symm ▸ hyi)
  rwa [hrev_next j] at h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- **Unconditional Exact Upper Bound for `n = 9` (`τ^NH(9) ≤ 1`)**:
Every graph on `9` vertices with `IsTough G t` and `1 < t` is Hamiltonian! -/
theorem nonham_toughness_le_one_of_card_eq_9 {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℚ} (hcard : Fintype.card V = 9) (hnh : ¬G.IsHamiltonian) (htough : IsTough G t) :
    t ≤ 1 := by
  classical
  by_contra hgt; push Not at hgt
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  -- `G` is `3`-connected (`δ ≥ 3`), `α(G) ≤ 4`, and no `3`-vertex cut leaves `≥ 3` components!
  have h3conn : IsKConnected G 3 := by
    refine ⟨by omega, fun S hS => ?_⟩
    have hne : (S : Set V)ᶜ.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x => by
        by_contra hx; exact Set.eq_empty_iff_forall_notMem.mp hemp x hx
      rw [huniv, Finset.card_univ] at hS; omega
    haveI : Nonempty ↑(S : Set V)ᶜ := hne.to_subtype
    have hpos : 0 < compAfterDelete G S := by
      unfold compAfterDelete; rw [numComponents_eq_fintype_card, Fintype.card_pos_iff]
      exact ⟨(G.induce (S : Set V)ᶜ).connectedComponentMk (Classical.arbitrary _)⟩
    have hlt2 : compAfterDelete G S < 2 := by
      by_contra hge2; push Not at hge2
      have h := htough S hge2
      have h2 : (2 : ℚ) ≤ (compAfterDelete G S : ℚ) := by exact_mod_cast hge2
      have hS2 : (S.card : ℚ) ≤ 2 := by exact_mod_cast (show S.card ≤ 2 by omega)
      nlinarith
    exact connected_of_numComponents_eq_one (by unfold compAfterDelete at hpos hlt2; omega)
  have hminDeg : ∀ v : V, 3 ≤ G.degree v := h3conn.min_degree
  have halpha4 : ∀ I : Finset V, IsIndepFinset G I → I.card ≤ 4 := by
    intro I hI; by_contra h5; push Not at h5
    have h := htough.le_of_indepFinset hI (by omega)
    rw [hcard] at h
    have hI5 : (5 : ℚ) ≤ (I.card : ℚ) := by exact_mod_cast (show 5 ≤ I.card by omega)
    have hc4 : ((9 - I.card : ℕ) : ℚ) ≤ 4 := by exact_mod_cast (show 9 - I.card ≤ 4 by omega)
    nlinarith
  have hno_3cut_3comp : ∀ S : Finset V, S.card ≤ 3 → compAfterDelete G S ≤ 2 := by
    intro S hS; by_contra h3; push Not at h3
    have h := htough S (by unfold IsSeparatingSet; omega)
    have hc3 : (3 : ℚ) ≤ (compAfterDelete G S : ℚ) := by exact_mod_cast (show 3 ≤ compAfterDelete G S by omega)
    have hS3 : (S.card : ℚ) ≤ 3 := by exact_mod_cast hS
    nlinarith
  -- Pick a longest cycle `C` (`4 ≤ C.length ≤ 8`).
  let cycLens : Finset ℕ := (Finset.range 10).filter fun m => ∃ C : List V, IsCycleList G C ∧ C.length = m
  obtain ⟨C0, hC0, hC0_len⟩ := exists_cycle_length_ge_minDeg_add_one (d := 3) (by omega) hminDeg
  have hC0_le : C0.length ≤ 9 := by
    have := List.toFinset_card_of_nodup hC0.2.1
    have h1 := Finset.card_le_univ C0.toFinset
    rw [this, hcard] at h1; exact h1
  have hC0_mem : C0.length ∈ cycLens := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), C0, hC0, rfl⟩
  let m := cycLens.max' ⟨C0.length, hC0_mem⟩
  have hm_mem : m ∈ cycLens := Finset.max'_mem cycLens ⟨C0.length, hC0_mem⟩
  have hm_ge4 : 4 ≤ m := le_trans hC0_len (Finset.le_max' cycLens C0.length hC0_mem)
  obtain ⟨C, hC, hC_len⟩ := (Finset.mem_filter.mp hm_mem).2
  have hmax : ∀ C' : List V, IsCycleList G C' → C'.length ≤ C.length := by
    intro C' hC'
    have hle : C'.length ≤ 9 := by
      have := List.toFinset_card_of_nodup hC'.2.1
      have h1 := Finset.card_le_univ C'.toFinset
      rw [this, hcard] at h1; exact h1
    rw [hC_len]
    exact Finset.le_max' cycLens C'.length (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), C', hC', rfl⟩)
  have hC_lt9 : C.length ≤ 8 := by
    have hle9 : C.length ≤ 9 := by
      have := List.toFinset_card_of_nodup hC.2.1
      have h1 := Finset.card_le_univ C.toFinset
      rw [this, hcard] at h1; exact h1
    by_contra h9; exact hnh (hC.isHamiltonian (by omega))
  let R : Finset V := C.toFinsetᶜ
  have hR_card : R.card = 9 - C.length := by
    rw [Finset.card_compl, List.toFinset_card_of_nodup hC.2.1, hcard]
  have hR_mem : ∀ v : V, v ∈ R ↔ v ∉ C := fun v => by simp [R]
  -- Eliminate `m = 4, 5` via 3-Fan Lemma (any 3 vertices on `C_4` or `C_5` contain a consecutive pair!).
  have hm_ge6 : 6 ≤ C.length := by
    by_contra hlt6; push Not at hlt6
    obtain ⟨x, hxR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    have hxC : x ∉ C := (hR_mem x).mp hxR
    obtain ⟨F, hF_ne, hF_len, hF_nd, hF_ch, hF_hd, hF_lt, hF_onlyC, hF_disj⟩ :=
      fan_lemma G h3conn (by rwa [List.mem_toFinset]) (by rw [List.toFinset_card_of_nodup hC.2.1]; omega)
    have hidx_ex : ∀ i : Fin 3, ∃ t : Fin C.length, C[t] = (F i).getLast (hF_ne i) := fun i => by
      obtain ⟨t, ht, heq⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hF_lt i)); exact ⟨⟨t, ht⟩, heq⟩
    choose idx hidx using hidx_ex
    have hidx_inj : Function.Injective idx := fun i j h => by
      by_contra hij
      have hsame : (F i).getLast (hF_ne i) = (F j).getLast (hF_ne j) :=
        (hidx i).symm.trans ((congrArg (fun t : Fin C.length => C[t]) h).trans (hidx j))
      exact hxC ((hF_disj i j hij _ (List.getLast_mem (hF_ne i)) (hsame.symm ▸ List.getLast_mem (hF_ne j))) ▸ List.mem_toFinset.mp (hF_lt i))
    -- On `C_4` or `C_5`, any 3 distinct indices contain `a, b` with `idx b = cycNext (idx a)`!
    have hex_adj : ∃ a b : Fin 3, idx b = cycNext (idx a) := by
      -- Map `idx` into `Finset (Fin C.length)` of size 3; since `C.length ≤ 5`, `S ∩ image cycNext S` is nonempty!
      let S : Finset (Fin C.length) := Finset.univ.image idx
      have hS3 : S.card = 3 := by rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
      have hS3' : (S.image cycNext).card = 3 := by
        rw [Finset.card_image_of_injective _ cycNext_injective, hS3]
      have hinter_ne : (S ∩ S.image cycNext).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hdisj : Disjoint S (S.image cycNext) := Finset.disjoint_iff_inter_eq_empty.mpr hemp
        have hcard_u := Finset.card_union_of_disjoint hdisj
        have hle := Finset.card_le_univ (S ∪ S.image cycNext)
        rw [Fintype.card_fin] at hle; omega
      obtain ⟨t, ht⟩ := hinter_ne
      rcases Finset.mem_inter.mp ht with ⟨ht1, ht2⟩
      rcases Finset.mem_image.mp ht1 with ⟨b, _, rfl⟩
      rcases Finset.mem_image.mp ht2 with ⟨u, huS, hu_eq⟩
      rcases Finset.mem_image.mp huS with ⟨a, _, rfl⟩
      exact ⟨a, b, hu_eq.symm⟩
    obtain ⟨a, b, hab_next⟩ := hex_adj
    have hab : a ≠ b := fun h => by
      subst h; exact cycNext_ne_self (by omega) (idx a) hab_next.symm
    let Crot := C.rotate (idx a).val
    have hCrot : IsCycleList G Crot := hC.rotate (idx a).val
    have hC0' : Crot[0]'(by simp [Crot]; omega) = (F a).getLast (hF_ne a) := by
      simp only [Crot, List.getElem_rotate, zero_add, Nat.mod_eq_of_lt (idx a).isLt]; exact hidx a
    have hC1' : Crot[1]'(by simp [Crot]; omega) = (F b).getLast (hF_ne b) := by
      simp only [Crot, List.getElem_rotate]
      have : C[(1 + (idx a).val) % C.length]'(Nat.mod_lt _ (by omega)) = C[idx b] := by
        congr 1; rw [hab_next]; simp [cycNext, add_comm]
      exact this.trans (hidx b)
    obtain ⟨hQ3, hQnd, hQch, hQhd, hQlt, hQint⟩ :=
      fan_pair_path (C := Crot) (by rwa [List.mem_rotate]) (hF_len a) (hF_len b)
        (hF_nd a) (hF_nd b) (hF_ch a) (hF_ch b) (hF_hd a) (hF_hd b)
        (fun w hw hwc => hF_onlyC a w hw (List.mem_toFinset.mpr ((List.mem_rotate).mp hwc)))
        (fun w hw hwc => hF_onlyC b w hw (List.mem_toFinset.mpr ((List.mem_rotate).mp hwc)))
        (hF_disj a b hab)
    obtain ⟨C', hC', hgt⟩ := cycle_replace_arc_at_0_d hCrot (d := 1) le_rfl (by simp [Crot]; omega)
      hQ3 hQnd hQch (hQhd.trans hC0'.symm) (hQlt.trans hC1'.symm) hQint
    have := hmax C' hC'; simp only [Crot, List.length_rotate] at hgt; omega
  -- Helper for `C.length ∈ {6, 7, 8}`: index neighborhood on `C` of `v ∈ R`.
  let cnb (v : V) : Finset (Fin C.length) := Finset.univ.filter fun i : Fin C.length => G.Adj v C[i]
  have hcnb_card : ∀ v : V, (cnb v).card = (G.neighborFinset v ∩ C.toFinset).card := fun v => by
    have hbij : Finset.image (fun i : Fin C.length => C[i]) (cnb v) = G.neighborFinset v ∩ C.toFinset := by
      ext w; simp only [Finset.mem_image, cnb, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨hi, List.getElem_mem _⟩
      · rintro ⟨hadj, hwC⟩; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwC; exact ⟨⟨i, hi⟩, hadj, rfl⟩
    rw [← hbij, Finset.card_image_of_injective]
    intro i j h; exact Fin.ext (nodup_getElem_eq hC.2.1 i.isLt j.isLt h)
  have hcnb_ge : ∀ v ∈ R, 3 - (G.neighborFinset v ∩ R).card ≤ (cnb v).card := fun v _ => by
    rw [hcnb_card]
    have hdeg := hminDeg v
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
    have hpart : (G.neighborFinset v ∩ C.toFinset) ∪ (G.neighborFinset v ∩ R) = G.neighborFinset v := by
      ext w; simp only [Finset.mem_union, Finset.mem_inter, R, Finset.mem_compl]; tauto
    have hdj : Disjoint (G.neighborFinset v ∩ C.toFinset) (G.neighborFinset v ∩ R) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
    have hsum := Finset.card_union_of_disjoint hdj
    rw [hpart] at hsum; omega
  -- Split on `C.length ∈ {6, 7, 8}`!
  have h678 : C.length = 6 ∨ C.length = 7 ∨ C.length = 8 := by omega
  rcases h678 with hml | hml | hml
  · -- =====================================================================
    -- CASE `m = 6` (`R` has 3 vertices `{x, y, z}`).
    -- =====================================================================
    have hR3 : R.card = 3 := by omega
    -- Subcase 6a: some `w ∈ R` has 2 distinct neighbors `u, v ∈ R` (a 2-path `u — w — v` inside `R`).
    by_cases hP3 : ∃ u w v : V, u ∈ R ∧ w ∈ R ∧ v ∈ R ∧ u ≠ v ∧ G.Adj u w ∧ G.Adj w v
    · obtain ⟨u, w, v, huR, hwR, hvR, huv, huw, hwv⟩ := hP3
      -- By Fact 3, `u` and `v` CANNOT have two distinct neighbors on `C` (every pair on `C_6` has dist 1, 2, or 3!).
      have hno_dist_uv : ∀ i j : Fin C.length, i ≠ j → G.Adj u C[i] → ¬G.Adj v C[j] := by
        intro i j hij hui hvj
        let d := (j.val + 6 - i.val) % 6
        have hd_pos : 1 ≤ d ∧ d ≤ 5 := by
          have hi := i.isLt; have hj := j.isLt
          have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
          omega
        by_cases hd3 : d ≤ 3
        · have hj_eq : j = cycAdd i d := Fin.ext (by
            simp only [cycAdd, hml, d]; have hi := i.isLt; have hj := j.isLt; omega)
          exact longest_cycle_no_P3_dist123 hC hmax ((hR_mem u).mp huR) ((hR_mem w).mp hwR)
            ((hR_mem v).mp hvR) huv huw hwv i (d := d) hd_pos.1 hd3 (by omega) hui
            (by rw [congrArg (fun k : Fin C.length => C[k]) hj_eq.symm]; exact hvj)
        · -- Reverse direction: from `j` to `i`, distance is `6 - d ∈ {1, 2}`!
          have hi_eq : i = cycAdd j (6 - d) := Fin.ext (by
            simp only [cycAdd, hml, d]; have hi := i.isLt; have hj := j.isLt; omega)
          exact longest_cycle_no_P3_dist123 hC hmax ((hR_mem v).mp hvR) ((hR_mem w).mp hwR)
            ((hR_mem u).mp huR) huv.symm hwv.symm huw.symm j (d := 6 - d) (by omega) (by omega) (by omega) hvj
            (by rw [congrArg (fun k : Fin C.length => C[k]) hi_eq.symm]; exact hui)
      by_cases hadj_uv : G.Adj u v
      · -- `R = {u, w, v}` is a triangle `K_3`! Every pair in `R` has a 2-path in `R`, so `|N(R) ∩ C| ≤ 1`!
        have hR_eq : R = {u, w, v} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          · have hwu : w ≠ u := G.ne_of_adj huw.symm
            have hwv' : w ≠ v := G.ne_of_adj hwv
            rw [Finset.card_insert_of_notMem (by simp [hwu.symm, huv]),
                Finset.card_insert_of_notMem (by simp [hwv']), Finset.card_singleton]; omega
        have hno_any : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → ∀ i j : Fin C.length, i ≠ j → G.Adj a C[i] → ¬G.Adj b C[j] := by
          intro a ha b hb hab i j hij hai hbj
          -- The third vertex `c ∈ {u, w, v} \ {a, b}` forms a 2-path `a — c — b`!
          have h3rd : ∃ c ∈ R, G.Adj a c ∧ G.Adj c b := by
            rw [hR_eq] at ha hb
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
            · exact (hab rfl).elim
            · exact ⟨v, hvR, hadj_uv, hwv.symm⟩
            · exact ⟨w, hwR, huw, hwv⟩
            · exact ⟨v, hvR, hwv, hadj_uv.symm⟩
            · exact (hab rfl).elim
            · exact ⟨u, huR, huw.symm, hadj_uv⟩
            · exact ⟨w, hwR, hwv.symm, huw.symm⟩
            · exact ⟨u, huR, hadj_uv.symm, huw⟩
            · exact (hab rfl).elim
          obtain ⟨c, hcR, hac, hcb⟩ := h3rd
          let d := (j.val + 6 - i.val) % 6
          have hd_pos : 1 ≤ d ∧ d ≤ 5 := by
            have hi := i.isLt; have hj := j.isLt; have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
          by_cases hd3 : d ≤ 3
          · have hj_eq : j = cycAdd i d := Fin.ext (by simp only [cycAdd, hml, d]; have hi := i.isLt; have hj := j.isLt; omega)
            exact longest_cycle_no_P3_dist123 hC hmax ((hR_mem a).mp ha) ((hR_mem c).mp hcR)
              ((hR_mem b).mp hb) hab hac hcb i (d := d) hd_pos.1 hd3 (by omega) hai
              (by rw [congrArg (fun k : Fin C.length => C[k]) hj_eq.symm]; exact hbj)
          · have hi_eq : i = cycAdd j (6 - d) := Fin.ext (by simp only [cycAdd, hml, d]; have hi := i.isLt; have hj := j.isLt; omega)
            exact longest_cycle_no_P3_dist123 hC hmax ((hR_mem b).mp hb) ((hR_mem c).mp hcR)
              ((hR_mem a).mp ha) hab.symm hcb.symm hac.symm j (d := 6 - d) (by omega) (by omega) (by omega) hbj
              (by rw [congrArg (fun k : Fin C.length => C[k]) hi_eq.symm]; exact hai)
        -- Every `r ∈ R` has `|N(r) ∩ C| ≥ 1`, and ALL such neighbors must coincide with a single vertex `c₀ ∈ C`!
        have hu_nb : (cnb u).Nonempty := Finset.card_pos.mp (by
          have h1 := hcnb_ge u huR
          have h2 : (G.neighborFinset u ∩ R).card ≤ 2 := by
            have hsub : G.neighborFinset u ∩ R ⊆ R.erase u := fun z hz =>
              Finset.mem_erase.mpr ⟨G.ne_of_adj ((SimpleGraph.mem_neighborFinset G u z).mp (Finset.mem_inter.mp hz).1).symm,
                (Finset.mem_inter.mp hz).2⟩
            have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem huR] at this; omega
          omega)
        obtain ⟨i₀, hi₀⟩ := hu_nb
        have hui₀ : G.Adj u C[i₀] := (Finset.mem_filter.mp hi₀).2
        have hS_sep : ∀ a ∈ R, ∀ b ∈ C.toFinset.erase C[i₀], ¬G.Adj a b := by
          intro a ha b hb hab
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (Finset.mem_of_mem_erase hb))
          have hji₀ : (⟨j, hj⟩ : Fin C.length) ≠ i₀ := fun h =>
            (Finset.mem_erase.mp hb).1 (congrArg (fun k : Fin C.length => C[k]) h)
          by_cases hau : a = u
          · subst hau
            -- `v` also has a neighbor on `C`, which must be `i₀` AND cannot be `≠ j` → contradiction!
            have hv_nb : (cnb v).Nonempty := Finset.card_pos.mp (by
              have h1 := hcnb_ge v hvR
              have h2 : (G.neighborFinset v ∩ R).card ≤ 2 := by
                have hsub : G.neighborFinset v ∩ R ⊆ R.erase v := fun z hz =>
                  Finset.mem_erase.mpr ⟨G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v z).mp (Finset.mem_inter.mp hz).1).symm,
                    (Finset.mem_inter.mp hz).2⟩
                have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hvR] at this; omega
              omega)
            obtain ⟨k, hk⟩ := hv_nb
            have hvk : G.Adj v C[k] := (Finset.mem_filter.mp hk).2
            by_cases hki : k = i₀
            · exact hno_dist_uv ⟨j, hj⟩ k (hki ▸ hji₀) hab hvk
            · exact hno_dist_uv i₀ k (Ne.symm hki) hui₀ hvk
          · exact hno_any u huR a ha (Ne.symm hau) i₀ ⟨j, hj⟩ hji₀.symm hui₀ hab
        exact not_isKConnected_of_cut_partition (S := {C[i₀]}) (A := R) (B := C.toFinset.erase C[i₀])
          (by simp) (Finset.card_pos.mp (by omega))
          (Finset.card_pos.mp (by
            have hmem_i₀ : C[i₀] ∈ C.toFinset := List.mem_toFinset.mpr (List.getElem_mem i₀.isLt)
            rw [Finset.card_erase_of_mem hmem_i₀, List.toFinset_card_of_nodup hC.2.1]; omega))
          (by rw [Finset.disjoint_singleton_right]; exact fun h => ((hR_mem _).mp h) (List.getElem_mem _))
          (by rw [Finset.disjoint_singleton_right]; exact Finset.notMem_erase _ _)
          (by rw [Finset.disjoint_left]; intro z hz1 hz2; exact ((hR_mem z).mp hz1) (List.mem_toFinset.mp (Finset.mem_of_mem_erase hz2)))
          hS_sep (fun z => by
            by_cases hzc : z = C[i₀]
            · exact Or.inl (by simp [hzc])
            · by_cases hzR : z ∈ R
              · exact Or.inr (Or.inl hzR)
              · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hzc, by simpa [R] using hzR⟩))) h3conn
      · -- `¬G.Adj u v`: both `u` and `v` have ONLY `w` as neighbor in `R`, so `|cnb u| ≥ 2` and `|cnb v| ≥ 2`!
        have hR_eq : R = {u, w, v} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          · have hwu : w ≠ u := G.ne_of_adj huw.symm; have hwv' : w ≠ v := G.ne_of_adj hwv
            rw [Finset.card_insert_of_notMem (by simp [hwu.symm, huv]),
                Finset.card_insert_of_notMem (by simp [hwv']), Finset.card_singleton]; omega
        have hu_R1 : (G.neighborFinset u ∩ R).card ≤ 1 := by
          have hsub : G.neighborFinset u ∩ R ⊆ {w} := fun z hz => by
            rcases Finset.mem_inter.mp hz with ⟨hn, hzr⟩
            have huz : G.Adj u z := (SimpleGraph.mem_neighborFinset G u z).mp hn
            rw [hR_eq] at hzr; simp only [Finset.mem_insert, Finset.mem_singleton] at hzr
            rcases hzr with rfl | rfl | rfl
            · exact (G.loopless.irrefl _ huz).elim
            · simp
            · exact (hadj_uv huz).elim
          exact (Finset.card_le_card hsub).trans (by simp)
        have hv_R1 : (G.neighborFinset v ∩ R).card ≤ 1 := by
          have hsub : G.neighborFinset v ∩ R ⊆ {w} := fun z hz => by
            rcases Finset.mem_inter.mp hz with ⟨hn, hzr⟩
            have hvz : G.Adj v z := (SimpleGraph.mem_neighborFinset G v z).mp hn
            rw [hR_eq] at hzr; simp only [Finset.mem_insert, Finset.mem_singleton] at hzr
            rcases hzr with rfl | rfl | rfl
            · exact (hadj_uv hvz.symm).elim
            · simp
            · exact (G.loopless.irrefl _ hvz).elim
          exact (Finset.card_le_card hsub).trans (by simp)
        have hcu2 : 2 ≤ (cnb u).card := by have := hcnb_ge u huR; omega
        have hcv2 : 2 ≤ (cnb v).card := by have := hcnb_ge v hvR; omega
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (cnb u).card)
        obtain ⟨j, hj⟩ := Finset.card_pos.mp (by
          have : (cnb v).card - 1 ≤ ((cnb v).erase i).card := by
            by_cases h : i ∈ cnb v
            · rw [Finset.card_erase_of_mem h]
            · rw [Finset.erase_eq_of_notMem h]; omega
          omega : 0 < ((cnb v).erase i).card)
        exact hno_dist_uv i j (Finset.mem_erase.mp hj).1.symm (Finset.mem_filter.mp hi).2
          (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
    · -- No 2-path in `R`: either `R` has a single edge `x — y` + isolated `z`, OR `R` is independent!
      push Not at hP3
      by_cases hedge : ∃ x y : V, x ∈ R ∧ y ∈ R ∧ G.Adj x y
      · obtain ⟨x, y, hxR, hyR, hxy⟩ := hedge
        have hxy_ne : x ≠ y := G.ne_of_adj hxy
        -- No other vertex in `R` is adjacent to `x` or `y`!
        have hx_R1 : (G.neighborFinset x ∩ R).card ≤ 1 := by
          have hsub : G.neighborFinset x ∩ R ⊆ {y} := fun z hz => by
            rcases Finset.mem_inter.mp hz with ⟨hn, hzr⟩
            have hxz : G.Adj x z := (SimpleGraph.mem_neighborFinset G x z).mp hn
            by_contra hzy; simp only [Finset.mem_singleton] at hzy
            exact hP3 z x y hzr hxR hyR hzy hxz.symm hxy
          exact (Finset.card_le_card hsub).trans (by simp)
        have hy_R1 : (G.neighborFinset y ∩ R).card ≤ 1 := by
          have hsub : G.neighborFinset y ∩ R ⊆ {x} := fun z hz => by
            rcases Finset.mem_inter.mp hz with ⟨hn, hzr⟩
            have hyz : G.Adj y z := (SimpleGraph.mem_neighborFinset G y z).mp hn
            by_contra hzx; simp only [Finset.mem_singleton] at hzx
            exact hP3 x y z hxR hyR hzr (Ne.symm hzx) hxy hyz
          exact (Finset.card_le_card hsub).trans (by simp)
        have hcx2 : 2 ≤ (cnb x).card := by have := hcnb_ge x hxR; omega
        have hcy2 : 2 ≤ (cnb y).card := by have := hcnb_ge y hyR; omega
        -- By Fact 2, for any `i ∈ cnb x` and `j ∈ cnb y`, `j.val = i.val` or `(j.val + 6 - i.val) % 6 = 3`!
        have hantip : ∀ i ∈ cnb x, ∀ j ∈ cnb y, j = i ∨ j = cycAdd i 3 := by
          intro i hi j hj
          have hxi := (Finset.mem_filter.mp hi).2; have hyj := (Finset.mem_filter.mp hj).2
          let d := (j.val + 6 - i.val) % 6
          have hd_lt : d < 6 := Nat.mod_lt _ (by omega)
          interval_cases hd : d
          · left; exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
          · exfalso
            have hje : j = cycAdd i 1 := Fin.ext (by simp only [cycAdd, hml]; have := i.isLt; have := j.isLt; omega)
            exact longest_cycle_no_edge_dist12 hC hmax ((hR_mem x).mp hxR) ((hR_mem y).mp hyR) hxy i
              le_rfl (by omega) (by omega) hxi (hje ▸ hyj)
          · exfalso
            have hje : j = cycAdd i 2 := Fin.ext (by simp only [cycAdd, hml]; have := i.isLt; have := j.isLt; omega)
            exact longest_cycle_no_edge_dist12 hC hmax ((hR_mem x).mp hxR) ((hR_mem y).mp hyR) hxy i
              (by omega) le_rfl (by omega) hxi (hje ▸ hyj)
          · right; exact Fin.ext (by simp only [cycAdd, hml]; have := i.isLt; have := j.isLt; omega)
          · exfalso
            have hie : i = cycAdd j 2 := Fin.ext (by simp only [cycAdd, hml]; have := i.isLt; have := j.isLt; omega)
            exact longest_cycle_no_edge_dist12 hC hmax ((hR_mem y).mp hyR) ((hR_mem x).mp hxR) hxy.symm j
              (by omega) le_rfl (by omega) hyj (hie ▸ hxi)
          · exfalso
            have hie : i = cycAdd j 1 := Fin.ext (by simp only [cycAdd, hml]; have := i.isLt; have := j.isLt; omega)
            exact longest_cycle_no_edge_dist12 hC hmax ((hR_mem y).mp hyR) ((hR_mem x).mp hxR) hxy.symm j
              le_rfl (by omega) (by omega) hyj (hie ▸ hxi)
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (cnb x).card)
        let j₀ := cycAdd i₀ 3
        have hcy_sub : cnb y ⊆ {i₀, j₀} := fun j hj => by
          rcases hantip i₀ hi₀ j hj with rfl | rfl <;> simp [j₀]
        have hcy_eq : cnb y = {i₀, j₀} := Finset.eq_of_subset_of_card_le hcy_sub
          (le_trans (Finset.card_le_two) hcy2)
        have hcx_sub : cnb x ⊆ {i₀, j₀} := fun i hi => by
          have hi₀_y : i₀ ∈ cnb y := by rw [hcy_eq]; simp
          rcases hantip i hi i₀ hi₀_y with h | h
          · simp [h]
          · have : i = j₀ := Fin.ext (by
              have hv := congrArg Fin.val h; simp only [cycAdd, j₀, hml] at hv ⊢
              have := i.isLt; have := i₀.isLt; omega)
            simp [this]
        -- Thus `S := {C[i₀], C[j₀]}` (`|S| ≤ 2`) separates `{x, y}` from `V \ (S ∪ {x, y})`!
        let S : Finset V := {C[i₀], C[j₀]}
        have hScard : S.card < 3 := lt_of_le_of_lt Finset.card_le_two (by omega)
        let B : Finset V := (S ∪ {x, y})ᶜ
        have hB_ne : B.Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_compl, hcard]
          have : (S ∪ {x, y}).card ≤ S.card + ({x, y} : Finset V).card := Finset.card_union_le _ _
          have : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
          omega)
        have hno_edge : ∀ a ∈ ({x, y} : Finset V), ∀ b ∈ B, ¬G.Adj a b := by
          intro a ha b hb hab
          have hbS : b ∉ S := fun h => (Finset.mem_compl.mp hb) (Finset.mem_union_left _ h)
          have hbxy : b ∉ ({x, y} : Finset V) := fun h => (Finset.mem_compl.mp hb) (Finset.mem_union_right _ h)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hbxy
          by_cases hbR : b ∈ R
          · rcases ha with hax | hay
            · rw [hax] at hab; exact hP3 b x y hbR hxR hyR (fun h => hbxy (Or.inr h)) hab.symm hxy
            · rw [hay] at hab; exact hP3 x y b hxR hyR hbR (fun h => hbxy (Or.inl h.symm)) hxy hab
          · have hbC : b ∈ C := by simpa [R] using hbR
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hbC
            have hk_in : ⟨k, hk⟩ ∈ ({i₀, j₀} : Finset (Fin C.length)) := by
              rcases ha with hax | hay
              · rw [hax] at hab; exact hcx_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
              · rw [hay] at hab; exact hcy_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk_in
            rcases hk_in with h | h <;> exact hbS (by simp [S, ← h])
        exact not_isKConnected_of_cut_partition (S := S) (A := {x, y}) (B := B)
          hScard (by simp) hB_ne
          (by rw [Finset.disjoint_left]; intro a ha haS
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha haS
              rcases ha with rfl | rfl <;> rcases haS with h | h <;>
                first | exact ((hR_mem _).mp hxR) (h ▸ List.getElem_mem _) | exact ((hR_mem _).mp hyR) (h ▸ List.getElem_mem _))
          (by rw [Finset.disjoint_left]; intro b hb hbS; exact (Finset.mem_compl.mp hb) (Finset.mem_union_left _ hbS))
          (by rw [Finset.disjoint_left]; intro a ha haB; exact (Finset.mem_compl.mp haB) (Finset.mem_union_right _ ha))
          hno_edge (fun v => by
            by_cases hv : v ∈ S ∪ {x, y}
            · rcases Finset.mem_union.mp hv with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Finset.mem_compl.mpr hv))) h3conn
      · -- Subcase 6c: `R` is an independent set of size 3!
        -- Each `r ∈ R` has `|cnb r| ≥ 3` and no consecutive pair on `C_6`, so `cnb r = {0,2,4}` or `{1,3,5}`!
        push Not at hedge
        let E0 : Finset (Fin C.length) := Finset.univ.filter fun i : Fin C.length => i.val % 2 = 0
        let E1 : Finset (Fin C.length) := Finset.univ.filter fun i : Fin C.length => i.val % 2 = 1
        have hE0_card : E0.card = 3 := by
          have : E0 = {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩} := by
            ext ⟨k, hk⟩; simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
          rw [this, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
              Finset.card_pair (by simp [Fin.ext_iff])]
        have hE1_card : E1.card = 3 := by
          have : E1 = {⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩} := by
            ext ⟨k, hk⟩; simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
          rw [this, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
              Finset.card_pair (by simp [Fin.ext_iff])]
        have hr_EO : ∀ r ∈ R, cnb r = E0 ∨ cnb r = E1 := by
          intro r hr
          have hnoR : G.neighborFinset r ∩ R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw =>
            hedge r w hr (Finset.mem_inter.mp hw).2 ((SimpleGraph.mem_neighborFinset G r w).mp (Finset.mem_inter.mp hw).1)
          have h3r : 3 ≤ (cnb r).card := by have := hcnb_ge r hr; rw [hnoR, Finset.card_empty] at this; omega
          -- Check if `0, 1, 2, 3, 4, 5` are in `cnb r` using `longest_cycle_no_consec`:
          have hnc : ∀ i ∈ cnb r, cycNext i ∉ cnb r := fun i hi hn =>
            longest_cycle_no_consec hC hmax ((hR_mem r).mp hr) i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hn).2
          have hpair : ∀ k : ℕ, (hk : k < 6) →
              ({⟨k, by omega⟩, cycNext ⟨k, by omega⟩} ∩ cnb r).card ≤ 1 := by
            intro k hk; by_contra h2; push Not at h2
            have hsub : {⟨k, by omega⟩, cycNext ⟨k, by omega⟩} ⊆ cnb r := by
              have hcard2 : ({⟨k, by omega⟩, cycNext ⟨k, by omega⟩} : Finset (Fin C.length)).card = 2 :=
                Finset.card_pair (cycNext_ne_self (by omega) _).symm
              have heq : ({⟨k, by omega⟩, cycNext ⟨k, by omega⟩} : Finset (Fin C.length)) ∩ cnb r =
                  {⟨k, by omega⟩, cycNext ⟨k, by omega⟩} :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard2]; omega)
              rw [← heq]; exact Finset.inter_subset_right
            exact hnc ⟨k, by omega⟩ (hsub (by simp)) (hsub (by simp))
          by_cases h0 : (⟨0, by omega⟩ : Fin C.length) ∈ cnb r
          · left
            -- `0 ∈ cnb r` forces `1, 5 ∉ cnb r`; since `|cnb r| ≥ 3` and `cnb r` can take at most 1 from `{2, 3}` and at most 1 from `{3, 4}`...
            have h1n : (⟨1, by omega⟩ : Fin C.length) ∉ cnb r := by
              have := hnc ⟨0, by omega⟩ h0; simpa [cycNext, hml] using this
            have h5n : (⟨5, by omega⟩ : Fin C.length) ∉ cnb r := fun h5 => by
              have := hnc ⟨5, by omega⟩ h5; simp only [cycNext, hml] at this; exact this h0
            have h3n : (⟨3, by omega⟩ : Fin C.length) ∉ cnb r := fun h3 => by
              have h2n : (⟨2, by omega⟩ : Fin C.length) ∉ cnb r := fun h2 => by
                have := hnc ⟨2, by omega⟩ h2; simp only [cycNext, hml] at this; exact this h3
              have h4n : (⟨4, by omega⟩ : Fin C.length) ∉ cnb r := by
                have := hnc ⟨3, by omega⟩ h3; simpa [cycNext, hml] using this
              have hsub : cnb r ⊆ {⟨0, by omega⟩, ⟨3, by omega⟩} := fun k hk => by
                rcases k with ⟨kv, hkv⟩
                have : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
              have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
            have hsub : cnb r ⊆ E0 := fun k hk => by
              rcases k with ⟨kv, hkv⟩
              have : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl
              · simp [E0]
              · exact (h1n hk).elim
              · simp [E0]
              · exact (h3n hk).elim
              · simp [E0]
              · exact (h5n hk).elim
            exact Finset.eq_of_subset_of_card_le hsub (by omega)
          · right
            -- `0 ∉ cnb r`: if `2 ∈ cnb r` then `1, 3 ∉ cnb r`, leaving `⊆ {2, 4, 5}` of which at most 1 of `{4, 5}`, so `≤ 2`!
            have h2n : (⟨2, by omega⟩ : Fin C.length) ∉ cnb r := fun h2 => by
              have h1n : (⟨1, by omega⟩ : Fin C.length) ∉ cnb r := fun h1 => by
                have := hnc ⟨1, by omega⟩ h1; simp only [cycNext, hml] at this; exact this h2
              have h3n : (⟨3, by omega⟩ : Fin C.length) ∉ cnb r := by
                have := hnc ⟨2, by omega⟩ h2; simpa [cycNext, hml] using this
              have h45 := hpair 4 (by omega)
              have hsub : cnb r ⊆ insert ⟨2, by omega⟩ ({⟨4, by omega⟩, cycNext ⟨4, by omega⟩} ∩ cnb r) := fun k hk => by
                rcases k with ⟨kv, hkv⟩
                have : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl
                · exact (h0 hk).elim
                · exact (h1n hk).elim
                · simp
                · exact (h3n hk).elim
                · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨by simp, hk⟩)
                · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨by simp [cycNext, hml], hk⟩)
              have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); omega
            have h4n : (⟨4, by omega⟩ : Fin C.length) ∉ cnb r := fun h4 => by
              have h3n : (⟨3, by omega⟩ : Fin C.length) ∉ cnb r := fun h3 => by
                have := hnc ⟨3, by omega⟩ h3; simp only [cycNext, hml] at this; exact this h4
              have h5n : (⟨5, by omega⟩ : Fin C.length) ∉ cnb r := by
                have := hnc ⟨4, by omega⟩ h4; simpa [cycNext, hml] using this
              have hsub : cnb r ⊆ {⟨1, by omega⟩, ⟨4, by omega⟩} := fun k hk => by
                rcases k with ⟨kv, hkv⟩
                have : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
              have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
            have hsub : cnb r ⊆ E1 := fun k hk => by
              rcases k with ⟨kv, hkv⟩
              have : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl
              · exact (h0 hk).elim
              · simp [E1]
              · exact (h2n hk).elim
              · simp [E1]
              · exact (h4n hk).elim
              · simp [E1]
            exact Finset.eq_of_subset_of_card_le hsub (by omega)
        -- Pigeonhole on `R` (`|R| = 3`) into `{E0, E1}` gives two distinct `u, v ∈ R` with `cnb u = cnb v`!
        have hex_same : ∃ u ∈ R, ∃ v ∈ R, u ≠ v ∧ cnb u = cnb v := by
          let R0 := R.filter fun r => cnb r = E0
          let R1 := R.filter fun r => cnb r = E1
          have hunion : R0 ∪ R1 = R := by
            ext r; simp only [R0, R1, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun h => h.elim And.left And.left, fun hr => (hr_EO r hr).elim (fun h => Or.inl ⟨hr, h⟩) (fun h => Or.inr ⟨hr, h⟩)⟩
          have hsum : R.card ≤ R0.card + R1.card := by rw [← hunion]; exact Finset.card_union_le _ _
          by_cases h2 : 2 ≤ R0.card
          · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < R0.card)
            exact ⟨u, (Finset.mem_filter.mp hu).1, v, (Finset.mem_filter.mp hv).1, huv,
              (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm⟩
          · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < R1.card)
            exact ⟨u, (Finset.mem_filter.mp hu).1, v, (Finset.mem_filter.mp hv).1, huv,
              (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm⟩
        obtain ⟨u, huR, v, hvR, huv, hcnb_eq⟩ := hex_same
        -- Let `I := {u, v} ∪ (cnb u).image (fun i => C[cycNext i])` → independent set of size `2 + 3 = 5`!
        let Ssucc : Finset V := (cnb u).image fun i : Fin C.length => C[cycNext i]
        have hSsucc_card : Ssucc.card = 3 := by
          rw [Finset.card_image_of_injective]
          · rcases hr_EO u huR with h | h <;> rw [h] <;> [exact hE0_card; exact hE1_card]
          · intro i j h; exact cycNext_injective (Fin.ext (nodup_getElem_eq hC.2.1 (cycNext i).isLt (cycNext j).isLt h))
        let I : Finset V := insert u (insert v Ssucc)
        have hI_ind : IsIndepFinset G I := by
          intro a ha b hb hab
          have hno_uS : ∀ i ∈ cnb u, ¬G.Adj u C[cycNext i] := fun i hi =>
            longest_cycle_no_consec hC hmax ((hR_mem u).mp huR) i (Finset.mem_filter.mp hi).2
          have hno_vS : ∀ i ∈ cnb u, ¬G.Adj v C[cycNext i] := fun i hi =>
            longest_cycle_no_consec hC hmax ((hR_mem v).mp hvR) i
              (Finset.mem_filter.mp (show i ∈ cnb v from hcnb_eq ▸ hi)).2
          simp only [I, Ssucc, Finset.mem_insert, Finset.mem_image] at ha hb
          rcases ha with rfl | rfl | ⟨i, hi, rfl⟩ <;> rcases hb with rfl | rfl | ⟨j, hj, rfl⟩
          · exact G.loopless.irrefl _ hab
          · exact hedge a b huR hvR hab
          · exact hno_uS j hj hab
          · exact hedge a b hvR huR hab
          · exact G.loopless.irrefl _ hab
          · exact hno_vS j hj hab
          · exact hno_uS i hi hab.symm
          · exact hno_vS i hi hab.symm
          · by_cases hij : i = j
            · subst hij; exact G.loopless.irrefl _ hab
            · exact longest_cycle_no_succ_adj hC hmax ((hR_mem u).mp huR) hij
                (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hab
        have hu_notS : u ∉ Ssucc := fun h => by
          rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact ((hR_mem u).mp huR) (hi ▸ List.getElem_mem _)
        have hv_notS : v ∉ Ssucc := fun h => by
          rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact ((hR_mem v).mp hvR) (hi ▸ List.getElem_mem _)
        have hI_card : I.card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [huv, hu_notS]),
              Finset.card_insert_of_notMem hv_notS, hSsucc_card]
        have := halpha4 I hI_ind; omega
  · -- =====================================================================
    -- CASE `m = 7` (`R = {x, y}` has 2 vertices).
    -- =====================================================================
    have hR2 : R.card = 2 := by omega
    obtain ⟨x, hxR, y, hyR, hxy_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
    have hR_eq : R = {x, y} := (Finset.eq_of_subset_of_card_le
      (fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
      (by rw [Finset.card_pair hxy_ne]; omega)).symm
    by_cases hxy : G.Adj x y
    · -- Subcase 7a: `G.Adj x y` → `|cnb x| ≥ 2`, `|cnb y| ≥ 2`, and `cnb x, cnb y` collapse to a shared 2-set!
      have hcx2 : 2 ≤ (cnb x).card := by
        have h1 := hcnb_ge x hxR
        have h2 : (G.neighborFinset x ∩ R).card ≤ 1 := by
          have hsub : G.neighborFinset x ∩ R ⊆ {y} := fun z hz => by
            rcases Finset.mem_inter.mp hz with ⟨hn, hzr⟩
            rw [hR_eq] at hzr; simp only [Finset.mem_insert, Finset.mem_singleton] at hzr
            rcases hzr with hzx | hzy
            · rw [hzx] at hn; exact (G.loopless.irrefl _ ((SimpleGraph.mem_neighborFinset G x x).mp hn)).elim
            · simp [hzy]
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
      have hcy2 : 2 ≤ (cnb y).card := by
        have h1 := hcnb_ge y hyR
        have h2 : (G.neighborFinset y ∩ R).card ≤ 1 := by
          have hsub : G.neighborFinset y ∩ R ⊆ {x} := fun z hz => by
            rcases Finset.mem_inter.mp hz with ⟨hn, hzr⟩
            rw [hR_eq] at hzr; simp only [Finset.mem_insert, Finset.mem_singleton] at hzr
            rcases hzr with hzx | hzy
            · simp [hzx]
            · rw [hzy] at hn; exact (G.loopless.irrefl _ ((SimpleGraph.mem_neighborFinset G y y).mp hn)).elim
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
      -- For any `i ∈ cnb x` and `j ∈ cnb y`, `(j - i) % 7 ∈ {0, 3, 4}`!
      have hdist : ∀ i ∈ cnb x, ∀ j ∈ cnb y, j = i ∨ j = cycAdd i 3 ∨ j = cycAdd i 4 := by
        intro i hi j hj
        have hxi := (Finset.mem_filter.mp hi).2; have hyj := (Finset.mem_filter.mp hj).2
        let d := (j.val + 7 - i.val) % 7
        have hd_lt : d < 7 := Nat.mod_lt _ (by omega)
        interval_cases hd : d
        · left; exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
        · exfalso
          have hje : j = cycAdd i 1 := Fin.ext (by simp only [cycAdd, hml]; have := i.isLt; have := j.isLt; omega)
          exact longest_cycle_no_edge_dist12 hC hmax ((hR_mem x).mp hxR) ((hR_mem y).mp hyR) hxy i
            le_rfl (by omega) (by omega) hxi (hje ▸ hyj)
        · exfalso
          have hje : j = cycAdd i 2 := Fin.ext (by simp only [cycAdd, hml]; have := i.isLt; have := j.isLt; omega)
          exact longest_cycle_no_edge_dist12 hC hmax ((hR_mem x).mp hxR) ((hR_mem y).mp hyR) hxy i
            (by omega) le_rfl (by omega) hxi (hje ▸ hyj)
        · right; left; exact Fin.ext (by simp only [cycAdd, hml]; have := i.isLt; have := j.isLt; omega)
        · right; right; exact Fin.ext (by simp only [cycAdd, hml]; have := i.isLt; have := j.isLt; omega)
        · exfalso
          have hie : i = cycAdd j 2 := Fin.ext (by simp only [cycAdd, hml]; have := i.isLt; have := j.isLt; omega)
          exact longest_cycle_no_edge_dist12 hC hmax ((hR_mem y).mp hyR) ((hR_mem x).mp hxR) hxy.symm j
            (by omega) le_rfl (by omega) hyj (hie ▸ hxi)
        · exfalso
          have hie : i = cycAdd j 1 := Fin.ext (by simp only [cycAdd, hml]; have := i.isLt; have := j.isLt; omega)
          exact longest_cycle_no_edge_dist12 hC hmax ((hR_mem y).mp hyR) ((hR_mem x).mp hxR) hxy.symm j
            le_rfl (by omega) (by omega) hyj (hie ▸ hxi)
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (cnb x).card)
      -- Since `cycAdd i₀ 3` and `cycAdd i₀ 4` are consecutive on `C_7`, `cnb y` CANNOT contain both!
      have hnot_both : ¬(cycAdd i₀ 3 ∈ cnb y ∧ cycAdd i₀ 4 ∈ cnb y) := by
        rintro ⟨h3, h4⟩
        have hnext : cycNext (cycAdd i₀ 3) = cycAdd i₀ 4 := Fin.ext (by
          simp only [cycNext, cycAdd, hml]; have := i₀.isLt; omega)
        exact longest_cycle_no_consec hC hmax ((hR_mem y).mp hyR) (cycAdd i₀ 3)
          (Finset.mem_filter.mp h3).2
          (by rw [congrArg (fun k : Fin C.length => C[k]) hnext]; exact (Finset.mem_filter.mp h4).2)
      -- Hence `cnb y ⊆ {i₀, j₀}` for `j₀ = cycAdd i₀ 3` or `cycAdd i₀ 4`, forcing `cnb x ∪ cnb y ⊆ {i₀, j₀}`!
      have hpair_cut : ∃ j₀ : Fin C.length, cnb x ⊆ {i₀, j₀} ∧ cnb y ⊆ {i₀, j₀} := by
        by_cases h3 : cycAdd i₀ 3 ∈ cnb y
        · have h4 : cycAdd i₀ 4 ∉ cnb y := fun h => hnot_both ⟨h3, h⟩
          have hcy_sub : cnb y ⊆ {i₀, cycAdd i₀ 3} := fun j hj => by
            rcases hdist i₀ hi₀ j hj with rfl | rfl | rfl
            · simp
            · simp
            · exact (h4 hj).elim
          have hcy_eq : cnb y = {i₀, cycAdd i₀ 3} :=
            Finset.eq_of_subset_of_card_le hcy_sub (le_trans Finset.card_le_two hcy2)
          refine ⟨cycAdd i₀ 3, fun i hi => ?_, hcy_sub⟩
          have h1 := hdist i hi i₀ (by rw [hcy_eq]; simp)
          have h2 := hdist i hi (cycAdd i₀ 3) (by rw [hcy_eq]; simp)
          have : i = i₀ ∨ i = cycAdd i₀ 3 := by
            rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
            all_goals try (left; exact h1.symm)
            all_goals try (right; exact h2.symm)
            all_goals
              exfalso
              have hv1 := congrArg Fin.val h1
              have hv2 := congrArg Fin.val h2
              simp only [cycAdd, hml] at hv1 hv2
              have := i.isLt
              have := i₀.isLt
              omega
          rcases this with rfl | rfl <;> simp
        · have hcy_sub : cnb y ⊆ {i₀, cycAdd i₀ 4} := fun j hj => by
            rcases hdist i₀ hi₀ j hj with rfl | rfl | rfl
            · simp
            · exact (h3 hj).elim
            · simp
          have hcy_eq : cnb y = {i₀, cycAdd i₀ 4} :=
            Finset.eq_of_subset_of_card_le hcy_sub (le_trans Finset.card_le_two hcy2)
          refine ⟨cycAdd i₀ 4, fun i hi => ?_, hcy_sub⟩
          have h1 := hdist i hi i₀ (by rw [hcy_eq]; simp)
          have h2 := hdist i hi (cycAdd i₀ 4) (by rw [hcy_eq]; simp)
          have : i = i₀ ∨ i = cycAdd i₀ 4 := by
            rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
            all_goals try (left; exact h1.symm)
            all_goals try (right; exact h2.symm)
            all_goals
              exfalso
              have hv1 := congrArg Fin.val h1
              have hv2 := congrArg Fin.val h2
              simp only [cycAdd, hml] at hv1 hv2
              have := i.isLt
              have := i₀.isLt
              omega
          rcases this with rfl | rfl <;> simp
      obtain ⟨j₀, hcx_sub, hcy_sub⟩ := hpair_cut
      let S : Finset V := {C[i₀], C[j₀]}
      let B : Finset V := (S ∪ R)ᶜ
      have hB_ne : B.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_compl, hcard]
        have : (S ∪ R).card ≤ S.card + R.card := Finset.card_union_le _ _
        have : S.card ≤ 2 := Finset.card_le_two; omega)
      exact not_isKConnected_of_cut_partition (S := S) (A := R) (B := B)
        (lt_of_le_of_lt Finset.card_le_two (by omega)) (Finset.card_pos.mp (by omega)) hB_ne
        (by rw [Finset.disjoint_left]; intro a ha haS; simp only [S, Finset.mem_insert, Finset.mem_singleton] at haS
            rcases haS with rfl | rfl <;> exact ((hR_mem _).mp ha) (List.getElem_mem _))
        (by rw [Finset.disjoint_left]; intro b hb hbS; exact (Finset.mem_compl.mp hb) (Finset.mem_union_left _ hbS))
        (by rw [Finset.disjoint_left]; intro a ha haB; exact (Finset.mem_compl.mp haB) (Finset.mem_union_right _ ha))
        (fun a ha b hb hab => by
          have hbS : b ∉ S := fun h => (Finset.mem_compl.mp hb) (Finset.mem_union_left _ h)
          have hbR : b ∉ R := fun h => (Finset.mem_compl.mp hb) (Finset.mem_union_right _ h)
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (by simpa [R] using hbR : b ∈ C)
          rw [hR_eq] at ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          have hk_in : ⟨k, hk⟩ ∈ ({i₀, j₀} : Finset (Fin C.length)) := by
            rcases ha with rfl | rfl
            · exact hcx_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
            · exact hcy_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk_in
          rcases hk_in with h | h <;> exact hbS (by simp [S, ← h]))
        (fun v => by
          by_cases hv : v ∈ S ∪ R
          · rcases Finset.mem_union.mp hv with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Finset.mem_compl.mpr hv))) h3conn
    · -- Subcase 7b: `¬G.Adj x y` → both `cnb x` and `cnb y` are 3-element non-consecutive subsets of `C_7`!
      -- Rotate `C` so `cnb x = {0, 2, 4}` (every 3-element non-consecutive subset of `Fin 7` is a rotation of `{0, 2, 4}`!).
      have hnonconsec_7 : ∀ (A : Finset (Fin 7)), 3 ≤ A.card →
          (∀ i ∈ A, cycNext i ∉ A) → ∃ r : Fin 7, A = {r, cycAdd r 2, cycAdd r 4} := by
        intro A hA3 hnc
        -- Check all `r : Fin 7` such that `r ∈ A ∧ cycAdd r 2 ∈ A ∧ cycAdd r 4 ∈ A`:
        have hcard_eq : A.card = 3 := by
          have hle : A.card ≤ 3 := by
            -- By pigeonhole, `A` and `A.image cycNext` are disjoint, and `A.card + A.card ≤ 7` → `A.card ≤ 3`!
            have hdj : Disjoint A (A.image cycNext) := by
              rw [Finset.disjoint_left]; intro a ha h2
              rcases Finset.mem_image.mp h2 with ⟨b, hb, rfl⟩; exact hnc b hb ha
            have hu := Finset.card_union_of_disjoint hdj
            rw [Finset.card_image_of_injective _ cycNext_injective] at hu
            have hle7 := Finset.card_le_univ (A ∪ A.image cycNext)
            rw [Fintype.card_fin] at hle7; omega
          omega
        -- Pick the unique gap of 3! At least one `a ∈ A` has `cycAdd a 2 ∉ A` (else `A` has `a, a+2, a+4, a+6` → size ≥ 4!).
        have hex_gap3 : ∃ a ∈ A, cycAdd a 2 ∉ A := by
          by_contra hall; push Not at hall
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
          have ha2 : cycAdd a 2 ∈ A := hall a ha
          have ha4 : cycAdd a 4 ∈ A := by
            have : cycAdd (cycAdd a 2) 2 = cycAdd a 4 := Fin.ext (by simp [cycAdd])
            rw [← this]; exact hall _ ha2
          have ha6 : cycAdd a 6 ∈ A := by
            have : cycAdd (cycAdd a 4) 2 = cycAdd a 6 := Fin.ext (by simp [cycAdd])
            rw [← this]; exact hall _ ha4
          have hnext : cycNext (cycAdd a 6) = a := Fin.ext (by simp [cycNext, cycAdd]; have := a.isLt; omega)
          exact hnc (cycAdd a 6) ha6 (hnext.symm ▸ ha)
        obtain ⟨a, haA, ha2n⟩ := hex_gap3
        let r := cycAdd a 3
        -- Since `a ∈ A`, `a+1, a+2, a+6 ∉ A`, so the remaining `2` elements of `A \ {a}` lie in `{a+3, a+4, a+5}`!
        -- Since `a+3, a+4` are consecutive and `a+4, a+5` are consecutive, they MUST be `{a+3, a+5}`!
        have ha1n : cycAdd a 1 ∉ A := hnc a haA
        have ha6n : cycAdd a 6 ∉ A := fun h => hnc (cycAdd a 6) h (by
          have : cycNext (cycAdd a 6) = a := Fin.ext (by simp [cycNext, cycAdd]; have := a.isLt; omega)
          rwa [this])
        have hsub3 : A.erase a ⊆ {cycAdd a 3, cycAdd a 4, cycAdd a 5} := fun b hb => by
          obtain ⟨hba, hbA⟩ := Finset.mem_erase.mp hb
          let d := (b.val + 7 - a.val) % 7
          have hd : d < 7 := Nat.mod_lt _ (by omega)
          have hbe : b = cycAdd a d := Fin.ext (by simp only [cycAdd, d]; have := a.isLt; have := b.isLt; omega)
          interval_cases hd' : d
          · exact (hba (by rw [hbe]; exact Fin.ext (by simp [cycAdd, Nat.mod_eq_of_lt a.isLt]))).elim
          · exact (ha1n (hbe ▸ hbA)).elim
          · exact (ha2n (hbe ▸ hbA)).elim
          · simp [hbe]
          · simp [hbe]
          · simp [hbe]
          · exact (ha6n (hbe ▸ hbA)).elim
        have ha4n : cycAdd a 4 ∉ A := fun h4 => by
          have h3n : cycAdd a 3 ∉ A := fun h3 => hnc (cycAdd a 3) h3 (by
            have : cycNext (cycAdd a 3) = cycAdd a 4 := Fin.ext (by simp [cycNext, cycAdd])
            rwa [this])
          have h5n : cycAdd a 5 ∉ A := by
            have : cycNext (cycAdd a 4) = cycAdd a 5 := Fin.ext (by simp [cycNext, cycAdd])
            rw [← this]; exact hnc (cycAdd a 4) h4
          have hsub1 : A.erase a ⊆ {cycAdd a 4} := fun b hb => by
            have := hsub3 hb; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl
            · exact (h3n (Finset.mem_of_mem_erase hb)).elim
            · simp
            · exact (h5n (Finset.mem_of_mem_erase hb)).elim
          have hc1 := Finset.card_le_card hsub1
          rw [Finset.card_erase_of_mem haA, Finset.card_singleton] at hc1; omega
        have hsub2 : A ⊆ {r, cycAdd r 2, cycAdd r 4} := fun b hb => by
          have hr2 : cycAdd r 2 = cycAdd a 5 := Fin.ext (by simp [r, cycAdd])
          have hr4 : cycAdd r 4 = a := Fin.ext (by simp [r, cycAdd]; have := a.isLt; omega)
          by_cases hba : b = a
          · subst hba; rw [hr4]; simp
          · have := hsub3 (Finset.mem_erase.mpr ⟨hba, hb⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl
            · simp [r]
            · exact (ha4n hb).elim
            · rw [hr2]; simp
        have hcard3 : ({r, cycAdd r 2, cycAdd r 4} : Finset (Fin 7)).card ≤ 3 := by
          calc _ ≤ ({cycAdd r 2, cycAdd r 4} : Finset (Fin 7)).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
        exact ⟨r, Finset.eq_of_subset_of_card_le hsub2 (by omega)⟩
      -- Apply `hnonconsec_7` to `cnb x` (transferred via `Fin.cast hml`) and rotate `C` so `N(x) = {0, 2, 4}`!
      have hx_R0 : G.neighborFinset x ∩ R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw => by
        rcases Finset.mem_inter.mp hw with ⟨hn, hwr⟩
        rw [hR_eq] at hwr; simp only [Finset.mem_insert, Finset.mem_singleton] at hwr
        rcases hwr with hwx | hwy
        · rw [hwx] at hn; exact G.loopless.irrefl _ ((SimpleGraph.mem_neighborFinset G x x).mp hn)
        · rw [hwy] at hn; exact hxy ((SimpleGraph.mem_neighborFinset G x y).mp hn)
      have hy_R0 : G.neighborFinset y ∩ R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw => by
        rcases Finset.mem_inter.mp hw with ⟨hn, hwr⟩
        rw [hR_eq] at hwr; simp only [Finset.mem_insert, Finset.mem_singleton] at hwr
        rcases hwr with hwx | hwy
        · rw [hwx] at hn; exact hxy ((SimpleGraph.mem_neighborFinset G y x).mp hn).symm
        · rw [hwy] at hn; exact G.loopless.irrefl _ ((SimpleGraph.mem_neighborFinset G y y).mp hn)
      have hcx3 : 3 ≤ (cnb x).card := by have := hcnb_ge x hxR; rw [hx_R0, Finset.card_empty] at this; omega
      have hcy3 : 3 ≤ (cnb y).card := by have := hcnb_ge y hyR; rw [hy_R0, Finset.card_empty] at this; omega
      let c7 : Fin 7 → Fin C.length := fun k => ⟨k.val, by omega⟩
      have hc7_inj : Function.Injective c7 := fun a b h => Fin.ext (by simpa [c7] using congrArg Fin.val h)
      let Ax : Finset (Fin 7) := Finset.univ.filter fun k : Fin 7 => G.Adj x C[c7 k]
      have hAx_card : Ax.card = (cnb x).card := by
        have : Ax.image c7 = cnb x := by
          ext ⟨k, hk⟩; simp only [Finset.mem_image, Ax, cnb, c7, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨j, hj, heq⟩ => by simpa [← heq] using hj, fun h => ⟨⟨k, by omega⟩, h, rfl⟩⟩
        rw [← this, Finset.card_image_of_injective _ hc7_inj]
      obtain ⟨rx, hAx_eq⟩ := hnonconsec_7 Ax (by omega) fun i hi hn => by
        have h1 : G.Adj x C[c7 i] := (Finset.mem_filter.mp hi).2
        have h2 : G.Adj x C[c7 (cycNext i)] := (Finset.mem_filter.mp hn).2
        have hnx : c7 (cycNext i) = cycNext (c7 i) := Fin.ext (by simp [c7, cycNext, hml])
        exact longest_cycle_no_consec hC hmax ((hR_mem x).mp hxR) (c7 i) h1 (by simpa only [hnx] using h2)
      -- Rotate `C` by `rx.val` → `D := C.rotate rx.val` has `D.length = 7`, `N(x) = {D[0], D[2], D[4]}`!
      let D := C.rotate rx.val
      have hD : IsCycleList G D := hC.rotate rx.val
      have hD_len : D.length = 7 := by simp [D, hml]
      have hD_max : ∀ C' : List V, IsCycleList G C' → C'.length ≤ D.length := fun C' hC' => by
        rw [hD_len, ← hml]; exact hmax C' hC'
      have hxD : x ∉ D := by rw [List.mem_rotate]; exact (hR_mem x).mp hxR
      have hyD : y ∉ D := by rw [List.mem_rotate]; exact (hR_mem y).mp hyR
      let d7 : Fin 7 → Fin D.length := fun k => ⟨k.val, by omega⟩
      have hD_get : ∀ k : Fin 7, D[d7 k] = C[c7 (cycAdd rx k.val)] := fun k => by
        change (C.rotate rx.val)[(d7 k).val]'(d7 k).isLt = C[(c7 (cycAdd rx k.val)).val]'_
        rw [List.getElem_rotate]; congr 1; simp [d7, c7, cycAdd, hml]; omega
      have hx_iff : ∀ k : Fin 7, G.Adj x D[d7 k] ↔ k ∈ ({0, 2, 4} : Finset (Fin 7)) := fun k => by
        rw [hD_get]
        have : G.Adj x C[c7 (cycAdd rx k.val)] ↔ cycAdd rx k.val ∈ Ax := by simp [Ax]
        rw [this, hAx_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, cycAdd]
        have hr := rx.isLt; have hk := k.isLt; omega
      let By : Finset (Fin 7) := Finset.univ.filter fun k : Fin 7 => G.Adj y D[d7 k]
      have hBy_card : By.card = (cnb y).card := by
        have hbij : (By.image fun k : Fin 7 => D[d7 k]) = G.neighborFinset y ∩ C.toFinset := by
          ext w; simp only [Finset.mem_image, By, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
          constructor
          · rintro ⟨k, hk, rfl⟩; exact ⟨hk, (List.mem_rotate).mp (List.getElem_mem _)⟩
          · rintro ⟨hadj, hwC⟩
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((List.mem_rotate).mpr hwC : w ∈ D)
            exact ⟨⟨i, by rw [List.length_rotate] at hi; omega⟩, hadj, rfl⟩
        rw [hcnb_card, ← hbij, Finset.card_image_of_injective]
        intro a b h; exact Fin.ext (nodup_getElem_eq hD.2.1 (d7 a).isLt (d7 b).isLt h)
      obtain ⟨ry, hBy_eq⟩ := hnonconsec_7 By (by omega) fun i hi hn => by
        have h1 : G.Adj y D[d7 i] := (Finset.mem_filter.mp hi).2
        have h2 : G.Adj y D[d7 (cycNext i)] := (Finset.mem_filter.mp hn).2
        have hnx : d7 (cycNext i) = cycNext (d7 i) := Fin.ext (by simp [d7, cycNext, hD_len])
        exact longest_cycle_no_consec hD hD_max hyD (d7 i) h1 (by simpa only [hnx] using h2)
      have hy_iff : ∀ k : Fin 7, G.Adj y D[d7 k] ↔ k ∈ ({ry, cycAdd ry 2, cycAdd ry 4} : Finset (Fin 7)) := fun k => by
        have : G.Adj y D[d7 k] ↔ k ∈ By := by simp [By]
        rw [this, hBy_eq]
      have hx_ne7 : ∀ k : Fin 7, x ≠ D[d7 k] := fun k h => hxD (h ▸ List.getElem_mem _)
      have hy_ne7 : ∀ k : Fin 7, y ≠ D[d7 k] := fun k h => hyD (h ▸ List.getElem_mem _)
      -- Helper: `d7` respects `cycNext` and `cycPrev` on `Fin 7`.
      have hd7_next : ∀ k : Fin 7, cycNext (d7 k) = d7 (cycNext k) := fun k => Fin.ext (by simp [d7, cycNext, hD_len])
      have hd7_prev : ∀ k : Fin 7, cycPrev (d7 k) = d7 (cycPrev k) := fun k => Fin.ext (by simp [d7, cycPrev, hD_len])
      have hx0 : G.Adj x D[d7 0] := (hx_iff 0).mpr (by decide)
      have hx2 : G.Adj x D[d7 2] := (hx_iff 2).mpr (by decide)
      have hx4 : G.Adj x D[d7 4] := (hx_iff 4).mpr (by decide)
      have hne_d : ∀ a b : Fin 7, a ≠ b → D[d7 a] ≠ D[d7 b] := fun a b hab h =>
        hab (Fin.ext (nodup_getElem_eq hD.2.1 (d7 a).isLt (d7 b).isLt h))
      -- Case split on the 7 values of `ry : Fin 7`!
      fin_cases ry
      · -- `ry = 0`: `N(x) = N(y) = {D[0], D[2], D[4]}` → cut `S = {D[0], D[2], D[4]}` leaves `≥ 3` components!
        let S : Finset V := {D[d7 0], D[d7 2], D[d7 4]}
        have hScard : S.card ≤ 3 := le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)
        have hdisj : Disjoint ({x, y} : Finset V) S := by
          rw [Finset.disjoint_left]; intro a ha haS
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha haS
          rcases ha with rfl | rfl <;> rcases haS with h | h | h <;>
            first | exact hxD (h ▸ List.getElem_mem _) | exact hyD (h ▸ List.getElem_mem _)
        have hisol : ∀ a ∈ ({x, y} : Finset V), ∀ w : V, G.Adj a w → w ∈ S := by
          intro a ha w haw
          have hwD : w ∈ D := by
            by_contra hnot
            have hwR : w ∈ R := (hR_mem w).mpr (by rwa [← List.mem_rotate])
            rw [hR_eq] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hwR
            rcases ha with rfl | rfl <;> rcases hwR with rfl | rfl
            · exact G.loopless.irrefl _ haw
            · exact hxy haw
            · exact hxy haw.symm
            · exact G.loopless.irrefl _ haw
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hwD
          have hk7 : ∃ k7 : Fin 7, D[k] = D[d7 k7] := ⟨⟨k, by omega⟩, rfl⟩
          rcases hk7 with ⟨k7, hdk⟩
          rw [hdk] at haw ⊢
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          have hk_mem : k7 ∈ ({0, 2, 4} : Finset (Fin 7)) := by
            rcases ha with rfl | rfl
            · exact (hx_iff k7).mp haw
            · have htmp := (hy_iff k7).mp haw
              have h024 : ({(0 : Fin 7), cycAdd 0 2, cycAdd 0 4} : Finset (Fin 7)) = {0, 2, 4} := by decide
              change k7 ∈ ({(0 : Fin 7), cycAdd 0 2, cycAdd 0 4} : Finset (Fin 7)) at htmp
              rwa [h024] at htmp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk_mem
          rcases hk_mem with rfl | rfl | rfl <;> simp [S]
        have h1S : D[d7 1] ∉ S := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne_d 1 0 (by decide), hne_d 1 2 (by decide), hne_d 1 4 (by decide)⟩
        have h1X : D[d7 1] ∉ ({x, y} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(hx_ne7 1).symm, (hy_ne7 1).symm⟩
        have hc3 := compAfterDelete_ge_of_isolated_and_other hdisj hisol h1S h1X
        rw [Finset.card_pair hxy_ne] at hc3
        have := hno_3cut_3comp S hScard; omega
      · -- `ry = 1`: `y` adj to `1, 3` (`cycNext 0, cycNext 2`) → Fact 5 contradiction!
        exact longest_cycle_no_two_crossover hD hD_max hxD hyD hxy_ne (i := d7 0) (j := d7 2)
          (by intro h; have := congrArg Fin.val h; simp [d7] at this) hx0 hx2
          (by rw [congrArg (fun k : Fin D.length => D[k]) (hd7_next 0)]; exact (hy_iff 1).mpr (by decide))
          (by rw [congrArg (fun k : Fin D.length => D[k]) (hd7_next 2)]; exact (hy_iff 3).mpr (by decide))
      · -- `ry = 2`: `N(y) = {2, 4, 6}` → `{x, y, D[1], D[3], D[5]}` independent of size 5!
        let I : Finset V := {x, y, D[d7 1], D[d7 3], D[d7 5]}
        have hI_ind : IsIndepFinset G I := by
          intro a ha b hb hab
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at ha hb
          have hns : ∀ u v : Fin 7, u ∈ ({0, 2, 4} : Finset (Fin 7)) → v ∈ ({0, 2, 4} : Finset (Fin 7)) →
              u ≠ v → ¬G.Adj D[d7 (cycNext u)] D[d7 (cycNext v)] := fun u v hu hv huv => by
            rw [congrArg (fun k : Fin D.length => D[k]) (hd7_next u).symm,
                congrArg (fun k : Fin D.length => D[k]) (hd7_next v).symm]
            exact longest_cycle_no_succ_adj hD hD_max hxD
              (fun h => huv (Fin.ext (by simpa [d7] using congrArg Fin.val h)))
              ((hx_iff u).mpr hu) ((hx_iff v).mpr hv)
          rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl
          all_goals try exact G.loopless.irrefl _ hab
          all_goals try exact hxy hab
          all_goals try exact hxy hab.symm
          all_goals try exact absurd ((hx_iff _).mp hab) (by decide)
          all_goals try exact absurd ((hx_iff _).mp hab.symm) (by decide)
          all_goals try exact absurd ((hy_iff _).mp hab) (by decide)
          all_goals try exact absurd ((hy_iff _).mp hab.symm) (by decide)
          · exact hns 0 2 (by decide) (by decide) (by decide) hab
          · exact hns 0 4 (by decide) (by decide) (by decide) hab
          · exact hns 2 0 (by decide) (by decide) (by decide) hab
          · exact hns 2 4 (by decide) (by decide) (by decide) hab
          · exact hns 4 0 (by decide) (by decide) (by decide) hab
          · exact hns 4 2 (by decide) (by decide) (by decide) hab
        have hI_card : I.card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hxy_ne, hx_ne7 1, hx_ne7 3, hx_ne7 5⟩),
              Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hy_ne7 1, hy_ne7 3, hy_ne7 5⟩),
              Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne_d 1 3 (by decide), hne_d 1 5 (by decide)⟩),
              Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hne_d 3 5 (by decide)), Finset.card_singleton]
        have := halpha4 I hI_ind; omega
      · -- `ry = 3`: `y` adj to `3, 5` (`cycNext 2, cycNext 4`) → Fact 5 contradiction!
        exact longest_cycle_no_two_crossover hD hD_max hxD hyD hxy_ne (i := d7 2) (j := d7 4)
          (by intro h; have := congrArg Fin.val h; simp [d7] at this) hx2 hx4
          (by rw [congrArg (fun k : Fin D.length => D[k]) (hd7_next 2)]; exact (hy_iff 3).mpr (by decide))
          (by rw [congrArg (fun k : Fin D.length => D[k]) (hd7_next 4)]; exact (hy_iff 5).mpr (by decide))
      · -- `ry = 4`: `y` adj to `4, 6, 1` → `6 = cycPrev 0` and `1 = cycPrev 2` → Fact 5 (backward)!
        exact longest_cycle_no_two_crossover_prev hD hD_max hxD hyD hxy_ne (i := d7 0) (j := d7 2)
          (by intro h; have := congrArg Fin.val h; simp [d7] at this) hx0 hx2
          (by rw [congrArg (fun k : Fin D.length => D[k]) (hd7_prev 0)]; exact (hy_iff 6).mpr (by decide))
          (by rw [congrArg (fun k : Fin D.length => D[k]) (hd7_prev 2)]; exact (hy_iff 1).mpr (by decide))
      · -- `ry = 5`: `N(y) = {5, 0, 2}` → `{x, y, D[6], D[1], D[3]}` independent of size 5 (via Fact 4 backward)!
        let I : Finset V := {x, y, D[d7 6], D[d7 1], D[d7 3]}
        have hI_ind : IsIndepFinset G I := by
          intro a ha b hb hab
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at ha hb
          have hnp : ∀ u v : Fin 7, u ∈ ({0, 2, 4} : Finset (Fin 7)) → v ∈ ({0, 2, 4} : Finset (Fin 7)) →
              u ≠ v → ¬G.Adj D[d7 (cycPrev u)] D[d7 (cycPrev v)] := fun u v hu hv huv => by
            rw [congrArg (fun k : Fin D.length => D[k]) (hd7_prev u).symm,
                congrArg (fun k : Fin D.length => D[k]) (hd7_prev v).symm]
            exact longest_cycle_no_pred_adj hD hD_max hxD
              (fun h => huv (Fin.ext (by simpa [d7] using congrArg Fin.val h)))
              ((hx_iff u).mpr hu) ((hx_iff v).mpr hv)
          rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl
          all_goals try exact G.loopless.irrefl _ hab
          all_goals try exact hxy hab
          all_goals try exact hxy hab.symm
          all_goals try exact absurd ((hx_iff _).mp hab) (by decide)
          all_goals try exact absurd ((hx_iff _).mp hab.symm) (by decide)
          all_goals try exact absurd ((hy_iff _).mp hab) (by decide)
          all_goals try exact absurd ((hy_iff _).mp hab.symm) (by decide)
          · exact hnp 0 2 (by decide) (by decide) (by decide) hab
          · exact hnp 0 4 (by decide) (by decide) (by decide) hab
          · exact hnp 2 0 (by decide) (by decide) (by decide) hab
          · exact hnp 2 4 (by decide) (by decide) (by decide) hab
          · exact hnp 4 0 (by decide) (by decide) (by decide) hab
          · exact hnp 4 2 (by decide) (by decide) (by decide) hab
        have hI_card : I.card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hxy_ne, hx_ne7 6, hx_ne7 1, hx_ne7 3⟩),
              Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hy_ne7 6, hy_ne7 1, hy_ne7 3⟩),
              Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne_d 6 1 (by decide), hne_d 6 3 (by decide)⟩),
              Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hne_d 1 3 (by decide)), Finset.card_singleton]
        have := halpha4 I hI_ind; omega
      · -- `ry = 6`: `y` adj to `6, 1, 3` → `1 = cycNext 0` and `3 = cycNext 2` → Fact 5!
        exact longest_cycle_no_two_crossover hD hD_max hxD hyD hxy_ne (i := d7 0) (j := d7 2)
          (by intro h; have := congrArg Fin.val h; simp [d7] at this) hx0 hx2
          (by rw [congrArg (fun k : Fin D.length => D[k]) (hd7_next 0)]; exact (hy_iff 1).mpr (by decide))
          (by rw [congrArg (fun k : Fin D.length => D[k]) (hd7_next 2)]; exact (hy_iff 3).mpr (by decide))
  · -- =====================================================================
    -- CASE `m = 8` (`R = {x}` has 1 vertex).
    -- =====================================================================
    have hR1 : R.card = 1 := by omega
    obtain ⟨x, hR_eq⟩ := Finset.card_eq_one.mp hR1
    have hxR : x ∈ R := by rw [hR_eq]; simp
    have hxC : x ∉ C := (hR_mem x).mp hxR
    have hx_R0 : G.neighborFinset x ∩ R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw => by
      rcases Finset.mem_inter.mp hw with ⟨hn, hwr⟩
      rw [hR_eq, Finset.mem_singleton] at hwr; rw [hwr] at hn
      exact G.loopless.irrefl _ ((SimpleGraph.mem_neighborFinset G x x).mp hn)
    have hcx3 : 3 ≤ (cnb x).card := by have := hcnb_ge x hxR; rw [hx_R0, Finset.card_empty] at this; omega
    let c8 : Fin 8 → Fin C.length := fun k => ⟨k.val, by omega⟩
    have hc8_inj : Function.Injective c8 := fun a b h => Fin.ext (by simpa [c8] using congrArg Fin.val h)
    let Ax : Finset (Fin 8) := Finset.univ.filter fun k : Fin 8 => G.Adj x C[c8 k]
    have hAx_card : Ax.card = (cnb x).card := by
      have : Ax.image c8 = cnb x := by
        ext ⟨k, hk⟩; simp only [Finset.mem_image, Ax, c8, cnb, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj, heq⟩ => by simpa [← heq] using hj, fun h => ⟨⟨k, by omega⟩, h, rfl⟩⟩
      rw [← this, Finset.card_image_of_injective _ hc8_inj]
    have hAx_nc : ∀ i ∈ Ax, cycNext i ∉ Ax := fun i hi hn => by
      have hnx : c8 (cycNext i) = cycNext (c8 i) := Fin.ext (by simp [c8, cycNext, hml])
      exact longest_cycle_no_consec hC hmax hxC (c8 i) (Finset.mem_filter.mp hi).2
        (by simpa only [hnx] using (Finset.mem_filter.mp hn).2)
    -- Classify every non-consecutive `Ax ⊆ Fin 8` of size `≥ 3` up to rotation `r : Fin 8`:
    -- EITHER `Ax = {r, r+2, r+4, r+6}`, OR `Ax = {r, r+2, r+4}`, OR `Ax = {r, r+2, r+5}`!
    have hclass8 : ∃ r : Fin 8,
        Ax = {r, cycAdd r 2, cycAdd r 4, cycAdd r 6} ∨
        Ax = {r, cycAdd r 2, cycAdd r 4} ∨
        Ax = {r, cycAdd r 2, cycAdd r 5} := by
      -- First prove `∃ r ∈ Ax, cycAdd r 2 ∈ Ax`: if every `a ∈ Ax` had `a+1, a+2 ∉ Ax`, then `3 * |Ax| ≤ 8` → `|Ax| ≤ 2`!
      have hex_gap2 : ∃ r ∈ Ax, cycAdd r 2 ∈ Ax := by
        by_contra hno; push Not at hno
        have hdj1 : Disjoint Ax (Ax.image (fun a => cycAdd a 1)) := by
          rw [Finset.disjoint_left]; intro a ha h2
          rcases Finset.mem_image.mp h2 with ⟨b, hb, rfl⟩; exact hAx_nc b hb ha
        have hdj2 : Disjoint (Ax ∪ Ax.image (fun a => cycAdd a 1)) (Ax.image (fun a => cycAdd a 2)) := by
          rw [Finset.disjoint_left]; intro a ha h2
          rcases Finset.mem_image.mp h2 with ⟨b, hb, rfl⟩
          rcases Finset.mem_union.mp ha with ha1 | ha1
          · exact hno b hb ha1
          · rcases Finset.mem_image.mp ha1 with ⟨c, hc, hcb⟩
            have : cycNext c = cycAdd b 2 := hcb
            have hbc : b = cycAdd c 7 := Fin.ext (by have := congrArg Fin.val hcb; simp [cycAdd] at this ⊢; have := b.isLt; have := c.isLt; omega)
            have hnb : cycNext b = c := Fin.ext (by rw [hbc]; simp [cycNext, cycAdd]; have := c.isLt; omega)
            exact hAx_nc b hb (hnb.symm ▸ hc)
        have hinj1 : Function.Injective (fun a : Fin 8 => cycAdd a 1) := cycNext_injective
        have hinj2 : Function.Injective (fun a : Fin 8 => cycAdd a 2) := fun a b h =>
          Fin.ext (by have := congrArg Fin.val h; simp [cycAdd] at this; have := a.isLt; have := b.isLt; omega)
        have hcu := Finset.card_union_of_disjoint hdj2
        rw [Finset.card_union_of_disjoint hdj1, Finset.card_image_of_injective _ hinj1,
            Finset.card_image_of_injective _ hinj2] at hcu
        have hle8 := Finset.card_le_univ ((Ax ∪ Ax.image (fun a => cycAdd a 1)) ∪ Ax.image (fun a => cycAdd a 2))
        rw [Fintype.card_fin] at hle8; omega
      obtain ⟨r, hr, hr2⟩ := hex_gap2
      have hr1n : cycAdd r 1 ∉ Ax := hAx_nc r hr
      have hr3n : cycAdd r 3 ∉ Ax := by
        have : cycNext (cycAdd r 2) = cycAdd r 3 := Fin.ext (by simp [cycNext, cycAdd]; try (have := r.isLt; omega))
        rw [← this]; exact hAx_nc (cycAdd r 2) hr2
      have hr7n : cycAdd r 7 ∉ Ax := fun h7 => hAx_nc (cycAdd r 7) h7 (by
        have : cycNext (cycAdd r 7) = r := Fin.ext (by simp [cycNext, cycAdd]; try (have := r.isLt; omega))
        rwa [this])
      -- Remaining candidates in `Ax \ {r, r+2}` lie in `{r+4, r+5, r+6}`!
      have hsub_all : Ax ⊆ {r, cycAdd r 2, cycAdd r 4, cycAdd r 5, cycAdd r 6} := fun b hb => by
        let d := (b.val + 8 - r.val) % 8
        have hd : d < 8 := Nat.mod_lt _ (by omega)
        have hbe : b = cycAdd r d := Fin.ext (by simp only [cycAdd, d]; have := r.isLt; have := b.isLt; omega)
        interval_cases hd' : d
        · have : b = r := by rw [hbe]; exact Fin.ext (by simp [cycAdd, Nat.mod_eq_of_lt r.isLt])
          simp [this]
        · exact (hr1n (hbe ▸ hb)).elim
        · simp [hbe]
        · exact (hr3n (hbe ▸ hb)).elim
        · simp [hbe]
        · simp [hbe]
        · simp [hbe]
        · exact (hr7n (hbe ▸ hb)).elim
      by_cases h4 : cycAdd r 4 ∈ Ax
      · have h5n : cycAdd r 5 ∉ Ax := by
          have : cycNext (cycAdd r 4) = cycAdd r 5 := Fin.ext (by simp [cycNext, cycAdd]; try (have := r.isLt; omega))
          rw [← this]; exact hAx_nc (cycAdd r 4) h4
        by_cases h6 : cycAdd r 6 ∈ Ax
        · refine ⟨r, Or.inl (Finset.Subset.antisymm (fun b hb => ?_) (fun b hb => ?_))⟩
          · have := hsub_all hb; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact (h5n hb).elim
            · exact Or.inr (Or.inr (Or.inr rfl))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl | rfl <;> assumption
        · refine ⟨r, Or.inr (Or.inl (Finset.Subset.antisymm (fun b hb => ?_) (fun b hb => ?_)))⟩
          · have := hsub_all hb; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact (h5n hb).elim
            · exact (h6 hb).elim
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl <;> assumption
      · by_cases h6 : cycAdd r 6 ∈ Ax
        · -- `Ax = {r+6, r, r+2}` = rotation by `r' := cycAdd r 6` of `{0, 2, 4}`!
          have h5n : cycAdd r 5 ∉ Ax := fun h5 => hAx_nc (cycAdd r 5) h5 (by
            have : cycNext (cycAdd r 5) = cycAdd r 6 := Fin.ext (by simp [cycNext, cycAdd]; try (have := r.isLt; omega))
            rwa [this])
          let r' := cycAdd r 6
          have hr'2 : cycAdd r' 2 = r := Fin.ext (by simp [r', cycAdd]; try (have := r.isLt; omega))
          have hr'4 : cycAdd r' 4 = cycAdd r 2 := Fin.ext (by simp [r', cycAdd]; try (have := r.isLt; omega))
          refine ⟨r', Or.inr (Or.inl (Finset.Subset.antisymm (fun b hb => ?_) (fun b hb => ?_)))⟩
          · have := hsub_all hb; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inl hr'2.symm)
            · exact Or.inr (Or.inr hr'4.symm)
            · exact (h4 hb).elim
            · exact (h5n hb).elim
            · exact Or.inl rfl
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl
            · exact h6
            · rw [hr'2]; exact hr
            · rw [hr'4]; exact hr2
        · -- Neither `r+4` nor `r+6` is in `Ax` → `r+5` MUST be in `Ax`, so `Ax = {r, r+2, r+5}`!
          have h5 : cycAdd r 5 ∈ Ax := by
            by_contra h5n
            have hsub2 : Ax ⊆ {r, cycAdd r 2} := fun b hb => by
              have := hsub_all hb; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact (h4 hb).elim
              · exact (h5n hb).elim
              · exact (h6 hb).elim
            have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
          refine ⟨r, Or.inr (Or.inr (Finset.Subset.antisymm (fun b hb => ?_) (fun b hb => ?_)))⟩
          · have := hsub_all hb; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact (h4 hb).elim
            · exact Or.inr (Or.inr rfl)
            · exact (h6 hb).elim
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl <;> assumption
    obtain ⟨rx, hclass⟩ := hclass8
    -- Rotate `C` by `rx.val` to get `D` (`D.length = 8`)!
    let D := C.rotate rx.val
    have hD : IsCycleList G D := hC.rotate rx.val
    have hD_len : D.length = 8 := by simp [D, hml]
    have hD_max : ∀ C' : List V, IsCycleList G C' → C'.length ≤ D.length := fun C' hC' => by
      rw [hD_len, ← hml]; exact hmax C' hC'
    have hxD : x ∉ D := by rw [List.mem_rotate]; exact hxC
    let d8 : Fin 8 → Fin D.length := fun k => ⟨k.val, by omega⟩
    have hd8_next : ∀ k : Fin 8, cycNext (d8 k) = d8 (cycNext k) := fun k => Fin.ext (by simp [d8, cycNext, hD_len])
    have hd8_prev : ∀ k : Fin 8, cycPrev (d8 k) = d8 (cycPrev k) := fun k => Fin.ext (by simp [d8, cycPrev, hD_len])
    have hD_get : ∀ k : Fin 8, D[d8 k] = C[c8 (cycAdd rx k.val)] := fun k => by
      change (C.rotate rx.val)[(d8 k).val]'(d8 k).isLt = C[(c8 (cycAdd rx k.val)).val]'_
      rw [List.getElem_rotate]; congr 1; simp [d8, c8, cycAdd, hml]; omega
    have hx_ne8 : ∀ k : Fin 8, x ≠ D[d8 k] := fun k h => hxD (h ▸ List.getElem_mem _)
    have hne_d : ∀ a b : Fin 8, a ≠ b → D[d8 a] ≠ D[d8 b] := fun a b hab h =>
      hab (Fin.ext (nodup_getElem_eq hD.2.1 (d8 a).isLt (d8 b).isLt h))
    have hD_adj_next : ∀ k : Fin 8, G.Adj D[d8 k] D[d8 (cycNext k)] := fun k => by
      rw [← hd8_next]; exact hD.2.2 (d8 k)
    rcases hclass with hAx4 | hAx224 | hAx233
    · -- Subcase 8a: `N(x) = {D[0], D[2], D[4], D[6]}` → `{x, D[1], D[3], D[5], D[7]}` is a size-5 IS!
      have hx_iff : ∀ k : Fin 8, G.Adj x D[d8 k] ↔ k ∈ ({0, 2, 4, 6} : Finset (Fin 8)) := fun k => by
        rw [hD_get]; have : G.Adj x C[c8 (cycAdd rx k.val)] ↔ cycAdd rx k.val ∈ Ax := by simp [Ax]
        rw [this, hAx4]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, cycAdd]
        have := rx.isLt; have := k.isLt; omega
      let I : Finset V := {x, D[d8 1], D[d8 3], D[d8 5], D[d8 7]}
      have hI_ind : IsIndepFinset G I := by
        intro a ha b hb hab
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at ha hb
        have hns : ∀ u v : Fin 8, u ∈ ({0, 2, 4, 6} : Finset (Fin 8)) → v ∈ ({0, 2, 4, 6} : Finset (Fin 8)) →
            u ≠ v → ¬G.Adj D[d8 (cycNext u)] D[d8 (cycNext v)] := fun u v hu hv huv => by
          rw [← hd8_next, ← hd8_next]
          exact longest_cycle_no_succ_adj hD hD_max hxD
            (fun h => huv (Fin.ext (by simpa [d8] using congrArg Fin.val h)))
            ((hx_iff u).mpr hu) ((hx_iff v).mpr hv)
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl
        all_goals try exact G.loopless.irrefl _ hab
        all_goals try exact absurd ((hx_iff _).mp hab) (by decide)
        all_goals try exact absurd ((hx_iff _).mp hab.symm) (by decide)
        · exact hns 0 2 (by decide) (by decide) (by decide) hab
        · exact hns 0 4 (by decide) (by decide) (by decide) hab
        · exact hns 0 6 (by decide) (by decide) (by decide) hab
        · exact hns 2 0 (by decide) (by decide) (by decide) hab
        · exact hns 2 4 (by decide) (by decide) (by decide) hab
        · exact hns 2 6 (by decide) (by decide) (by decide) hab
        · exact hns 4 0 (by decide) (by decide) (by decide) hab
        · exact hns 4 2 (by decide) (by decide) (by decide) hab
        · exact hns 4 6 (by decide) (by decide) (by decide) hab
        · exact hns 6 0 (by decide) (by decide) (by decide) hab
        · exact hns 6 2 (by decide) (by decide) (by decide) hab
        · exact hns 6 4 (by decide) (by decide) (by decide) hab
      have hI_card : I.card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hx_ne8 1, hx_ne8 3, hx_ne8 5, hx_ne8 7⟩),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne_d 1 3 (by decide), hne_d 1 5 (by decide), hne_d 1 7 (by decide)⟩),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne_d 3 5 (by decide), hne_d 3 7 (by decide)⟩),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hne_d 5 7 (by decide)), Finset.card_singleton]
      have := halpha4 I hI_ind; omega
    · -- Subcase 8b(i): `N(x) = {D[0], D[2], D[4]}`!
      have hx_iff : ∀ k : Fin 8, G.Adj x D[d8 k] ↔ k ∈ ({0, 2, 4} : Finset (Fin 8)) := fun k => by
        rw [hD_get]; have : G.Adj x C[c8 (cycAdd rx k.val)] ↔ cycAdd rx k.val ∈ Ax := by simp [Ax]
        rw [this, hAx224]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, cycAdd]
        have := rx.isLt; have := k.isLt; omega
      have hns : ∀ u v : Fin 8, u ∈ ({0, 2, 4} : Finset (Fin 8)) → v ∈ ({0, 2, 4} : Finset (Fin 8)) →
          u ≠ v → ¬G.Adj D[d8 (cycNext u)] D[d8 (cycNext v)] := fun u v hu hv huv => by
        rw [← hd8_next, ← hd8_next]
        exact longest_cycle_no_succ_adj hD hD_max hxD
          (fun h => huv (Fin.ext (by simpa [d8] using congrArg Fin.val h)))
          ((hx_iff u).mpr hu) ((hx_iff v).mpr hv)
      have hnp : ∀ u v : Fin 8, u ∈ ({0, 2, 4} : Finset (Fin 8)) → v ∈ ({0, 2, 4} : Finset (Fin 8)) →
          u ≠ v → ¬G.Adj D[d8 (cycPrev u)] D[d8 (cycPrev v)] := fun u v hu hv huv => by
        rw [← hd8_prev, ← hd8_prev]
        exact longest_cycle_no_pred_adj hD hD_max hxD
          (fun h => huv (Fin.ext (by simpa [d8] using congrArg Fin.val h)))
          ((hx_iff u).mpr hu) ((hx_iff v).mpr hv)
      -- Force `G.Adj D[5] D[7]` (else `{x, D[1], D[3], D[5], D[7]}` is an IS of size 5!).
      have h57 : G.Adj D[d8 5] D[d8 7] := by
        by_contra hno57
        let I : Finset V := {x, D[d8 1], D[d8 3], D[d8 5], D[d8 7]}
        have hI_ind : IsIndepFinset G I := by
          intro a ha b hb hab
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl
          all_goals try exact G.loopless.irrefl _ hab
          all_goals try exact absurd ((hx_iff _).mp hab) (by decide)
          all_goals try exact absurd ((hx_iff _).mp hab.symm) (by decide)
          · exact hns 0 2 (by decide) (by decide) (by decide) hab
          · exact hns 0 4 (by decide) (by decide) (by decide) hab
          · exact hnp 2 0 (by decide) (by decide) (by decide) hab
          · exact hns 2 0 (by decide) (by decide) (by decide) hab
          · exact hns 2 4 (by decide) (by decide) (by decide) hab
          · exact hnp 4 0 (by decide) (by decide) (by decide) hab
          · exact hns 4 0 (by decide) (by decide) (by decide) hab
          · exact hns 4 2 (by decide) (by decide) (by decide) hab
          · exact hno57 hab
          · exact hnp 0 2 (by decide) (by decide) (by decide) hab
          · exact hnp 0 4 (by decide) (by decide) (by decide) hab
          · exact hno57 hab.symm
        have hI_card : I.card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hx_ne8 1, hx_ne8 3, hx_ne8 5, hx_ne8 7⟩),
              Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne_d 1 3 (by decide), hne_d 1 5 (by decide), hne_d 1 7 (by decide)⟩),
              Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne_d 3 5 (by decide), hne_d 3 7 (by decide)⟩),
              Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hne_d 5 7 (by decide)), Finset.card_singleton]
        have := halpha4 I hI_ind; omega
      -- Neither `1 — 6` nor `3 — 6` can hold (explicit 9-cycles!).
      have hno16 : ¬G.Adj D[d8 1] D[d8 6] := fun h16 => by
        let H9 : List V := [x, D[d8 4], D[d8 3], D[d8 2], D[d8 1], D[d8 6], D[d8 5], D[d8 7], D[d8 0]]
        have hH9_nd : H9.Nodup := by
          simp only [H9, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          refine ⟨⟨hx_ne8 4, hx_ne8 3, hx_ne8 2, hx_ne8 1, hx_ne8 6, hx_ne8 5, hx_ne8 7, hx_ne8 0⟩,
                  ⟨hne_d 4 3 (by decide), hne_d 4 2 (by decide), hne_d 4 1 (by decide), hne_d 4 6 (by decide),
                   hne_d 4 5 (by decide), hne_d 4 7 (by decide), hne_d 4 0 (by decide)⟩,
                  ⟨hne_d 3 2 (by decide), hne_d 3 1 (by decide), hne_d 3 6 (by decide),
                   hne_d 3 5 (by decide), hne_d 3 7 (by decide), hne_d 3 0 (by decide)⟩,
                  ⟨hne_d 2 1 (by decide), hne_d 2 6 (by decide), hne_d 2 5 (by decide),
                   hne_d 2 7 (by decide), hne_d 2 0 (by decide)⟩,
                  ⟨hne_d 1 6 (by decide), hne_d 1 5 (by decide), hne_d 1 7 (by decide), hne_d 1 0 (by decide)⟩,
                  ⟨hne_d 6 5 (by decide), hne_d 6 7 (by decide), hne_d 6 0 (by decide)⟩,
                  ⟨hne_d 5 7 (by decide), hne_d 5 0 (by decide)⟩, hne_d 7 0 (by decide)⟩
        have hH9_cyc : IsCycleList G H9 := by
          refine ⟨by simp [H9], hH9_nd, fun i => ?_⟩
          fin_cases i
          · exact (hx_iff 4).mpr (by decide)
          · exact (hD_adj_next 3).symm
          · exact (hD_adj_next 2).symm
          · exact (hD_adj_next 1).symm
          · exact h16
          · exact (hD_adj_next 5).symm
          · exact h57
          · exact hD_adj_next 7
          · simp only [H9, cycNext, List.length_cons, List.length_nil, List.getElem_cons_succ, List.getElem_cons_zero]
            exact ((hx_iff 0).mpr (by decide)).symm
        exact hnh (hH9_cyc.isHamiltonian (by simp [H9, hcard]))
      have hno36 : ¬G.Adj D[d8 3] D[d8 6] := fun h36 => by
        let H9 : List V := [x, D[d8 0], D[d8 1], D[d8 2], D[d8 3], D[d8 6], D[d8 7], D[d8 5], D[d8 4]]
        have hH9_nd : H9.Nodup := by
          simp only [H9, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          refine ⟨⟨hx_ne8 0, hx_ne8 1, hx_ne8 2, hx_ne8 3, hx_ne8 6, hx_ne8 7, hx_ne8 5, hx_ne8 4⟩,
                  ⟨hne_d 0 1 (by decide), hne_d 0 2 (by decide), hne_d 0 3 (by decide), hne_d 0 6 (by decide),
                   hne_d 0 7 (by decide), hne_d 0 5 (by decide), hne_d 0 4 (by decide)⟩,
                  ⟨hne_d 1 2 (by decide), hne_d 1 3 (by decide), hne_d 1 6 (by decide),
                   hne_d 1 7 (by decide), hne_d 1 5 (by decide), hne_d 1 4 (by decide)⟩,
                  ⟨hne_d 2 3 (by decide), hne_d 2 6 (by decide), hne_d 2 7 (by decide),
                   hne_d 2 5 (by decide), hne_d 2 4 (by decide)⟩,
                  ⟨hne_d 3 6 (by decide), hne_d 3 7 (by decide), hne_d 3 5 (by decide), hne_d 3 4 (by decide)⟩,
                  ⟨hne_d 6 7 (by decide), hne_d 6 5 (by decide), hne_d 6 4 (by decide)⟩,
                  ⟨hne_d 7 5 (by decide), hne_d 7 4 (by decide)⟩, hne_d 5 4 (by decide)⟩
        have hH9_cyc : IsCycleList G H9 := by
          refine ⟨by simp [H9], hH9_nd, fun i => ?_⟩
          fin_cases i
          · exact (hx_iff 0).mpr (by decide)
          · exact hD_adj_next 0
          · exact hD_adj_next 1
          · exact hD_adj_next 2
          · exact h36
          · exact hD_adj_next 6
          · exact h57.symm
          · exact (hD_adj_next 4).symm
          · simp only [H9, cycNext, List.length_cons, List.length_nil, List.getElem_cons_succ, List.getElem_cons_zero]
            exact ((hx_iff 4).mpr (by decide)).symm
        exact hnh (hH9_cyc.isHamiltonian (by simp [H9, hcard]))
      -- Cut `S := {D[0], D[2], D[4]}` isolates `X := {x, D[1], D[3]}` while `D[5] ∉ S ∪ X` → `≥ 4` components!
      let S : Finset V := {D[d8 0], D[d8 2], D[d8 4]}
      let X : Finset V := {x, D[d8 1], D[d8 3]}
      have hScard : S.card ≤ 3 := le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)
      have hXcard : X.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hx_ne8 1, hx_ne8 3⟩),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hne_d 1 3 (by decide)), Finset.card_singleton]
      have hdisjXS : Disjoint X S := by
        rw [Finset.disjoint_left]; intro a ha haS
        simp only [X, S, Finset.mem_insert, Finset.mem_singleton] at ha haS
        rcases ha with rfl | rfl | rfl <;> rcases haS with h | h | h
        all_goals try exact hxD (h ▸ List.getElem_mem _)
        all_goals exact hne_d _ _ (by decide) h
      have hisol : ∀ a ∈ X, ∀ w : V, G.Adj a w → w ∈ S := by
        intro a ha w haw
        by_cases hwx : w = x
        · subst hwx
          simp only [X, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl
          · exact (G.loopless.irrefl _ haw).elim
          · exact absurd ((hx_iff 1).mp haw.symm) (by decide)
          · exact absurd ((hx_iff 3).mp haw.symm) (by decide)
        · have hwD : w ∈ D := by
            rw [List.mem_rotate]; by_contra hn
            have : w ∈ R := (hR_mem w).mpr hn
            rw [hR_eq, Finset.mem_singleton] at this; exact hwx this
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hwD
          have hk8 : ∃ k8 : Fin 8, D[k] = D[d8 k8] := ⟨⟨k, by omega⟩, rfl⟩
          rcases hk8 with ⟨k8, hdk8⟩
          rw [hdk8] at haw ⊢
          simp only [X, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl
          · have h := (hx_iff k8).mp haw
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl | rfl <;> simp [S]
          · fin_cases k8
            · simp only [S, Finset.mem_insert, Finset.mem_singleton]; left; rfl
            · exact (G.loopless.irrefl _ haw).elim
            · simp only [S, Finset.mem_insert, Finset.mem_singleton]; right; left; rfl
            · exact (hns 0 2 (by decide) (by decide) (by decide) haw).elim
            · simp only [S, Finset.mem_insert, Finset.mem_singleton]; right; right; rfl
            · exact (hns 0 4 (by decide) (by decide) (by decide) haw).elim
            · exact (hno16 haw).elim
            · exact (hnp 2 0 (by decide) (by decide) (by decide) haw).elim
          · fin_cases k8
            · simp only [S, Finset.mem_insert, Finset.mem_singleton]; left; rfl
            · exact (hns 2 0 (by decide) (by decide) (by decide) haw).elim
            · simp only [S, Finset.mem_insert, Finset.mem_singleton]; right; left; rfl
            · exact (G.loopless.irrefl _ haw).elim
            · simp only [S, Finset.mem_insert, Finset.mem_singleton]; right; right; rfl
            · exact (hns 2 4 (by decide) (by decide) (by decide) haw).elim
            · exact (hno36 haw).elim
            · exact (hnp 4 0 (by decide) (by decide) (by decide) haw).elim
      have h5S : D[d8 5] ∉ S := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_d 5 0 (by decide), hne_d 5 2 (by decide), hne_d 5 4 (by decide)⟩
      have h5X : D[d8 5] ∉ X := by
        simp only [X, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(hx_ne8 5).symm, hne_d 5 1 (by decide), hne_d 5 3 (by decide)⟩
      have hc4 := compAfterDelete_ge_of_isolated_and_other hdisjXS hisol h5S h5X
      have := hno_3cut_3comp S hScard; omega
    · -- Subcase 8b(ii): `N(x) = {D[0], D[2], D[5]}` → cut `{D[0], D[2], D[5]}` isolates `{x, D[1]}` with `D[3]` outside!
      have hx_iff : ∀ k : Fin 8, G.Adj x D[d8 k] ↔ k ∈ ({0, 2, 5} : Finset (Fin 8)) := fun k => by
        rw [hD_get]; have : G.Adj x C[c8 (cycAdd rx k.val)] ↔ cycAdd rx k.val ∈ Ax := by simp [Ax]
        rw [this, hAx233]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, cycAdd]
        have := rx.isLt; have := k.isLt; omega
      have hns : ∀ u v : Fin 8, u ∈ ({0, 2, 5} : Finset (Fin 8)) → v ∈ ({0, 2, 5} : Finset (Fin 8)) →
          u ≠ v → ¬G.Adj D[d8 (cycNext u)] D[d8 (cycNext v)] := fun u v hu hv huv => by
        rw [← hd8_next, ← hd8_next]
        exact longest_cycle_no_succ_adj hD hD_max hxD
          (fun h => huv (Fin.ext (by simpa [d8] using congrArg Fin.val h)))
          ((hx_iff u).mpr hu) ((hx_iff v).mpr hv)
      have hnp : ∀ u v : Fin 8, u ∈ ({0, 2, 5} : Finset (Fin 8)) → v ∈ ({0, 2, 5} : Finset (Fin 8)) →
          u ≠ v → ¬G.Adj D[d8 (cycPrev u)] D[d8 (cycPrev v)] := fun u v hu hv huv => by
        rw [← hd8_prev, ← hd8_prev]
        exact longest_cycle_no_pred_adj hD hD_max hxD
          (fun h => huv (Fin.ext (by simpa [d8] using congrArg Fin.val h)))
          ((hx_iff u).mpr hu) ((hx_iff v).mpr hv)
      let S : Finset V := {D[d8 0], D[d8 2], D[d8 5]}
      let X : Finset V := {x, D[d8 1]}
      have hScard : S.card ≤ 3 := le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)
      have hXcard : X.card = 2 := Finset.card_pair (hx_ne8 1)
      have hdisjXS : Disjoint X S := by
        rw [Finset.disjoint_left]; intro a ha haS
        simp only [X, S, Finset.mem_insert, Finset.mem_singleton] at ha haS
        rcases ha with rfl | rfl <;> rcases haS with h | h | h
        all_goals try exact hxD (h ▸ List.getElem_mem _)
        all_goals exact hne_d _ _ (by decide) h
      have hisol : ∀ a ∈ X, ∀ w : V, G.Adj a w → w ∈ S := by
        intro a ha w haw
        by_cases hwx : w = x
        · subst hwx
          simp only [X, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact (G.loopless.irrefl _ haw).elim
          · exact absurd ((hx_iff 1).mp haw.symm) (by decide)
        · have hwD : w ∈ D := by
            rw [List.mem_rotate]; by_contra hn
            have : w ∈ R := (hR_mem w).mpr hn
            rw [hR_eq, Finset.mem_singleton] at this; exact hwx this
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hwD
          have hk8 : ∃ k8 : Fin 8, D[k] = D[d8 k8] := ⟨⟨k, by omega⟩, rfl⟩
          rcases hk8 with ⟨k8, hdk8⟩
          rw [hdk8] at haw ⊢
          simp only [X, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · have h := (hx_iff k8).mp haw
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl | rfl <;> simp [S]
          · fin_cases k8
            · simp only [S, Finset.mem_insert, Finset.mem_singleton]; left; rfl
            · exact (G.loopless.irrefl _ haw).elim
            · simp only [S, Finset.mem_insert, Finset.mem_singleton]; right; left; rfl
            · exact (hns 0 2 (by decide) (by decide) (by decide) haw).elim
            · exact (hnp 2 5 (by decide) (by decide) (by decide) haw).elim
            · simp only [S, Finset.mem_insert, Finset.mem_singleton]; right; right; rfl
            · exact (hns 0 5 (by decide) (by decide) (by decide) haw).elim
            · exact (hnp 2 0 (by decide) (by decide) (by decide) haw).elim
      have h3S : D[d8 3] ∉ S := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_d 3 0 (by decide), hne_d 3 2 (by decide), hne_d 3 5 (by decide)⟩
      have h3X : D[d8 3] ∉ X := by
        simp only [X, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(hx_ne8 3).symm, hne_d 3 1 (by decide)⟩
      have hc3 := compAfterDelete_ge_of_isolated_and_other hdisjXS hisol h3S h3X
      have := hno_3cut_3comp S hScard; omega

/-- **Unconditional Exact Upper Bounds for 7 of 9 Small Orders (`n = 3, 4, 5, 6, 7, 8, 9`)**:
Zero exhaustive certificates needed for `n ∈ {3, 4, 5, 6, 7, 8, 9}`! -/
theorem nonham_toughness_le_exact_3_to_9 {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℚ} (hnh : ¬G.IsHamiltonian) (htough : IsTough G t) :
    (Fintype.card V = 3 → t ≤ 1 / 2) ∧
    (Fintype.card V = 4 → t ≤ 1 / 2) ∧
    (Fintype.card V = 5 → t ≤ 2 / 3) ∧
    (Fintype.card V = 6 → t ≤ 2 / 3) ∧
    (Fintype.card V = 7 → t ≤ 1) ∧
    (Fintype.card V = 8 → t ≤ 1) ∧
    (Fintype.card V = 9 → t ≤ 1) := by
  have henv := chvatal_erdos_envelope_values_3_to_10
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => nonham_toughness_le_two_thirds_of_card_eq_6 h hnh htough,
    fun h => ?_, fun h => ?_, fun h => nonham_toughness_le_one_of_card_eq_9 h hnh htough⟩
  · have := chvatal_erdos_nonham_toughness_bound_uncond (by omega) hnh htough; rw [h, henv.1] at this; exact this
  · have := chvatal_erdos_nonham_toughness_bound_uncond (by omega) hnh htough; rw [h, henv.2.1] at this; exact this
  · have := chvatal_erdos_nonham_toughness_bound_uncond (by omega) hnh htough; rw [h, henv.2.2.1] at this; exact this
  · have := chvatal_erdos_nonham_toughness_bound_uncond (by omega) hnh htough; rw [h, henv.2.2.2.2.1] at this; exact this
  · have := chvatal_erdos_nonham_toughness_bound_uncond (by omega) hnh htough; rw [h, henv.2.2.2.2.2.1] at this; exact this

end SmallOrderUpperBounds

/-! ## Section 4: Exact Non-Hamiltonian Witnesses (`n = 3..11` & all `n ≥ 7`) and `n = 10, 11` Reduction -/

section SmallOrderWitnesses

/-- `P_3`: 3-vertex path (`0 — 1 — 2`), non-Hamiltonian with exact toughness `1/2`. -/
def path3Graph : SimpleGraph (Fin 3) := graphOfEdgeList 3 [(0, 1), (1, 2)]
instance instDecidableRelPath3Graph : DecidableRel path3Graph.Adj := instDecidableRelGraphOfEdgeList 3 [(0, 1), (1, 2)]

/-- `P_4`: 4-vertex path (`0 — 1 — 2 — 3`), non-Hamiltonian with exact toughness `1/2`. -/
def path4Graph : SimpleGraph (Fin 4) := graphOfEdgeList 4 [(0, 1), (1, 2), (2, 3)]
instance instDecidableRelPath4Graph : DecidableRel path4Graph.Adj := instDecidableRelGraphOfEdgeList 4 [(0, 1), (1, 2), (2, 3)]

/-- `K_{2, 3}`: 5-vertex complete bipartite graph (`{0, 1}` vs `{2, 3, 4}`), non-Hamiltonian with exact toughness `2/3`. -/
def k23Graph : SimpleGraph (Fin 5) :=
  graphOfEdgeList 5 [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
instance instDecidableRelK23Graph : DecidableRel k23Graph.Adj := instDecidableRelGraphOfEdgeList 5 [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]

/-- `W_6`: 6-vertex graph (`K_2` on `{0, 1}` completely joined to `{2}`, `{3}`, `{4—5}`),
non-Hamiltonian with exact toughness `2/3`. -/
def w6Graph : SimpleGraph (Fin 6) :=
  graphOfEdgeList 6 [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (4, 5)]
instance instDecidableRelW6Graph : DecidableRel w6Graph.Adj :=
  instDecidableRelGraphOfEdgeList 6 [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (4, 5)]

/-- **Uniform `τ = 1` Non-Hamiltonian Family for ALL `n = 7 + m ≥ 7` (`Sp1Family m`)**:
Clique `Fin (4 + m)` (vertex `0` is `a`, vertices `1, 2, 3` are `r_1, r_2, r_3`, rest extra clique vertices)
plus three independent vertices `Fin 3` (`i_j` adjacent ONLY to `a = inr 0` and `r_j = inr (j.val + 1)`).
Matches the paper's exact construction in the proof of Theorem `thm:census`! -/
abbrev Sp1Vert (m : ℕ) : Type := Fin 3 ⊕ Fin (4 + m)

def sp1Adj (m : ℕ) : Sp1Vert m → Sp1Vert m → Prop
  | .inr u, .inr v => u ≠ v
  | .inl j, .inr v => v.val = 0 ∨ v.val = j.val + 1
  | .inr v, .inl j => v.val = 0 ∨ v.val = j.val + 1
  | .inl _, .inl _ => False

theorem sp1Family_symm (m : ℕ) : Symmetric (sp1Adj m) := by
  intro u v h; cases u <;> cases v <;> simp [sp1Adj] at h ⊢ <;> tauto

theorem sp1Family_loopless (m : ℕ) : Std.Irrefl (sp1Adj m) :=
  ⟨by intro u; cases u <;> simp [sp1Adj]⟩

def sp1Family (m : ℕ) : SimpleGraph (Sp1Vert m) where
  Adj := sp1Adj m
  symm := ⟨sp1Family_symm m⟩
  loopless := sp1Family_loopless m

instance instDecidableRelSp1Family (m : ℕ) : DecidableRel (sp1Family m).Adj := fun u v =>
  Sum.casesOn u
    (fun j => Sum.casesOn v (fun _ => isFalse id) (fun w => inferInstanceAs (Decidable (w.val = 0 ∨ w.val = j.val + 1))))
    (fun w => Sum.casesOn v (fun j => inferInstanceAs (Decidable (w.val = 0 ∨ w.val = j.val + 1))) (fun z => inferInstanceAs (Decidable (w ≠ z))))

theorem path3Graph_witness :
    ¬path3Graph.IsHamiltonian ∧ IsTough path3Graph (1 / 2) ∧
    (∀ t : ℚ, IsTough path3Graph t → t ≤ 1 / 2) := by
  have hcut : compAfterDelete path3Graph ({1} : Finset (Fin 3)) ≥ 2 := by
    have h := compAfterDelete_ge_of_isolated_and_other (G := path3Graph) (S := {1}) (X := {0})
      (by decide) (fun x hx w hw => by
        rw [Finset.mem_singleton] at hx; subst hx; fin_cases w <;> simp_all [path3Graph, graphOfEdgeList, edgeListAdjBool])
      (y := 2) (by decide) (by decide)
    simpa using h
  have hle : ∀ t : ℚ, IsTough path3Graph t → t ≤ 1 / 2 := fun t ht => by
    have h := ht {1} hcut; rw [Finset.card_singleton] at h; norm_num at h
    have hc : (2 : ℚ) ≤ (compAfterDelete path3Graph {1} : ℚ) := by exact_mod_cast hcut
    by_cases ht0 : 0 ≤ t
    · nlinarith
    · linarith
  have hnh : ¬path3Graph.IsHamiltonian := fun hH => by
    have := hle 1 (isTough_one_of_isHamiltonian (by simp) hH); norm_num at this
  refine ⟨hnh, ?_, hle⟩
  intro S hS
  have hsum := compAfterDelete_add_card_le path3Graph S
  have hS1 : 1 ≤ S.card := by
    by_contra h0
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hSe] at hS
    have hconn : path3Graph.Connected := by
      refine SimpleGraph.Connected.mk fun u v => ?_
      have h01 : path3Graph.Adj 0 1 := by decide
      have h12 : path3Graph.Adj 1 2 := by decide
      fin_cases u <;> fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact h01.symm.reachable
      · exact SimpleGraph.Reachable.refl _
      · exact h12.reachable
      · exact h12.symm.reachable.trans h01.symm.reachable
      · exact h12.symm.reachable
      · exact SimpleGraph.Reachable.refl _
    have h1 : compAfterDelete path3Graph ∅ = 1 := by
      unfold compAfterDelete
      have e : path3Graph.induce ((∅ : Finset (Fin 3)) : Set (Fin 3))ᶜ ≃g path3Graph :=
        { toFun := Subtype.val, invFun := fun v => ⟨v, by simp⟩,
          left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
      rw [show numComponents (path3Graph.induce ((∅ : Finset (Fin 3)) : Set (Fin 3))ᶜ) = numComponents path3Graph from
        Nat.card_congr e.connectedComponentEquiv]
      exact numComponents_eq_one_of_connected hconn
    unfold IsSeparatingSet at hS; omega
  have hc2 : compAfterDelete path3Graph S = 2 := by unfold IsSeparatingSet at hS; simp at hsum; omega
  rw [hc2]; have hS1q : (1 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hS1
  linarith

theorem path4Graph_witness :
    ¬path4Graph.IsHamiltonian ∧ IsTough path4Graph (1 / 2) ∧
    (∀ t : ℚ, IsTough path4Graph t → t ≤ 1 / 2) := by
  have hcut : compAfterDelete path4Graph ({1} : Finset (Fin 4)) ≥ 2 := by
    have h := compAfterDelete_ge_of_isolated_and_other (G := path4Graph) (S := {1}) (X := {0})
      (by decide) (fun x hx w hw => by
        rw [Finset.mem_singleton] at hx; subst hx; fin_cases w <;> simp_all [path4Graph, graphOfEdgeList, edgeListAdjBool])
      (y := 2) (by decide) (by decide)
    simpa using h
  have hle : ∀ t : ℚ, IsTough path4Graph t → t ≤ 1 / 2 := fun t ht => by
    have h := ht {1} hcut; rw [Finset.card_singleton] at h; norm_num at h
    have hc : (2 : ℚ) ≤ (compAfterDelete path4Graph {1} : ℚ) := by exact_mod_cast hcut
    by_cases ht0 : 0 ≤ t
    · nlinarith
    · linarith
  have hnh : ¬path4Graph.IsHamiltonian := fun hH => by
    have := hle 1 (isTough_one_of_isHamiltonian (by simp) hH); norm_num at this
  refine ⟨hnh, ?_, hle⟩
  intro S hS
  have hsum := compAfterDelete_add_card_le path4Graph S
  have h01 : path4Graph.Adj 0 1 := by decide
  have h12 : path4Graph.Adj 1 2 := by decide
  have h23 : path4Graph.Adj 2 3 := by decide
  have hS1 : 1 ≤ S.card := by
    by_contra h0
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hSe] at hS
    have hconn : path4Graph.Connected := by
      refine SimpleGraph.Connected.mk fun u v => ?_
      have hr : ∀ x : Fin 4, path4Graph.Reachable 0 x := fun x => by
        fin_cases x
        · exact SimpleGraph.Reachable.refl _
        · exact h01.reachable
        · exact h01.reachable.trans h12.reachable
        · exact (h01.reachable.trans h12.reachable).trans h23.reachable
      exact (hr u).symm.trans (hr v)
    have h1 : compAfterDelete path4Graph ∅ = 1 := by
      unfold compAfterDelete
      have e : path4Graph.induce ((∅ : Finset (Fin 4)) : Set (Fin 4))ᶜ ≃g path4Graph :=
        { toFun := Subtype.val, invFun := fun v => ⟨v, by simp⟩,
          left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
      rw [show numComponents _ = numComponents path4Graph from Nat.card_congr e.connectedComponentEquiv]
      exact numComponents_eq_one_of_connected hconn
    unfold IsSeparatingSet at hS; omega
  -- If `|S| = 1`, deleting one vertex from `P_4` leaves at most 2 components!
  by_cases hS2 : 2 ≤ S.card
  · have hc2 : compAfterDelete path4Graph S ≤ 2 := by simp at hsum; omega
    have hcq : (compAfterDelete path4Graph S : ℚ) ≤ 2 := by exact_mod_cast hc2
    have hSq : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hS2
    linarith
  · have hS_eq1 : S.card = 1 := by omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS_eq1
    have hc_le2 : compAfterDelete path4Graph {v} ≤ 2 := by
      -- Cover `P_4 - {v}` by at most 2 representatives (`{0, 3}` works unless `v = 0` or `v = 3`, in which case `{1}` or `{2}`!).
      unfold compAfterDelete
      fin_cases v
      · exact (numComponents_le_card_of_cover (T := {⟨1, by decide⟩}) fun u => by
          refine ⟨⟨1, by decide⟩, by simp, ?_⟩
          rcases u with ⟨u, hu⟩; fin_cases u
          · exact (hu (by simp)).elim
          · rfl
          · exact (show (path4Graph.induce (({0} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj ⟨2, by decide⟩ ⟨1, by decide⟩ from h12.symm).reachable
          · exact (show (path4Graph.induce (({0} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj ⟨3, by decide⟩ ⟨2, by decide⟩ from h23.symm).reachable.trans
              (show (path4Graph.induce (({0} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj ⟨2, by decide⟩ ⟨1, by decide⟩ from h12.symm).reachable).trans (by simp)
      · exact (numComponents_le_card_of_cover (T := {⟨0, by decide⟩, ⟨2, by decide⟩}) fun u => by
          rcases u with ⟨u, hu⟩; fin_cases u
          · exact ⟨⟨0, by decide⟩, by simp, by rfl⟩
          · exact (hu (by simp)).elim
          · exact ⟨⟨2, by decide⟩, by simp, by rfl⟩
          · exact ⟨⟨2, by decide⟩, by simp,
              (show (path4Graph.induce (({1} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj ⟨3, by decide⟩ ⟨2, by decide⟩ from h23.symm).reachable⟩).trans Finset.card_le_two
      · exact (numComponents_le_card_of_cover (T := {⟨0, by decide⟩, ⟨3, by decide⟩}) fun u => by
          rcases u with ⟨u, hu⟩; fin_cases u
          · exact ⟨⟨0, by decide⟩, by simp, by rfl⟩
          · exact ⟨⟨0, by decide⟩, by simp,
              (show (path4Graph.induce (({2} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj ⟨1, by decide⟩ ⟨0, by decide⟩ from h01.symm).reachable⟩
          · exact (hu (by simp)).elim
          · exact ⟨⟨3, by decide⟩, by simp, by rfl⟩).trans Finset.card_le_two
      · exact (numComponents_le_card_of_cover (T := {⟨0, by decide⟩}) fun u => by
          refine ⟨⟨0, by decide⟩, by simp, ?_⟩
          rcases u with ⟨u, hu⟩; fin_cases u
          · rfl
          · exact (show (path4Graph.induce (({3} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj ⟨1, by decide⟩ ⟨0, by decide⟩ from h01.symm).reachable
          · exact (show (path4Graph.induce (({3} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj ⟨2, by decide⟩ ⟨1, by decide⟩ from h12.symm).reachable.trans
              (show (path4Graph.induce (({3} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj ⟨1, by decide⟩ ⟨0, by decide⟩ from h01.symm).reachable
          · exact (hu (by simp)).elim).trans (by simp)
    rw [Finset.card_singleton]; norm_num
    have hcq : (compAfterDelete path4Graph {v} : ℚ) ≤ 2 := by exact_mod_cast hc_le2
    linarith

theorem k23Graph_witness :
    ¬k23Graph.IsHamiltonian ∧ IsTough k23Graph (2 / 3) ∧
    (∀ t : ℚ, IsTough k23Graph t → t ≤ 2 / 3) := by
  have hcut : compAfterDelete k23Graph ({0, 1} : Finset (Fin 5)) ≥ 3 := by
    have h := compAfterDelete_ge_of_isolated_and_other (G := k23Graph) (S := {0, 1}) (X := {2, 3})
      (by decide) (fun x hx w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> fin_cases w <;> simp_all [k23Graph, graphOfEdgeList, edgeListAdjBool])
      (y := 4) (by decide) (by decide)
    simpa using h
  have hle : ∀ t : ℚ, IsTough k23Graph t → t ≤ 2 / 3 := fun t ht => by
    have h := ht {0, 1} (by unfold IsSeparatingSet; omega)
    have h2 : ({0, 1} : Finset (Fin 5)).card = 2 := by decide
    rw [h2] at h; norm_num at h
    have hc : (3 : ℚ) ≤ (compAfterDelete k23Graph {0, 1} : ℚ) := by exact_mod_cast hcut
    by_cases ht0 : 0 ≤ t
    · nlinarith
    · linarith
  have hnh : ¬k23Graph.IsHamiltonian := fun hH => by
    have := hle 1 (isTough_one_of_isHamiltonian (by simp) hH); norm_num at this
  refine ⟨hnh, ?_, hle⟩
  intro S hS
  have hsum := compAfterDelete_add_card_le k23Graph S
  -- If `S` misses a vertex `a ∈ {0, 1}` AND a vertex `b ∈ {2, 3, 4}`, then `K_{2, 3} - S` is connected!
  have hpart : ({0, 1} : Finset (Fin 5)) ⊆ S ∨ ({2, 3, 4} : Finset (Fin 5)) ⊆ S := by
    by_contra hnot; push Not at hnot
    obtain ⟨a, ha, haS⟩ := Finset.not_subset.mp hnot.1
    obtain ⟨b, hb, hbS⟩ := Finset.not_subset.mp hnot.2
    have hadj_ab : ∀ u ∈ ({0, 1} : Finset (Fin 5)), ∀ v ∈ ({2, 3, 4} : Finset (Fin 5)), k23Graph.Adj u v := by
      intro u hu v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide
    haveI : Nonempty ↑(S : Set (Fin 5))ᶜ := ⟨⟨a, haS⟩⟩
    have hconn : (k23Graph.induce (S : Set (Fin 5))ᶜ).Connected := by
      refine SimpleGraph.Connected.mk fun u v => ?_
      have hr : ∀ w : ↑(S : Set (Fin 5))ᶜ, (k23Graph.induce (S : Set (Fin 5))ᶜ).Reachable ⟨a, haS⟩ w := fun w => by
        by_cases hw : w.1 ∈ ({2, 3, 4} : Finset (Fin 5))
        · exact (show (k23Graph.induce (S : Set (Fin 5))ᶜ).Adj ⟨a, haS⟩ w from hadj_ab a ha w.1 hw).reachable
        · have hw01 : w.1 ∈ ({0, 1} : Finset (Fin 5)) := by
            rcases w with ⟨wv, _⟩; fin_cases wv <;> simp_all
          exact (show (k23Graph.induce (S : Set (Fin 5))ᶜ).Adj ⟨a, haS⟩ ⟨b, hbS⟩ from hadj_ab a ha b hb).reachable.trans
            (show (k23Graph.induce (S : Set (Fin 5))ᶜ).Adj ⟨b, hbS⟩ w from (hadj_ab w.1 hw01 b hb).symm).reachable
      exact (hr u).symm.trans (hr v)
    have h1 : compAfterDelete k23Graph S = 1 := numComponents_eq_one_of_connected hconn
    unfold IsSeparatingSet at hS; omega
  rcases hpart with h01 | h234
  · have hS2 : 2 ≤ S.card := (show ({0, 1} : Finset (Fin 5)).card = 2 by decide) ▸ Finset.card_le_card h01
    have hc3 : compAfterDelete k23Graph S ≤ 3 := by simp at hsum; omega
    have hcq : (compAfterDelete k23Graph S : ℚ) ≤ 3 := by exact_mod_cast hc3
    have hSq : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hS2
    linarith
  · have hS3 : 3 ≤ S.card := (show ({2, 3, 4} : Finset (Fin 5)).card = 3 by decide) ▸ Finset.card_le_card h234
    have hc2 : compAfterDelete k23Graph S ≤ 2 := by simp at hsum; omega
    have hcq : (compAfterDelete k23Graph S : ℚ) ≤ 2 := by exact_mod_cast hc2
    have hSq : (3 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hS3
    linarith

theorem w6Graph_witness :
    ¬w6Graph.IsHamiltonian ∧ IsTough w6Graph (2 / 3) ∧
    (∀ t : ℚ, IsTough w6Graph t → t ≤ 2 / 3) := by
  have hcut : compAfterDelete w6Graph ({0, 1} : Finset (Fin 6)) ≥ 3 := by
    have h := compAfterDelete_ge_of_isolated_and_other (G := w6Graph) (S := {0, 1}) (X := {2, 3})
      (by decide) (fun x hx w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> fin_cases w <;> simp_all [w6Graph, graphOfEdgeList, edgeListAdjBool])
      (y := 4) (by decide) (by decide)
    simpa using h
  have hle : ∀ t : ℚ, IsTough w6Graph t → t ≤ 2 / 3 := fun t ht => by
    have h := ht {0, 1} (by unfold IsSeparatingSet; omega)
    have h2 : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
    rw [h2] at h; norm_num at h
    have hc : (3 : ℚ) ≤ (compAfterDelete w6Graph {0, 1} : ℚ) := by exact_mod_cast hcut
    by_cases ht0 : 0 ≤ t
    · nlinarith
    · linarith
  have hnh : ¬w6Graph.IsHamiltonian := fun hH => by
    have := hle 1 (isTough_one_of_isHamiltonian (by simp) hH); norm_num at this
  refine ⟨hnh, ?_, hle⟩
  intro S hS
  -- Vertices `0` and `1` are universal in `w6Graph`, so ANY separating set MUST contain `{0, 1}`!
  have h0S : (0 : Fin 6) ∈ S := by
    by_contra h0
    haveI : Nonempty ↑(S : Set (Fin 6))ᶜ := ⟨⟨0, h0⟩⟩
    have hconn : (w6Graph.induce (S : Set (Fin 6))ᶜ).Connected := by
      refine SimpleGraph.Connected.mk fun u v => ?_
      have hr : ∀ w : ↑(S : Set (Fin 6))ᶜ, (w6Graph.induce (S : Set (Fin 6))ᶜ).Reachable ⟨0, h0⟩ w := fun w => by
        by_cases hw : w.1 = 0
        · rw [show w = ⟨0, h0⟩ from Subtype.ext hw]
        · exact (show (w6Graph.induce (S : Set (Fin 6))ᶜ).Adj ⟨0, h0⟩ w from by
            rcases w with ⟨wv, _⟩; change w6Graph.Adj 0 wv
            fin_cases wv <;> first | exact (hw rfl).elim | decide).reachable
      exact (hr u).symm.trans (hr v)
    have h1 : compAfterDelete w6Graph S = 1 := numComponents_eq_one_of_connected hconn
    unfold IsSeparatingSet at hS; omega
  have h1S : (1 : Fin 6) ∈ S := by
    by_contra h1
    haveI : Nonempty ↑(S : Set (Fin 6))ᶜ := ⟨⟨1, h1⟩⟩
    have hconn : (w6Graph.induce (S : Set (Fin 6))ᶜ).Connected := by
      refine SimpleGraph.Connected.mk fun u v => ?_
      have hr : ∀ w : ↑(S : Set (Fin 6))ᶜ, (w6Graph.induce (S : Set (Fin 6))ᶜ).Reachable ⟨1, h1⟩ w := fun w => by
        by_cases hw : w.1 = 1
        · rw [show w = ⟨1, h1⟩ from Subtype.ext hw]
        · exact (show (w6Graph.induce (S : Set (Fin 6))ᶜ).Adj ⟨1, h1⟩ w from by
            rcases w with ⟨wv, _⟩; change w6Graph.Adj 1 wv
            fin_cases wv <;> first | exact (hw rfl).elim | decide).reachable
      exact (hr u).symm.trans (hr v)
    have h1' : compAfterDelete w6Graph S = 1 := numComponents_eq_one_of_connected hconn
    unfold IsSeparatingSet at hS; omega
  have hS2 : 2 ≤ S.card := by
    have hsub : ({0, 1} : Finset (Fin 6)) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (show ({0, 1} : Finset (Fin 6)).card = 2 by decide) ▸ Finset.card_le_card hsub
  -- Every vertex outside `S` is in `{2, 3, 4, 5}`, and `4 — 5` is an edge, so `compAfterDelete w6Graph S ≤ 3`!
  have hc3 : compAfterDelete w6Graph S ≤ 3 := by
    classical
    by_cases hS3 : 3 ≤ S.card
    · have hsum := compAfterDelete_add_card_le w6Graph S; simp at hsum; omega
    · have hS_eq : S = {0, 1} := Finset.eq_of_subset_of_card_le
        (fun x hx => by
          by_contra hx01
          have hsub : ({0, 1, x} : Finset (Fin 6)) ⊆ S := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have h3 : ({0, 1, x} : Finset (Fin 6)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp; intro h; exact hx01 (by simp [h])),
                Finset.card_insert_of_notMem (by simp; intro h; exact hx01 (by simp [h])), Finset.card_singleton]
          have := Finset.card_le_card hsub; omega)
        (by rw [show ({0, 1} : Finset (Fin 6)).card = 2 by decide]; omega)
      rw [hS_eq]; unfold compAfterDelete
      refine (numComponents_le_card_of_cover (T := {⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}) fun u => by
        rcases u with ⟨u, hu⟩; fin_cases u
        · exact (hu (by simp)).elim
        · exact (hu (by simp)).elim
        · exact ⟨⟨2, by decide⟩, by simp, by rfl⟩
        · exact ⟨⟨3, by decide⟩, by simp, by rfl⟩
        · exact ⟨⟨4, by decide⟩, by simp, by rfl⟩
        · exact ⟨⟨4, by decide⟩, by simp,
            (show (w6Graph.induce (({0, 1} : Finset (Fin 6)) : Set (Fin 6))ᶜ).Adj ⟨5, by decide⟩ ⟨4, by decide⟩ from
              (by decide : w6Graph.Adj 5 4)).reachable⟩).trans ?_
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
  have hcq : (compAfterDelete w6Graph S : ℚ) ≤ 3 := by exact_mod_cast hc3
  have hSq : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hS2
  linarith

/-- **Uniform `τ = 1` Non-Hamiltonian Family Theorem (`sp1Family_witness`)**:
For EVERY `m : ℕ` (order `n = 7 + m ≥ 7`, covering `n = 7, 8, 9, 10, 11` and all larger `n`),
`sp1Family m` has `7 + m` vertices, is non-Hamiltonian, and has exact toughness `1`. -/
theorem sp1Family_witness (m : ℕ) :
    Fintype.card (Sp1Vert m) = 7 + m ∧
    ¬(sp1Family m).IsHamiltonian ∧
    IsTough (sp1Family m) 1 ∧
    (∀ t : ℚ, IsTough (sp1Family m) t → t ≤ 1) := by
  classical
  have hcard : Fintype.card (Sp1Vert m) = 7 + m := by
    simp only [Sp1Vert, Fintype.card_sum, Fintype.card_fin]; omega
  let a : Sp1Vert m := .inr ⟨0, by omega⟩
  let r : Fin 3 → Sp1Vert m := fun j => .inr ⟨j.val + 1, by omega⟩
  -- 1. Non-Hamiltonian: every `inl j` has only 2 neighbors `{a, r j}`, forcing 3 cycle edges incident to `a`!
  have hnh : ¬(sp1Family m).IsHamiltonian := by
    intro hH
    obtain ⟨e, he⟩ := isHamiltonian_exists_cyclic_equiv (by omega) hH
    let p : Fin 3 → Fin (Fintype.card (Sp1Vert m)) := fun j => e.symm (.inl j)
    let pa := e.symm a
    -- For each `j : Fin 3`, either `cycNext (p j) = pa` or `cycPrev (p j) = pa`!
    have htouch : ∀ j : Fin 3, p j = cycPrev pa ∨ p j = cycNext pa := by
      intro j
      have h1 : (sp1Family m).Adj (.inl j) (e (cycNext (p j))) := by
        simpa [p] using he (p j)
      have h2 : (sp1Family m).Adj (.inl j) (e (cycPrev (p j))) := by
        have := (he (cycPrev (p j))).symm
        rwa [cycNext_cycPrev, e.apply_symm_apply] at this
      have hne12 : e (cycNext (p j)) ≠ e (cycPrev (p j)) := by
        intro heq
        have hidx := e.injective heq
        have hval := congrArg Fin.val hidx
        simp only [cycNext, cycPrev] at hval
        let N := Fintype.card (Sp1Vert m)
        change ((p j).val + 1) % N = ((p j).val + N - 1) % N at hval
        have hN3 : 3 ≤ N := by omega
        have hk : (p j).val < N := (p j).isLt
        by_cases hk0 : (p j).val = 0
        · rw [hk0, Nat.zero_add, Nat.zero_add,
            Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt (by omega : N - 1 < N)] at hval
          omega
        · by_cases hkl : (p j).val = N - 1
          · rw [hkl] at hval
            have h1' : N - 1 + 1 = N := by omega
            have h2' : N - 1 + N - 1 = (N - 2) + N := by omega
            rw [h1', Nat.mod_self, h2', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : N - 2 < N)] at hval
            omega
          · have h2' : (p j).val + N - 1 = ((p j).val - 1) + N := by omega
            rw [Nat.mod_eq_of_lt (by omega : (p j).val + 1 < N), h2', Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : (p j).val - 1 < N)] at hval
            omega
      have hmem : ∀ w, (sp1Family m).Adj (.inl j) w → w = a ∨ w = r j := fun w hw => by
        cases w with
        | inl _ => cases hw
        | inr v =>
          rcases hw with h0 | hj
          · left; exact congrArg Sum.inr (Fin.ext h0)
          · right; exact congrArg Sum.inr (Fin.ext hj)
      rcases hmem _ h1 with h1a | h1r <;> rcases hmem _ h2 with h2a | h2r
      · exact (hne12 (h1a.trans h2a.symm)).elim
      · left; have := congrArg e.symm h1a; rw [e.symm_apply_apply] at this
        dsimp only [pa]; rw [← this, cycPrev_cycNext]
      · right; have := congrArg e.symm h2a; rw [e.symm_apply_apply] at this
        dsimp only [pa]; rw [← this, cycNext_cycPrev]
      · exact (hne12 (h1r.trans h2r.symm)).elim
    -- Three distinct `p 0, p 1, p 2` lie in the 2-element set `{cycPrev pa, cycNext pa}`!
    have hp_inj : Function.Injective p := fun i j h => by
      have := e.symm.injective h; exact Sum.inl.inj this
    have hsub : (Finset.univ.image p) ⊆ {cycPrev pa, cycNext pa} := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      rcases htouch j with h | h <;> simp [h]
    have h3 : (Finset.univ.image p).card = 3 := by
      rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  -- 2. Upper bound `t ≤ 1` via cut `{a, r 0}` leaving `{.inl 0}` isolated and `r 1` outside!
  have hle1 : ∀ t : ℚ, IsTough (sp1Family m) t → t ≤ 1 := fun t ht => by
    let S : Finset (Sp1Vert m) := {a, r 0}
    have hcut : 2 ≤ compAfterDelete (sp1Family m) S := by
      have h := compAfterDelete_ge_of_isolated_and_other (G := sp1Family m) (S := S) (X := {.inl 0})
        (by rw [Finset.disjoint_singleton_left]; simp [S, a, r])
        (fun x hx w hw => by
          rw [Finset.mem_singleton] at hx; subst hx
          cases w with
          | inl _ => cases hw
          | inr v =>
            rcases hw with h0 | h1
            · exact Finset.mem_insert.mpr (Or.inl (congrArg Sum.inr (Fin.ext h0)))
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg Sum.inr (Fin.ext h1)))))
        (y := r 1) (by simp [S, a, r, Fin.ext_iff]) (by simp [r])
      simpa using h
    have h := ht S hcut
    have hS2 : S.card ≤ 2 := Finset.card_le_two
    have hSq : (S.card : ℚ) ≤ 2 := by exact_mod_cast hS2
    have hcq : (2 : ℚ) ≤ (compAfterDelete (sp1Family m) S : ℚ) := by exact_mod_cast hcut
    by_cases ht0 : 0 ≤ t
    · nlinarith
    · linarith
  -- 3. Lower bound `IsTough (sp1Family m) 1`:
  have ht1 : IsTough (sp1Family m) 1 := by
    intro S hS
    rw [one_mul]; norm_cast
    -- First, `a ∈ S` (otherwise `a` is adjacent to EVERY other vertex in the clique AND every `inl j` → connected!).
    have haS : a ∈ S := by
      by_contra ha
      haveI : Nonempty ↑(S : Set (Sp1Vert m))ᶜ := ⟨⟨a, ha⟩⟩
      have hconn : ((sp1Family m).induce (S : Set (Sp1Vert m))ᶜ).Connected := by
        refine SimpleGraph.Connected.mk fun u v => ?_
        have hr : ∀ w : ↑(S : Set (Sp1Vert m))ᶜ,
            ((sp1Family m).induce (S : Set (Sp1Vert m))ᶜ).Reachable ⟨a, ha⟩ w := fun w => by
          by_cases hwa : w.1 = a
          · rw [show w = ⟨a, ha⟩ from Subtype.ext hwa]
          · refine (show ((sp1Family m).induce (S : Set (Sp1Vert m))ᶜ).Adj ⟨a, ha⟩ w from ?_).reachable
            change sp1Adj m a w.1
            cases hw1 : w.1 with
            | inl j => simp [a, sp1Adj]
            | inr k =>
              simp only [a, sp1Adj]
              intro heq
              exact hwa (by rw [hw1, ← heq])
        exact (hr u).symm.trans (hr v)
      have h1 : compAfterDelete (sp1Family m) S = 1 := numComponents_eq_one_of_connected hconn
      unfold IsSeparatingSet at hS; omega
    -- Let `J := {j : Fin 3 | r j ∈ S}` and `K' := {k : Fin (4 + m) | Sum.inr k ∉ S}`.
    -- Cover all components of `G - S` by `{inl j | j ∈ J ∧ inl j ∉ S}` plus at most 1 vertex from `K'`!
    let J : Finset (Fin 3) := Finset.univ.filter fun j : Fin 3 => r j ∈ S
    have hJS : insert a (J.image r) ⊆ S := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | h
      · exact haS
      · rcases Finset.mem_image.mp h with ⟨j, hj, rfl⟩; exact (Finset.mem_filter.mp hj).2
    have hS_ge : J.card + 1 ≤ S.card := by
      have ha_not : a ∉ J.image r := by
        intro h; rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
        have := congrArg Fin.val (Sum.inr.inj hj); simp at this
      have hr_inj : Function.Injective r := fun i j h => Fin.ext (by
        simp only [r] at h; have := congrArg Fin.val (Sum.inr.inj h); dsimp only at this; omega)
      calc J.card + 1 = (insert a (J.image r)).card := by
            rw [Finset.card_insert_of_notMem ha_not, Finset.card_image_of_injective _ hr_inj]
        _ ≤ S.card := Finset.card_le_card hJS
    let H := (sp1Family m).induce (S : Set (Sp1Vert m))ᶜ
    let isolVerts : Finset ↑(S : Set (Sp1Vert m))ᶜ :=
      Finset.univ.filter fun u => ∃ j ∈ J, u.1 = .inl j
    have hisol_le : isolVerts.card ≤ J.card := by
      have hsub : isolVerts.image (fun u : ↑(S : Set (Sp1Vert m))ᶜ => u.1) ⊆ J.image Sum.inl := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        rcases (Finset.mem_filter.mp hu).2 with ⟨j, hj, hu_eq⟩
        exact Finset.mem_image.mpr ⟨j, hj, hu_eq.symm⟩
      calc isolVerts.card = (isolVerts.image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (J.image Sum.inl).card := Finset.card_le_card hsub
        _ ≤ J.card := Finset.card_image_le
    by_cases hK : ∃ k : Fin (4 + m), (.inr k : Sp1Vert m) ∉ S
    · obtain ⟨k₀, hk₀⟩ := hK
      let T : Finset ↑(S : Set (Sp1Vert m))ᶜ := insert ⟨.inr k₀, hk₀⟩ isolVerts
      have hcover : ∀ u : ↑(S : Set (Sp1Vert m))ᶜ, ∃ t ∈ T, H.Reachable u t := by
        intro u
        cases hu : u.1 with
        | inr k =>
          refine ⟨⟨.inr k₀, hk₀⟩, Finset.mem_insert_self _ _, ?_⟩
          by_cases hkk : k = k₀
          · rw [show u = ⟨.inr k₀, hk₀⟩ from Subtype.ext (by rw [hu, hkk])]
          · exact (show H.Adj u ⟨.inr k₀, hk₀⟩ by change (sp1Family m).Adj u.1 (.inr k₀); rw [hu]; exact hkk).reachable
        | inl j =>
          by_cases hj : j ∈ J
          · exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, hu⟩),
              SimpleGraph.Reachable.refl _⟩
          · have hrj : r j ∉ S := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hstep1 : H.Reachable u ⟨r j, hrj⟩ :=
              (show H.Adj u ⟨r j, hrj⟩ by change (sp1Family m).Adj u.1 (r j); rw [hu]; exact Or.inr rfl).reachable
            have hstep2 : H.Reachable ⟨r j, hrj⟩ ⟨.inr k₀, hk₀⟩ := by
              by_cases heq : (⟨j.val + 1, by omega⟩ : Fin (4 + m)) = k₀
              · rw [show (⟨r j, hrj⟩ : ↑(S : Set (Sp1Vert m))ᶜ) = ⟨.inr k₀, hk₀⟩ from Subtype.ext (by simp [r, heq])]
              · exact (show H.Adj ⟨r j, hrj⟩ ⟨.inr k₀, hk₀⟩ from heq).reachable
            exact ⟨⟨.inr k₀, hk₀⟩, Finset.mem_insert_self _ _, hstep1.trans hstep2⟩
      have hc := numComponents_le_card_of_cover T hcover
      have hTcard : T.card ≤ isolVerts.card + 1 := Finset.card_insert_le _ _
      change numComponents H ≤ S.card; omega
    · push Not at hK
      have hcover : ∀ u : ↑(S : Set (Sp1Vert m))ᶜ, ∃ t ∈ isolVerts, H.Reachable u t := by
        intro u
        cases hu : u.1 with
        | inr k => exact (u.2 (hu.symm ▸ hK k)).elim
        | inl j =>
          have hj : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK ⟨j.val + 1, by omega⟩⟩
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, hu⟩, SimpleGraph.Reachable.refl _⟩
      have hc := numComponents_le_card_of_cover isolVerts hcover
      change numComponents H ≤ S.card; omega
  exact ⟨hcard, hnh, ht1, hle1⟩

/-- **Unconditional Structural Reduction for `n = 10, 11` (`nonham_toughness_gt_one_reduction`)**:
Every non-Hamiltonian graph on `n ≥ 10` vertices with `IsTough G t` and `1 < t` satisfies:
1. `3`-connected (`IsKConnected G 3`),
2. minimum degree `δ(G) ≥ 3`,
3. independence number `4 ≤ α(G) ≤ (n - 1) / 2` (i.e. `∃ I` independent of size `≥ 4`, and every
   independent set `I` satisfies `2 * |I| < n`),
4. `t ≤ chvatalErdosEnvelope n` (in particular, `t ≤ 3/2` for `n = 10` and `t ≤ 3/2` for `n = 11`!).
This is the exact unconditional structural reduction used to justify the `geng` search space
(`2`-connected, `δ ≥ 3`) for `n = 10, 11` in Draft 1. -/
theorem nonham_toughness_gt_one_reduction {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℚ}
    (hn : 10 ≤ Fintype.card V) (hnh : ¬G.IsHamiltonian) (htough : IsTough G t) (ht1 : 1 < t) :
    IsKConnected G 3 ∧
    (∀ v : V, 3 ≤ G.degree v) ∧
    (∃ I : Finset V, IsIndepFinset G I ∧ 4 ≤ I.card) ∧
    (∀ I : Finset V, IsIndepFinset G I → 2 * I.card < Fintype.card V) ∧
    t ≤ chvatalErdosEnvelope (Fintype.card V) ∧
    (Fintype.card V = 10 ∨ Fintype.card V = 11 → t ≤ 3 / 2) := by
  classical
  have h3conn : IsKConnected G 3 := by
    refine ⟨by omega, fun S hS => ?_⟩
    have hne : (S : Set V)ᶜ.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x => by
        by_contra hx; exact Set.eq_empty_iff_forall_notMem.mp hemp x hx
      rw [huniv, Finset.card_univ] at hS; omega
    haveI : Nonempty ↑(S : Set V)ᶜ := hne.to_subtype
    have hpos : 0 < compAfterDelete G S := by
      unfold compAfterDelete; rw [numComponents_eq_fintype_card, Fintype.card_pos_iff]
      exact ⟨(G.induce (S : Set V)ᶜ).connectedComponentMk (Classical.arbitrary _)⟩
    have hlt2 : compAfterDelete G S < 2 := by
      by_contra hge2; push Not at hge2
      have h := htough S (by unfold IsSeparatingSet; omega)
      have h2 : (2 : ℚ) ≤ (compAfterDelete G S : ℚ) := by exact_mod_cast hge2
      have hS2 : (S.card : ℚ) ≤ 2 := by exact_mod_cast (show S.card ≤ 2 by omega)
      nlinarith
    exact connected_of_numComponents_eq_one (by unfold compAfterDelete at hpos hlt2; omega)
  have hdeg : ∀ v : V, 3 ≤ G.degree v := h3conn.min_degree
  have hex4 : ∃ I : Finset V, IsIndepFinset G I ∧ 4 ≤ I.card := by
    by_contra hall; push Not at hall
    exact hnh (chvatal_erdos_hamiltonian G 3 (by omega) h3conn fun I hI => by have := hall I hI; omega)
  have hupper : ∀ I : Finset V, IsIndepFinset G I → 2 * I.card < Fintype.card V := by
    intro I hI
    by_cases h2 : 2 ≤ I.card
    · have h := htough.le_of_indepFinset hI h2
      have hIq : (I.card : ℚ) < ((Fintype.card V - I.card : ℕ) : ℚ) := by
        have hpos : (0 : ℚ) < (I.card : ℚ) := by exact_mod_cast (show 0 < I.card by omega)
        nlinarith
      have hnat : I.card < Fintype.card V - I.card := by exact_mod_cast hIq
      omega
    · omega
  have henv := chvatal_erdos_nonham_toughness_bound_uncond (by omega) hnh htough
  have hce11 : chvatalErdosEnvelope 11 = 3 / 2 := by
    norm_num [chvatalErdosEnvelope, ceTerm, List.range_succ]
  refine ⟨h3conn, hdeg, hex4, hupper, henv, fun h1011 => ?_⟩
  rcases h1011 with h10 | h11
  · rw [h10, chvatal_erdos_envelope_values_3_to_10.2.2.2.2.2.2.2] at henv; exact henv
  · rw [h11, hce11] at henv; exact henv

/-- **Headline Max-Lean Summary for Theorem `thm:census` (`paper_small_order_census_maxlean`)**:
Collects every unconditional pure-kernel Lean 4 theorem proved for the small-order census:
1. Unconditional exact upper bounds for **7 of 9 orders (`n = 3, 4, 5, 6, 7, 8, 9`)** (`1/2, 1/2, 2/3, 2/3, 1, 1, 1`);
2. Exact non-Hamiltonian witnesses attaining the exact value for **ALL 9 orders `n = 3..11`**
   (`P_3`, `P_4`, `K_{2, 3}`, `W_6`, `sp1Family 0..4` / ALL `n ≥ 7`, and `petersenGraph` at `n = 10` with `τ = 4/3`);
3. Unconditional `n = 10, 11` structural reduction (`κ ≥ 3`, `δ ≥ 3`, `4 ≤ α ≤ (n - 1) / 2`, `τ ≤ 3/2`).
The ONLY genuinely irreducible remainder of `thm:census` is the exhaustive `geng` non-existence
check of `τ > 1` non-Hamiltonian graphs (other than Petersen) at `n = 10` (`11.7M` graphs) and
`n = 11` (`577M` graphs). -/
theorem paper_small_order_census_maxlean :
    -- (1) Unconditional exact upper bounds for n = 3..9:
    (∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℚ},
      ¬G.IsHamiltonian → IsTough G t →
      (Fintype.card V = 3 → t ≤ 1 / 2) ∧
      (Fintype.card V = 4 → t ≤ 1 / 2) ∧
      (Fintype.card V = 5 → t ≤ 2 / 3) ∧
      (Fintype.card V = 6 → t ≤ 2 / 3) ∧
      (Fintype.card V = 7 → t ≤ 1) ∧
      (Fintype.card V = 8 → t ≤ 1) ∧
      (Fintype.card V = 9 → t ≤ 1)) ∧
    -- (2) Exact non-Hamiltonian witnesses for ALL n = 3..11 (and all n ≥ 7):
    (¬path3Graph.IsHamiltonian ∧ IsTough path3Graph (1 / 2) ∧ ∀ t, IsTough path3Graph t → t ≤ 1 / 2) ∧
    (¬path4Graph.IsHamiltonian ∧ IsTough path4Graph (1 / 2) ∧ ∀ t, IsTough path4Graph t → t ≤ 1 / 2) ∧
    (¬k23Graph.IsHamiltonian ∧ IsTough k23Graph (2 / 3) ∧ ∀ t, IsTough k23Graph t → t ≤ 2 / 3) ∧
    (¬w6Graph.IsHamiltonian ∧ IsTough w6Graph (2 / 3) ∧ ∀ t, IsTough w6Graph t → t ≤ 2 / 3) ∧
    (∀ m : ℕ, Fintype.card (Sp1Vert m) = 7 + m ∧ ¬(sp1Family m).IsHamiltonian ∧
      IsTough (sp1Family m) 1 ∧ ∀ t, IsTough (sp1Family m) t → t ≤ 1) ∧
    (¬petersenGraph.IsHamiltonian ∧ IsTough petersenGraph (4 / 3) ∧
      ∀ t, IsTough petersenGraph t → t ≤ 4 / 3) ∧
    -- (3) Unconditional structural reduction for n = 10, 11:
    (∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℚ},
      (Fintype.card V = 10 ∨ Fintype.card V = 11) → ¬G.IsHamiltonian → IsTough G t → 1 < t →
      IsKConnected G 3 ∧ (∀ v : V, 3 ≤ G.degree v) ∧
      (∃ I : Finset V, IsIndepFinset G I ∧ 4 ≤ I.card) ∧
      (∀ I : Finset V, IsIndepFinset G I → 2 * I.card < Fintype.card V) ∧ t ≤ 3 / 2) := by
  refine ⟨fun hnh ht => nonham_toughness_le_exact_3_to_9 hnh ht,
    path3Graph_witness, path4Graph_witness, k23Graph_witness, w6Graph_witness,
    sp1Family_witness, ⟨paper_petersen.1, paper_petersen.2.1, paper_petersen.2.2.1⟩, ?_⟩
  intro V _ _ G _ t h1011 hnh ht ht1
  have h10 : 10 ≤ Fintype.card V := by omega
  have hr := nonham_toughness_gt_one_reduction h10 hnh ht ht1
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.2 h1011⟩

end SmallOrderWitnesses

end ChvatalToughness
