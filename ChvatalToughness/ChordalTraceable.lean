/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import ChvatalToughness.ChordalLeafage

import Mathlib.Tactic

/-!
# Traceable Chordal Graphs of Bounded Leafage (`thm:trace`)

Formalizes **Theorem `thm:trace`** of Draft 1 (`hughes-chvatal-toughness-draft1.tex`, §3.3)
end-to-end from first principles in pure-kernel Lean 4, parameterized **only** by the atomic
external citation `HuangTheorem1_1` (`arXiv:2608.10193v2`, Theorem 1.1):

- `HasHamiltonianPath G`: `∃ u v : V, HasHamiltonianPathBetween G u v`.
- `exists_leaf_path_branch_bound`: Unconditional off-path branch-vertex bound `eq:off`:
  on any finite tree `T` with `|V(T)| ≥ 2`, there exist distinct leaves `s₁, s₂` and path `P`
  between them containing `d` branch vertices such that
  `b ≤ d ∨ 2 * (b - d + 2) ≤ L ∨ b - d + 7 ≤ L`.
- `path_discharging_ineq`: Unconditional path-discharging bound
  `2 |B_off| + |B_on| + |F_gray| + 4 ≤ 4 r + s_off` and `s_off ≤ b - d`.
- `contract_gray_on_path` and `path_sdr_gives_hamPath`: Contraction of gray edges on `P`
  producing a `TreeHypergraphSystem` on the contracted tree `T'`, and conversion of any
  `q^P`-SDR into a Hamilton path of `G` via `exists_tree_path_doubleBranch_walk` and
  `splice_blocks_into_hamPath`.
- `paper_trace`: Every nonempty (`n ≥ 1`) `4`-tough chordal graph with a tree representation of
  `≤ 11` leaves has a Hamilton path; for `L ≥ 12`, every nonempty (`n ≥ 1`) chordal graph with an
  `L`-leaf tree representation and toughness `> 5 - 7 / (L - 5)` has a Hamilton path.
-/

@[expose] public section

namespace ChvatalToughness

open Finset

/-! ## Section 1: `HasHamiltonianPath` and Complete Graphs -/

section HamPathBasic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G` is traceable (admits a Hamilton path between some pair of vertices, possibly equal when
`|V| = 1`). -/
def HasHamiltonianPath (G : SimpleGraph V) : Prop :=
  ∃ u v : V, HasHamiltonianPathBetween G u v

/-- Every complete graph on `≥ 1` vertices has a Hamilton path. -/
theorem hasHamiltonianPath_of_complete {G : SimpleGraph V}
    (hcard : 1 ≤ Fintype.card V) (hcomp : ∀ x y : V, x ≠ y → G.Adj x y) :
    HasHamiltonianPath G := by
  by_cases h1 : Fintype.card V = 1
  · obtain ⟨u⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨u, u, SimpleGraph.Walk.nil, fun x => ?_⟩
    rw [hsub.elim x u]; simp
  · have h2 : 2 ≤ Fintype.card V := by omega
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := hnt
    exact ⟨u, v, isHamiltonConnected_of_complete hcomp u v huv⟩

end HamPathBasic

/-! ## Section 2: Off-Path Branch-Vertex Bound (`eq:off`) -/

section OffPathBranchBound

variable {W : Type*} [Fintype W] [DecidableEq W]

private theorem walk_support_take_drop {T : SimpleGraph W} {a b x : W} (p : T.Walk a b)
    (hx : x ∈ p.support) :
    p.support = (p.takeUntil x hx).support ++ (p.dropUntil x hx).support.tail :=
  (congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec p hx)).symm.trans
    (SimpleGraph.Walk.support_append _ _)

private theorem walk_append_snd {T : SimpleGraph W} {a b c : W} (p : T.Walk a b) (q : T.Walk b c)
    (hp : ¬p.Nil) : (p.append q).snd = p.snd := by
  cases p with
  | nil => exact (hp .nil).elim
  | cons _ _ => simp

private theorem walk_takeUntil_snd {T : SimpleGraph W} {a b x : W} (q : T.Walk a b)
    (hx : x ∈ q.support) (hxa : x ≠ a) : (q.takeUntil x hx).snd = q.snd := by
  have hne : ¬(q.takeUntil x hx).Nil := SimpleGraph.Walk.not_nil_of_ne hxa.symm
  have h := walk_append_snd (q.takeUntil x hx) (q.dropUntil x hx) hne
  rw [SimpleGraph.Walk.take_spec q hx] at h
  exact h.symm

private theorem walk_end_mem_support_tail {T : SimpleGraph W} {a b : W} (q : T.Walk a b)
    (hne : ¬q.Nil) : b ∈ q.support.tail := by
  cases q with
  | nil => exact (hne .nil).elim
  | cons _ _ => simp [SimpleGraph.Walk.end_mem_support]

private theorem walk_mem_support_tail_of_ne {T : SimpleGraph W} {a b x : W} (q : T.Walk a b)
    (hx : x ∈ q.support) (hxa : x ≠ a) : x ∈ q.support.tail := by
  cases q with
  | nil => simp at hx; exact (hxa hx).elim
  | cons _ _ =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    exact hx.resolve_left hxa

private theorem walk_exists_cons {T : SimpleGraph W} {a b : W} (q : T.Walk a b) (hne : ¬q.Nil) :
    ∃ (w : W) (h : T.Adj a w) (r : T.Walk w b), q = .cons h r := by
  cases q with
  | nil => exact (hne .nil).elim
  | cons h r => exact ⟨_, h, r, rfl⟩

private theorem walk_snd_edge_mem_edges {T : SimpleGraph W} {a b : W} (q : T.Walk a b)
    (hne : ¬q.Nil) : s(a, q.snd) ∈ q.edges := by
  cases q with
  | nil => exact (hne .nil).elim
  | cons _ _ => simp

private theorem walk_mem_support_of_mem_edges {T : SimpleGraph W} {a b v : W} {e : Sym2 W}
    (p : T.Walk a b) (he : e ∈ p.edges) (hv : v ∈ e) : v ∈ p.support := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact SimpleGraph.Walk.fst_mem_support_of_mem_edges p he
    · exact SimpleGraph.Walk.snd_mem_support_of_mem_edges p he

/-- In any finite tree `T`, given an edge `u - w`, there exists a leaf `ℓ` of `T` such that the
unique path from `u` to `ℓ` begins with the edge `u → w` (equivalently `u ∉ P(w, ℓ).support`). -/
theorem tree_exists_leaf_beyond_edge {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) {u w : W} (huw : T.Adj u w) :
    ∃ (ℓ : W) (Q : T.Walk w ℓ),
      T.degree ℓ = 1 ∧ Q.IsPath ∧ u ∉ Q.support := by
  classical
  -- Consider all vertices `x` whose unique path from `u` starts with `u → w` (equivalently `u ∉ P(w, x).support`).
  let pathW (x : W) : T.Walk w x := (hT.existsUnique_path w x).exists.choose
  have hpathW : ∀ x : W, (pathW x).IsPath := fun x => (hT.existsUnique_path w x).exists.choose_spec
  let S : Finset W := Finset.univ.filter (fun x : W => u ∉ (pathW x).support)
  have hwS : w ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
    have hnil : pathW w = .nil :=
      (hT.existsUnique_path w w).unique (hpathW w) SimpleGraph.Walk.IsPath.nil
    rw [hnil]; simp [T.ne_of_adj huw]
  obtain ⟨ℓ, hℓS, hℓmax⟩ := S.exists_max_image (fun x => (pathW x).length) ⟨w, hwS⟩
  have hu_not_ℓ : u ∉ (pathW ℓ).support := (Finset.mem_filter.mp hℓS).2
  refine ⟨ℓ, pathW ℓ, ?_, hpathW ℓ, hu_not_ℓ⟩
  -- Show `T.degree ℓ = 1`: `ℓ` has a unique neighbor, namely its predecessor on `u → w → ... → ℓ`!
  let Pfull : T.Walk u ℓ := SimpleGraph.Walk.cons huw (pathW ℓ)
  have hPfull : Pfull.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    exact List.nodup_cons.mpr ⟨hu_not_ℓ, (hpathW ℓ).support_nodup⟩
  have hne_uℓ : u ≠ ℓ := fun h => hu_not_ℓ (h ▸ SimpleGraph.Walk.end_mem_support (pathW ℓ))
  have hrev_ne : ¬Pfull.reverse.Nil := SimpleGraph.Walk.not_nil_of_ne hne_uℓ.symm
  let pred : W := Pfull.reverse.snd
  have hpred_adj : T.Adj ℓ pred := Pfull.reverse.adj_snd hrev_ne
  have hnb_eq : T.neighborFinset ℓ = {pred} := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    constructor
    · intro hℓy
      by_contra hne_pred
      -- If `y ≠ pred`, then `y ∉ Pfull.support`! (Otherwise `Pfull.dropUntil y` + edge `ℓ - y` would form a cycle, or rather `y` is adjacent to `ℓ` and on `Pfull` so `Pfull.dropUntil y` = single edge `y - ℓ`, forcing `y = pred`!)
      have hy_not : y ∉ Pfull.support := by
        intro hyP
        have hdrop : (Pfull.dropUntil y hyP).IsPath := hPfull.dropUntil hyP
        have hedge : (SimpleGraph.Walk.cons hℓy.symm .nil : T.Walk y ℓ).IsPath := by
          rw [SimpleGraph.Walk.isPath_def]; simp [T.ne_of_adj hℓy.symm]
        have heq := (hT.existsUnique_path y ℓ).unique hdrop hedge
        have hspec := SimpleGraph.Walk.take_spec Pfull hyP
        have hrev_eq : Pfull.reverse =
            (SimpleGraph.Walk.cons hℓy.symm .nil).reverse.append (Pfull.takeUntil y hyP).reverse := by
          rw [← heq, ← SimpleGraph.Walk.reverse_append, hspec]
        have hsnd : Pfull.reverse.snd = y := by
          rw [hrev_eq]; simp
        exact hne_pred hsnd.symm
      -- Then `(pathW ℓ).concat hℓy` is a path from `w` to `y` avoiding `u` of strictly larger length!
      have hy_notW : y ∉ (pathW ℓ).support := fun h => hy_not (List.mem_cons_of_mem u h)
      have hconcat : ((pathW ℓ).concat hℓy).IsPath := (hpathW ℓ).concat hy_notW hℓy
      have hpath_y : pathW y = (pathW ℓ).concat hℓy :=
        (hT.existsUnique_path w y).unique (hpathW y) hconcat
      have hyS : y ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
        rw [hpath_y, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
        rintro (h | h)
        · exact hu_not_ℓ h
        · exact hy_not (h ▸ SimpleGraph.Walk.start_mem_support Pfull)
      have hle := hℓmax y hyS
      rw [hpath_y, SimpleGraph.Walk.length_concat] at hle
      omega
    · rintro rfl; exact hpred_adj
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_eq, Finset.card_singleton]

/-- Helper: concatenate two internally disjoint paths `P : T.Walk a b` and `Q : T.Walk b c`
(`∀ x ∈ P.support, x ∈ Q.support → x = b`) into a path `P.append Q`. -/
theorem walk_append_isPath_of_inter_eq_mid {T : SimpleGraph W} {a b c : W}
    {P : T.Walk a b} {Q : T.Walk b c} (hP : P.IsPath) (hQ : Q.IsPath)
    (hinter : ∀ x : W, x ∈ P.support → x ∈ Q.support → x = b) :
    (P.append Q).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
  refine ⟨hP.support_nodup, hQ.support_nodup.tail, fun x hxP y hyQ hxy => ?_⟩
  subst hxy
  have hxQ : x ∈ Q.support := List.mem_of_mem_tail hyQ
  have hxb : x = b := hinter x hxP hxQ
  subst hxb
  cases Q with
  | nil => simp at hyQ
  | cons _ q =>
    have hnd := hQ.support_nodup
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 hyQ

/-- In a tree `T`, if `P : T.Walk a b` and `Q : T.Walk b c` are paths whose first steps out of `b`
go to distinct vertices (or one is nil), then `P.append Q` is a path! -/
theorem tree_append_isPath_of_first_step_ne {T : SimpleGraph W} (hT : T.IsTree)
    {a b c : W} {P : T.Walk a b} {Q : T.Walk b c} (hP : P.IsPath) (hQ : Q.IsPath)
    (hstep : ¬P.reverse.Nil → ¬Q.Nil → P.reverse.snd ≠ Q.snd) :
    (P.append Q).IsPath := by
  refine walk_append_isPath_of_inter_eq_mid hP hQ fun x hxP hxQ => ?_
  by_contra hxb
  have hxPr : x ∈ P.reverse.support := by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
  have h1 : (P.reverse.takeUntil x hxPr).IsPath := hP.reverse.takeUntil hxPr
  have h2 : (Q.takeUntil x hxQ).IsPath := hQ.takeUntil hxQ
  have heq := (hT.existsUnique_path b x).unique h1 h2
  have hPne : ¬P.reverse.Nil := by
    intro h; rw [SimpleGraph.Walk.nil_iff_support_eq] at h
    rw [h, List.mem_singleton] at hxPr; exact hxb hxPr
  have hQne : ¬Q.Nil := by
    intro h; rw [SimpleGraph.Walk.nil_iff_support_eq] at h
    rw [h, List.mem_singleton] at hxQ; exact hxb hxQ
  have hsnd1 : (P.reverse.takeUntil x hxPr).snd = P.reverse.snd := walk_takeUntil_snd P.reverse hxPr hxb
  have hsnd2 : (Q.takeUntil x hxQ).snd = Q.snd := walk_takeUntil_snd Q hxQ hxb
  apply hstep hPne hQne
  rw [← hsnd1, ← hsnd2, heq]

/-- Extend any path `Q` between two branch vertices `a, b` (possibly `a = b`) to a path between
two distinct leaves `s₁, s₂` whose support contains `Q.support`. -/
theorem tree_extend_branch_path_to_leaves {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) {a b : W} {Q : T.Walk a b} (hQ : Q.IsPath)
    (ha : 3 ≤ T.degree a) (hb : 3 ≤ T.degree b) :
    ∃ (s₁ s₂ : W) (P : T.Walk s₁ s₂),
      T.degree s₁ = 1 ∧ T.degree s₂ = 1 ∧ s₁ ≠ s₂ ∧ P.IsPath ∧
      ∀ x ∈ Q.support, x ∈ P.support := by
  classical
  by_cases hab : a = b
  · subst hab
    have hQnil : Q = .nil := (hT.existsUnique_path a a).unique hQ SimpleGraph.Walk.IsPath.nil
    have h2lt : 1 < (T.neighborFinset a).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp h2lt
    have haw1 : T.Adj a w₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp hw₁
    have haw2 : T.Adj a w₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp hw₂
    obtain ⟨s₁, P₁, hs₁, hP₁, ha_not1⟩ := tree_exists_leaf_beyond_edge hT haw1
    obtain ⟨s₂, P₂, hs₂, hP₂, ha_not2⟩ := tree_exists_leaf_beyond_edge hT haw2
    let L₁ : T.Walk a s₁ := SimpleGraph.Walk.cons haw1 P₁
    let L₂ : T.Walk a s₂ := SimpleGraph.Walk.cons haw2 P₂
    have hL₁ : L₁.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]; exact List.nodup_cons.mpr ⟨ha_not1, hP₁.support_nodup⟩
    have hL₂ : L₂.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]; exact List.nodup_cons.mpr ⟨ha_not2, hP₂.support_nodup⟩
    have hfull : (L₁.reverse.append L₂).IsPath := by
      refine tree_append_isPath_of_first_step_ne hT hL₁.reverse hL₂ fun _ _ => ?_
      simpa [L₁, L₂] using hw12
    have hs12 : s₁ ≠ s₂ := by
      intro heq
      have hnd := hfull.support_nodup
      have hlen : 1 < (L₁.reverse.append L₂).support.length := by
        have h1 : L₁.length = P₁.length + 1 := rfl
        have h2 : L₂.length = P₂.length + 1 := rfl
        rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_append,
          SimpleGraph.Walk.length_reverse, h1, h2]
        omega
      have h0 : (L₁.reverse.append L₂).support.head (by simp) = s₁ := by simp
      have hl : (L₁.reverse.append L₂).support.getLast (by simp) = s₂ := by simp
      have h0' : (L₁.reverse.append L₂).support[0]'(by omega) = s₁ := by
        rw [← List.head_eq_getElem_zero]; exact h0
      have hl' : (L₁.reverse.append L₂).support[(L₁.reverse.append L₂).support.length - 1]'(by omega) = s₂ := by
        rw [← List.getLast_eq_getElem]; exact hl
      have := nodup_getElem_eq hnd (by omega) (by omega) (h0'.trans (heq.trans hl'.symm))
      omega
    refine ⟨s₁, s₂, L₁.reverse.append L₂, hs₁, hs₂, hs12, hfull, fun x hx => ?_⟩
    rw [hQnil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx
    rw [SimpleGraph.Walk.support_append]
    exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
  · -- `a ≠ b`: pick neighbor `w₁` of `a` ≠ `Q.snd`, neighbor `w₂` of `b` ≠ `Q.reverse.snd`.
    have hQne : ¬Q.Nil := SimpleGraph.Walk.not_nil_of_ne hab
    have hQrne : ¬Q.reverse.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm hab)
    have hex1 : ((T.neighborFinset a).erase Q.snd).Nonempty := by
      have hcard : (T.neighborFinset a).card = T.degree a := SimpleGraph.card_neighborFinset_eq_degree T a
      have hmem : Q.snd ∈ T.neighborFinset a := (SimpleGraph.mem_neighborFinset _ _ _).mpr (Q.adj_snd hQne)
      rw [Finset.nonempty_iff_ne_empty]
      intro h; have := congrArg Finset.card h; rw [Finset.card_erase_of_mem hmem, Finset.card_empty, hcard] at this; omega
    have hex2 : ((T.neighborFinset b).erase Q.reverse.snd).Nonempty := by
      have hcard : (T.neighborFinset b).card = T.degree b := SimpleGraph.card_neighborFinset_eq_degree T b
      have hmem : Q.reverse.snd ∈ T.neighborFinset b :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (Q.reverse.adj_snd hQrne)
      rw [Finset.nonempty_iff_ne_empty]
      intro h; have := congrArg Finset.card h; rw [Finset.card_erase_of_mem hmem, Finset.card_empty, hcard] at this; omega
    obtain ⟨w₁, hw₁⟩ := hex1
    obtain ⟨w₂, hw₂⟩ := hex2
    have hw1_ne : w₁ ≠ Q.snd := (Finset.mem_erase.mp hw₁).1
    have haw1 : T.Adj a w₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hw₁).2
    have hw2_ne : w₂ ≠ Q.reverse.snd := (Finset.mem_erase.mp hw₂).1
    have hbw2 : T.Adj b w₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hw₂).2
    obtain ⟨s₁, P₁, hs₁, hP₁, ha_not1⟩ := tree_exists_leaf_beyond_edge hT haw1
    obtain ⟨s₂, P₂, hs₂, hP₂, hb_not2⟩ := tree_exists_leaf_beyond_edge hT hbw2
    let L₁ : T.Walk a s₁ := SimpleGraph.Walk.cons haw1 P₁
    let L₂ : T.Walk b s₂ := SimpleGraph.Walk.cons hbw2 P₂
    have hL₁ : L₁.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]; exact List.nodup_cons.mpr ⟨ha_not1, hP₁.support_nodup⟩
    have hL₂ : L₂.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]; exact List.nodup_cons.mpr ⟨hb_not2, hP₂.support_nodup⟩
    have h1Q : (L₁.reverse.append Q).IsPath := by
      refine tree_append_isPath_of_first_step_ne hT hL₁.reverse hQ fun _ _ => ?_
      simpa [L₁] using hw1_ne
    have h1Q_rev_snd : (L₁.reverse.append Q).reverse.snd = Q.reverse.snd := by
      rw [SimpleGraph.Walk.reverse_append]
      exact walk_append_snd Q.reverse L₁.reverse.reverse hQrne
    have hfull : ((L₁.reverse.append Q).append L₂).IsPath := by
      refine tree_append_isPath_of_first_step_ne hT h1Q hL₂ fun _ _ => ?_
      rw [h1Q_rev_snd]; simpa [L₂] using hw2_ne.symm
    have hs12 : s₁ ≠ s₂ := by
      intro heq
      have hnd := hfull.support_nodup
      have hlen : 1 < ((L₁.reverse.append Q).append L₂).support.length := by
        have h1 : L₁.length = P₁.length + 1 := rfl
        have h2 : L₂.length = P₂.length + 1 := rfl
        rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_append,
          SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, h1, h2]
        omega
      have h0 : ((L₁.reverse.append Q).append L₂).support.head (by simp) = s₁ := by simp
      have hl : ((L₁.reverse.append Q).append L₂).support.getLast (by simp) = s₂ := by simp
      have h0' : ((L₁.reverse.append Q).append L₂).support[0]'(by omega) = s₁ := by
        rw [← List.head_eq_getElem_zero]; exact h0
      have hl' : ((L₁.reverse.append Q).append L₂).support[((L₁.reverse.append Q).append L₂).support.length - 1]'(by omega) = s₂ := by
        rw [← List.getLast_eq_getElem]; exact hl
      have := nodup_getElem_eq hnd (by omega) (by omega) (h0'.trans (heq.trans hl'.symm))
      omega
    refine ⟨s₁, s₂, (L₁.reverse.append Q).append L₂, hs₁, hs₂, hs12, hfull, fun x hx => ?_⟩
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_append]
    by_cases hxa : x = a
    · subst hxa
      exact List.mem_append_left _ (List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _))
    · have hxt : x ∈ Q.support.tail := by
        cases hq : Q with
        | nil => rw [hq, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; exact (hxa hx).elim
        | cons _ _ =>
          rw [hq, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | h
          · exact (hxa rfl).elim
          · simpa [hq] using h
      exact List.mem_append_left _ (List.mem_append_right _ hxt)

/-- **Off-path branch-vertex bound (`eq:off`, Draft 1 §3.3)**:
On any finite tree `T` on `|V(T)| ≥ 2` vertices, there exist distinct leaves `s₁, s₂` and a
path `P` from `s₁` to `s₂` containing `d` branch vertices such that
`branchCount T ≤ d ∨ 2 * (branchCount T - d + 2) ≤ leafCount T ∨ branchCount T - d + 7 ≤ leafCount T`. -/
theorem exists_leaf_path_branch_bound {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W) :
    ∃ (s₁ s₂ : W) (P : T.Walk s₁ s₂),
      T.degree s₁ = 1 ∧ T.degree s₂ = 1 ∧ s₁ ≠ s₂ ∧ P.IsPath ∧
      let d := (Finset.univ.filter (fun w : W => 3 ≤ T.degree w ∧ w ∈ P.support)).card
      branchCount T ≤ d ∨
      2 * (branchCount T - d + 2) ≤ leafCount T ∨
      branchCount T - d + 7 ≤ leafCount T := by
  classical
  let pathOf (a b : W) : T.Walk a b := (hT.existsUnique_path a b).exists.choose
  have hpathOf : ∀ a b : W, (pathOf a b).IsPath := fun a b =>
    (hT.existsUnique_path a b).exists.choose_spec
  let bOn (a b : W) : Finset W := Finset.univ.filter (fun w : W => 3 ≤ T.degree w ∧ w ∈ (pathOf a b).support)
  let leafPairs : Finset (W × W) :=
    Finset.univ.filter (fun p : W × W => T.degree p.1 = 1 ∧ T.degree p.2 = 1 ∧ p.1 ≠ p.2)
  have hlp_ne : leafPairs.Nonempty := by
    obtain ⟨z₁, z₂, hne, hz1, hz2⟩ := exists_two_leaves_of_isTree hT hcard
    exact ⟨(z₁, z₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1, hz2, hne⟩⟩
  obtain ⟨⟨s₁, s₂⟩, hlp_mem, hlp_max⟩ := leafPairs.exists_max_image (fun p => (bOn p.1 p.2).card) hlp_ne
  rcases (Finset.mem_filter.mp hlp_mem).2 with ⟨hs₁, hs₂, hs12⟩
  let P := pathOf s₁ s₂
  have hP : P.IsPath := hpathOf s₁ s₂
  let d := (bOn s₁ s₂).card
  -- Key maximality property: NO path between two branch vertices contains strictly more than `d` branch vertices!
  have hmax_branch_path : ∀ (a b : W) (Q : T.Walk a b),
      Q.IsPath → 3 ≤ T.degree a → 3 ≤ T.degree b →
      (Finset.univ.filter (fun w : W => 3 ≤ T.degree w ∧ w ∈ Q.support)).card ≤ d := by
    intro a b Q hQ ha hb
    obtain ⟨t₁, t₂, R, ht₁, ht₂, ht12, hR, hQsub⟩ := tree_extend_branch_path_to_leaves hT hQ ha hb
    have hReq : R = pathOf t₁ t₂ := (hT.existsUnique_path t₁ t₂).unique hR (hpathOf t₁ t₂)
    have hsub : Finset.univ.filter (fun w : W => 3 ≤ T.degree w ∧ w ∈ Q.support) ⊆ bOn t₁ t₂ := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨hd, hmem⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, hReq ▸ hQsub w hmem⟩
    have hpair : (t₁, t₂) ∈ leafPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₁, ht₂, ht12⟩
    exact (Finset.card_le_card hsub).trans (hlp_max (t₁, t₂) hpair)
  refine ⟨s₁, s₂, P, hs₁, hs₂, hs12, hP, ?_⟩
  change branchCount T ≤ d ∨ 2 * (branchCount T - d + 2) ≤ leafCount T ∨ branchCount T - d + 7 ≤ leafCount T
  -- Case `branchCount T ≤ d`: first disjunct!
  by_cases hbd : branchCount T ≤ d
  · exact Or.inl hbd
  -- Case `d ≥ 5` (with `d < branchCount T`): immediate from `branchCount T + 2 ≤ leafCount T`!
  by_cases hd5 : 5 ≤ d
  · right; right
    have hbl := tree_branchCount_add_two_le_leafCount hT hcard
    omega
  -- Otherwise `d < branchCount T` and `d ≤ 4`.
  let BV : Finset W := Finset.univ.filter (fun w : W => 3 ≤ T.degree w)
  have hBV_card : BV.card = branchCount T := rfl
  -- Case `d = 0`: impossible since `branchCount T > 0` gives a branch vertex `v` with path `.nil` having 1 branch vertex!
  by_cases hd0 : d = 0
  · exfalso
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < BV.card)
    have hv3 : 3 ≤ T.degree v := (Finset.mem_filter.mp hv).2
    have h1 := hmax_branch_path v v SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil hv3 hv3
    have hpos : 0 < (Finset.univ.filter (fun w : W => 3 ≤ T.degree w ∧ w ∈ (SimpleGraph.Walk.nil : T.Walk v v).support)).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv3, by simp⟩⟩
    omega
  -- Case `d = 1`: impossible since `branchCount T ≥ 2` gives two branch vertices `a ≠ b` whose path contains both!
  by_cases hd1 : d = 1
  · exfalso
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < BV.card)
    have ha3 := (Finset.mem_filter.mp ha).2
    have hb3 := (Finset.mem_filter.mp hb).2
    have hle := hmax_branch_path a b (pathOf a b) (hpathOf a b) ha3 hb3
    have hsub : ({a, b} : Finset W) ⊆ Finset.univ.filter (fun w : W => 3 ≤ T.degree w ∧ w ∈ (pathOf a b).support) := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha3, SimpleGraph.Walk.start_mem_support _⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb3, SimpleGraph.Walk.end_mem_support _⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair hab] at h2
    omega
  -- Case `d = 2`: impossible since `branchCount T ≥ 3` gives 3 branch vertices `v₁, v₂, v₃`, and projecting `v₃` onto `pathOf v₁ v₂` yields a 3-branch path!
  by_cases hd2 : d = 2
  · exfalso
    obtain ⟨v₁, hv₁, v₂, hv₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < BV.card)
    have hrest : (BV \ {v₁, v₂}).Nonempty := by
      have hcard_s : (BV \ {v₁, v₂}).card ≥ BV.card - ({v₁, v₂} : Finset W).card :=
        Finset.le_card_sdiff _ _
      rw [Finset.card_pair h12] at hcard_s
      exact Finset.card_pos.mp (by omega)
    obtain ⟨v₃, hv₃_diff⟩ := hrest
    have hv₃ := (Finset.mem_sdiff.mp hv₃_diff).1
    have hv3_ne : v₃ ≠ v₁ ∧ v₃ ≠ v₂ := by
      have := (Finset.mem_sdiff.mp hv₃_diff).2
      simpa using this
    have hv1_3 := (Finset.mem_filter.mp hv₁).2
    have hv2_3 := (Finset.mem_filter.mp hv₂).2
    have hv3_3 := (Finset.mem_filter.mp hv₃).2
    let Q₁₂ := pathOf v₁ v₂
    have hQ₁₂ := hpathOf v₁ v₂
    have hv3_notQ : v₃ ∉ Q₁₂.support := by
      intro hm
      have hsub : ({v₁, v₂, v₃} : Finset W) ⊆
          Finset.univ.filter (fun w : W => 3 ≤ T.degree w ∧ w ∈ Q₁₂.support) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1_3, SimpleGraph.Walk.start_mem_support _⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2_3, SimpleGraph.Walk.end_mem_support _⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv3_3, hm⟩
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [h12, hv3_ne.1.symm]), Finset.card_pair hv3_ne.2.symm] at h3
      have := hmax_branch_path v₁ v₂ Q₁₂ hQ₁₂ hv1_3 hv2_3
      omega
    -- Take the first vertex `m` of `pathOf v₃ v₁` lying in `Q₁₂.support`!
    let Q₃₁ := pathOf v₃ v₁
    have hQ₃₁ := hpathOf v₃ v₁
    have hex_hit : ∃ i : Fin Q₃₁.support.length, Q₃₁.support[i] ∈ Q₁₂.support := by
      have hlen : 0 < Q₃₁.support.length := by simp
      refine ⟨⟨Q₃₁.support.length - 1, by omega⟩, ?_⟩
      change Q₃₁.support[Q₃₁.support.length - 1]'(by omega) ∈ Q₁₂.support
      rw [← List.getLast_eq_getElem (by simp), SimpleGraph.Walk.getLast_support]
      exact SimpleGraph.Walk.start_mem_support Q₁₂
    let idx := Nat.find (show ∃ n : ℕ, ∃ hn : n < Q₃₁.support.length, Q₃₁.support[n] ∈ Q₁₂.support from
      let ⟨i, hi⟩ := hex_hit; ⟨i.val, i.isLt, hi⟩)
    obtain ⟨hidx_lt, hmQ₁₂⟩ := Nat.find_spec (show ∃ n : ℕ, ∃ hn : n < Q₃₁.support.length, Q₃₁.support[n] ∈ Q₁₂.support from
      let ⟨i, hi⟩ := hex_hit; ⟨i.val, i.isLt, hi⟩)
    let m : W := Q₃₁.support[idx]
    have hmQ₃₁ : m ∈ Q₃₁.support := List.getElem_mem _
    have hm_ne_v3 : m ≠ v₃ := fun h => hv3_notQ (h ▸ hmQ₁₂)
    -- Every vertex of `(Q₃₁.takeUntil m hmQ₃₁).support` other than `m` is NOT in `Q₁₂.support`!
    have hfirst_m : ∀ x ∈ (Q₃₁.takeUntil m hmQ₃₁).support, x ∈ Q₁₂.support → x = m := by
      intro x hx1 hx2
      have hsupp : Q₃₁.support = (Q₃₁.takeUntil m hmQ₃₁).support ++ (Q₃₁.dropUntil m hmQ₃₁).support.tail :=
        walk_support_take_drop Q₃₁ hmQ₃₁
      obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx1
      have hlt_len : k < Q₃₁.support.length := by rw [hsupp, List.length_append]; omega
      have hget : Q₃₁.support[k] = x := by
        have hlt_app : k < ((Q₃₁.takeUntil m hmQ₃₁).support ++ (Q₃₁.dropUntil m hmQ₃₁).support.tail).length := by
          rw [List.length_append]; omega
        have h1 : ((Q₃₁.takeUntil m hmQ₃₁).support ++ (Q₃₁.dropUntil m hmQ₃₁).support.tail)[k]'hlt_app =
            (Q₃₁.takeUntil m hmQ₃₁).support[k]'hk := List.getElem_append_left hk
        simpa [hsupp, hkx] using h1
      have hidx_le : idx ≤ k := Nat.find_min' _ ⟨hlt_len, hget.symm ▸ hx2⟩
      have hm_pos : (Q₃₁.takeUntil m hmQ₃₁).support.length - 1 = idx := by
        have hpos_t : 0 < (Q₃₁.takeUntil m hmQ₃₁).support.length := by simp
        have hlast_m : (Q₃₁.takeUntil m hmQ₃₁).support[(Q₃₁.takeUntil m hmQ₃₁).support.length - 1]'(by omega) = m := by
          rw [← List.getLast_eq_getElem (by simp), SimpleGraph.Walk.getLast_support]
        have hlt_last : (Q₃₁.takeUntil m hmQ₃₁).support.length - 1 < Q₃₁.support.length := by
          rw [hsupp, List.length_append]; omega
        have hget_last : Q₃₁.support[(Q₃₁.takeUntil m hmQ₃₁).support.length - 1] = m := by
          have hlt_app : (Q₃₁.takeUntil m hmQ₃₁).support.length - 1 <
              ((Q₃₁.takeUntil m hmQ₃₁).support ++ (Q₃₁.dropUntil m hmQ₃₁).support.tail).length := by
            rw [List.length_append]; omega
          have h1 : ((Q₃₁.takeUntil m hmQ₃₁).support ++ (Q₃₁.dropUntil m hmQ₃₁).support.tail)[
              (Q₃₁.takeUntil m hmQ₃₁).support.length - 1]'hlt_app =
              (Q₃₁.takeUntil m hmQ₃₁).support[(Q₃₁.takeUntil m hmQ₃₁).support.length - 1]'(by omega) :=
            List.getElem_append_left (by omega)
          simpa [hsupp, hlast_m] using h1
        have hnd := hQ₃₁.support_nodup
        exact nodup_getElem_eq hnd hlt_last hidx_lt hget_last
      have hk_eq : k = idx := by omega
      have hidx_eq : Q₃₁.support[k]'hlt_len = m := by subst hk_eq; rfl
      exact hget.symm.trans hidx_eq
    by_cases hm1 : m = v₁
    · -- `Q₃₁.takeUntil m ++ Q₁₂.copy hm1.symm rfl` is a path from `v₃` to `v₂` containing `{v₃, v₁, v₂}`!
      let Q₁₂' : T.Walk m v₂ := Q₁₂.copy hm1.symm rfl
      have hQ₁₂' : Q₁₂'.IsPath := (SimpleGraph.Walk.isPath_def _).mpr (by
        rw [SimpleGraph.Walk.support_copy]; exact hQ₁₂.support_nodup)
      have hpath : ((Q₃₁.takeUntil m hmQ₃₁).append Q₁₂').IsPath :=
        walk_append_isPath_of_inter_eq_mid (hQ₃₁.takeUntil hmQ₃₁) hQ₁₂'
          (fun x hx1 hx2 => hfirst_m x hx1 (by rwa [SimpleGraph.Walk.support_copy] at hx2))
      have hsub : ({v₁, v₂, v₃} : Finset W) ⊆ Finset.univ.filter (fun w : W =>
          3 ≤ T.degree w ∧ w ∈ ((Q₃₁.takeUntil m hmQ₃₁).append Q₁₂').support) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rcases hw with rfl | rfl | rfl <;> assumption
        · rw [SimpleGraph.Walk.support_append]
          rcases hw with rfl | rfl | rfl
          · exact List.mem_append_left _
              (Eq.subst (motive := fun x => x ∈ (Q₃₁.takeUntil m hmQ₃₁).support) hm1
                (SimpleGraph.Walk.end_mem_support _))
          · exact List.mem_append_right _ (walk_end_mem_support_tail Q₁₂' (SimpleGraph.Walk.not_nil_of_ne (hm1.trans_ne h12)))
          · exact List.mem_append_left _ (SimpleGraph.Walk.start_mem_support _)
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [h12, hv3_ne.1.symm]), Finset.card_pair hv3_ne.2.symm] at h3
      have := hmax_branch_path v₃ v₂ _ hpath hv3_3 hv2_3
      omega
    · by_cases hm2 : m = v₂
      · -- `Q₁₂.copy rfl hm2.symm ++ (Q₃₁.takeUntil m).reverse` is a path from `v₁` to `v₃` containing `{v₁, v₂, v₃}`!
        let Q₁₂' : T.Walk v₁ m := Q₁₂.copy rfl hm2.symm
        have hQ₁₂' : Q₁₂'.IsPath := (SimpleGraph.Walk.isPath_def _).mpr (by
          rw [SimpleGraph.Walk.support_copy]; exact hQ₁₂.support_nodup)
        have hpath : (Q₁₂'.append (Q₃₁.takeUntil m hmQ₃₁).reverse).IsPath :=
          walk_append_isPath_of_inter_eq_mid hQ₁₂' (hQ₃₁.takeUntil hmQ₃₁).reverse
            (fun x hx1 hx2 => by
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx2
              rw [SimpleGraph.Walk.support_copy] at hx1
              exact hfirst_m x hx2 hx1)
        have hsub : ({v₁, v₂, v₃} : Finset W) ⊆ Finset.univ.filter (fun w : W =>
            3 ≤ T.degree w ∧ w ∈ (Q₁₂'.append (Q₃₁.takeUntil m hmQ₃₁).reverse).support) := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · rcases hw with rfl | rfl | rfl <;> assumption
          · rw [SimpleGraph.Walk.support_append]
            rcases hw with rfl | rfl | rfl
            · exact List.mem_append_left _ (SimpleGraph.Walk.start_mem_support Q₁₂')
            · exact List.mem_append_left _
                (Eq.subst (motive := fun x => x ∈ Q₁₂'.support) hm2
                  (SimpleGraph.Walk.end_mem_support Q₁₂'))
            · exact List.mem_append_right _ (walk_end_mem_support_tail _ (SimpleGraph.Walk.not_nil_of_ne hm_ne_v3))
        have h3 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [h12, hv3_ne.1.symm]), Finset.card_pair hv3_ne.2.symm] at h3
        have := hmax_branch_path v₁ v₃ _ hpath hv1_3 hv3_3
        omega
      · -- `m ∉ {v₁, v₂}`: then `m` has 3 distinct neighbors (`Q₁₂` pred, `Q₁₂` succ, and `Q₃₁` pred), so `deg(m) ≥ 3`, giving 3 branch vertices `{v₁, m, v₂}` on `Q₁₂`!
        have h1ne : ¬(Q₁₂.takeUntil m hmQ₁₂).reverse.Nil := SimpleGraph.Walk.not_nil_of_ne hm1
        have h2ne : ¬(Q₁₂.dropUntil m hmQ₁₂).Nil := SimpleGraph.Walk.not_nil_of_ne hm2
        have h3ne : ¬(Q₃₁.takeUntil m hmQ₃₁).reverse.Nil := SimpleGraph.Walk.not_nil_of_ne hm_ne_v3
        let n₁ := (Q₁₂.takeUntil m hmQ₁₂).reverse.snd
        let n₂ := (Q₁₂.dropUntil m hmQ₁₂).snd
        let n₃ := (Q₃₁.takeUntil m hmQ₃₁).reverse.snd
        have hn1_adj : T.Adj m n₁ := (Q₁₂.takeUntil m hmQ₁₂).reverse.adj_snd h1ne
        have hn2_adj : T.Adj m n₂ := (Q₁₂.dropUntil m hmQ₁₂).adj_snd h2ne
        have hn3_adj : T.Adj m n₃ := (Q₃₁.takeUntil m hmQ₃₁).reverse.adj_snd h3ne
        have hn1_Q12 : n₁ ∈ Q₁₂.support := by
          have : n₁ ∈ (Q₁₂.takeUntil m hmQ₁₂).support := by
            have := walk_snd_mem_support (Q₁₂.takeUntil m hmQ₁₂).reverse
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          exact SimpleGraph.Walk.support_takeUntil_subset Q₁₂ hmQ₁₂ this
        have hn2_Q12 : n₂ ∈ Q₁₂.support :=
          SimpleGraph.Walk.support_dropUntil_subset Q₁₂ hmQ₁₂ (walk_snd_mem_support _)
        have hn3_notQ12 : n₃ ∉ Q₁₂.support := by
          intro hmem
          have hn3_t : n₃ ∈ (Q₃₁.takeUntil m hmQ₃₁).support := by
            have := walk_snd_mem_support (Q₃₁.takeUntil m hmQ₃₁).reverse
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          exact T.ne_of_adj hn3_adj.symm (hfirst_m n₃ hn3_t hmem)
        have hn12 : n₁ ≠ n₂ := by
          intro heq
          have hnd := hQ₁₂.support_nodup
          have hsupp := walk_support_take_drop Q₁₂ hmQ₁₂
          rw [hsupp, List.nodup_append] at hnd
          have hm1' : n₁ ∈ (Q₁₂.takeUntil m hmQ₁₂).support := by
            have := walk_snd_mem_support (Q₁₂.takeUntil m hmQ₁₂).reverse
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          exact hnd.2.2 n₁ hm1' n₂ (walk_snd_mem_support_tail _ h2ne) heq
        have hn31 : n₃ ≠ n₁ := fun h => hn3_notQ12 (h ▸ hn1_Q12)
        have hn32 : n₃ ≠ n₂ := fun h => hn3_notQ12 (h ▸ hn2_Q12)
        have hm3 : 3 ≤ T.degree m := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hsub : ({n₃, n₁, n₂} : Finset W) ⊆ T.neighborFinset m := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ‹_›
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [hn31, hn32]), Finset.card_pair hn12] at hle
          exact hle
        have hsub : ({v₁, v₂, m} : Finset W) ⊆
            Finset.univ.filter (fun w : W => 3 ≤ T.degree w ∧ w ∈ Q₁₂.support) := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1_3, SimpleGraph.Walk.start_mem_support _⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2_3, SimpleGraph.Walk.end_mem_support _⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm3, hmQ₁₂⟩
        have h3 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [h12, Ne.symm hm1]), Finset.card_pair (Ne.symm hm2)] at h3
        have := hmax_branch_path v₁ v₂ Q₁₂ hQ₁₂ hv1_3 hv2_3
        omega
  -- Remaining cases: `d = 3` or `d = 4`! In BOTH cases we prove the second disjunct `2 * (branchCount T - d + 2) ≤ leafCount T`!
  right; left
  -- Extract the ordered list `bList` of branch vertices along `P`: `bList.length = d`!
  let bList : List W := P.support.filter (fun w => decide (3 ≤ T.degree w))
  have hbList_nodup : bList.Nodup := hP.support_nodup.filter _
  have hbList_mem : ∀ w : W, w ∈ bList ↔ w ∈ bOn s₁ s₂ := fun w => by
    simp [bList, bOn, P, decide_eq_true_eq, and_comm]
  have hbList_len : bList.length = d := by
    have h1 : bList.toFinset = bOn s₁ s₂ := by ext w; simp [hbList_mem]
    rw [← List.toFinset_card_of_nodup hbList_nodup, h1]
  -- Helper: given a core set `Core ⊆ BV` and a root `r₀ ∈ Core` such that for every
  -- `w ∈ BV \ Core` and neighbor `y` of `w` away from `r₀`, there is a leaf `ℓ` with `w, y` on
  -- `pathOf r₀ ℓ` and `w` the unique element of `BV \ Core` on `pathOf r₀ ℓ`, we get
  -- `2 * (BV \ Core).card ≤ leafCount T`.
  have hleaves_from_core : ∀ (Core : Finset W) (r₀ : W), Core ⊆ BV → r₀ ∈ Core →
      (∀ w ∈ BV \ Core, ∀ y : W, T.Adj w y → y ≠ (pathOf r₀ w).reverse.snd →
        ∃ ℓ : W, T.degree ℓ = 1 ∧ w ∈ (pathOf r₀ ℓ).support ∧ y ∈ (pathOf r₀ ℓ).support ∧
          ∀ z ∈ BV \ Core, z ∈ (pathOf r₀ ℓ).support → z = w) →
      2 * (BV \ Core).card ≤ leafCount T := by
    intro Core r₀ _ hr₀ hprop
    have hpair_ex : ∀ w : {w // w ∈ BV \ Core},
        ∃ ℓ₁ ℓ₂ : W, ℓ₁ ≠ ℓ₂ ∧ T.degree ℓ₁ = 1 ∧ T.degree ℓ₂ = 1 ∧
          w.1 ∈ (pathOf r₀ ℓ₁).support ∧ w.1 ∈ (pathOf r₀ ℓ₂).support ∧
          (∀ z ∈ BV \ Core, z ∈ (pathOf r₀ ℓ₁).support → z = w.1) ∧
          (∀ z ∈ BV \ Core, z ∈ (pathOf r₀ ℓ₂).support → z = w.1) := by
      intro ⟨w, hw⟩
      have hw3 : 3 ≤ T.degree w := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
      let pred := (pathOf r₀ w).reverse.snd
      have hnb_card : 2 ≤ ((T.neighborFinset w).erase pred).card := by
        have h1 : (T.neighborFinset w).card = T.degree w := SimpleGraph.card_neighborFinset_eq_degree T w
        have h2 : (T.neighborFinset w).card - 1 ≤ ((T.neighborFinset w).erase pred).card :=
          Finset.pred_card_le_card_erase
        omega
      obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((T.neighborFinset w).erase pred).card)
      have hy1_ne : y₁ ≠ pred := (Finset.mem_erase.mp hy₁).1
      have hwy1 : T.Adj w y₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hy₁).2
      have hy2_ne : y₂ ≠ pred := (Finset.mem_erase.mp hy₂).1
      have hwy2 : T.Adj w y₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hy₂).2
      obtain ⟨ℓ₁, hℓ1_deg, hw1, hy1_mem, hun1⟩ := hprop w hw y₁ hwy1 hy1_ne
      obtain ⟨ℓ₂, hℓ2_deg, hw2, hy2_mem, hun2⟩ := hprop w hw y₂ hwy2 hy2_ne
      have hℓ12 : ℓ₁ ≠ ℓ₂ := by
        intro heq; subst heq
        have htake : (pathOf r₀ ℓ₁).takeUntil w hw1 = pathOf r₀ w :=
          (hT.existsUnique_path r₀ w).unique ((hpathOf r₀ ℓ₁).takeUntil hw1) (hpathOf r₀ w)
        have hy_not_pref : ∀ y : W, T.Adj w y → y ≠ pred → y ∉ (pathOf r₀ w).support := by
          intro y hwy hyp hyS
          have hdrop := (hpathOf r₀ w).dropUntil hyS
          have hedge : (SimpleGraph.Walk.cons hwy.symm .nil : T.Walk y w).IsPath := by
            rw [SimpleGraph.Walk.isPath_def]; simp [T.ne_of_adj hwy.symm]
          have hdeq := (hT.existsUnique_path y w).unique hdrop hedge
          have hsp := SimpleGraph.Walk.take_spec (pathOf r₀ w) hyS
          have hrev_eq : (pathOf r₀ w).reverse =
              (SimpleGraph.Walk.cons hwy.symm .nil).reverse.append ((pathOf r₀ w).takeUntil y hyS).reverse := by
            rw [← hdeq, ← SimpleGraph.Walk.reverse_append, hsp]
          exact hyp (by rw [show pred = (pathOf r₀ w).reverse.snd from rfl, hrev_eq]; simp)
        have hy1_drop : y₁ ∈ ((pathOf r₀ ℓ₁).dropUntil w hw1).support := by
          have hsupp : (pathOf r₀ ℓ₁).support = (pathOf r₀ w).support ++ ((pathOf r₀ ℓ₁).dropUntil w hw1).support.tail := by
            rw [walk_support_take_drop (pathOf r₀ ℓ₁) hw1, htake]
          rw [hsupp, List.mem_append] at hy1_mem
          exact List.mem_of_mem_tail (hy1_mem.resolve_left (hy_not_pref y₁ hwy1 hy1_ne))
        have hy2_drop : y₂ ∈ ((pathOf r₀ ℓ₁).dropUntil w hw1).support := by
          have hsupp : (pathOf r₀ ℓ₁).support = (pathOf r₀ w).support ++ ((pathOf r₀ ℓ₁).dropUntil w hw1).support.tail := by
            rw [walk_support_take_drop (pathOf r₀ ℓ₁) hw1, htake]
          rw [hsupp, List.mem_append] at hy2_mem
          exact List.mem_of_mem_tail (hy2_mem.resolve_left (hy_not_pref y₂ hwy2 hy2_ne))
        have hsnd_eq : ∀ y : W, T.Adj w y → y ∈ ((pathOf r₀ ℓ₁).dropUntil w hw1).support →
            y = ((pathOf r₀ ℓ₁).dropUntil w hw1).snd := by
          intro y hwy hyD
          have htk := ((hpathOf r₀ ℓ₁).dropUntil hw1).takeUntil hyD
          have hedge : (SimpleGraph.Walk.cons hwy .nil : T.Walk w y).IsPath := by
            rw [SimpleGraph.Walk.isPath_def]; simp [T.ne_of_adj hwy]
          have hteq := (hT.existsUnique_path w y).unique htk hedge
          have hsp := SimpleGraph.Walk.take_spec ((pathOf r₀ ℓ₁).dropUntil w hw1) hyD
          have hsnd' := congrArg SimpleGraph.Walk.snd hsp
          rw [hteq] at hsnd'
          exact (walk_append_snd _ _ (SimpleGraph.Walk.not_nil_of_ne (T.ne_of_adj hwy))).symm.trans hsnd'
        exact hy12 ((hsnd_eq y₁ hwy1 hy1_drop).trans (hsnd_eq y₂ hwy2 hy2_drop).symm)
      exact ⟨ℓ₁, ℓ₂, hℓ12, hℓ1_deg, hℓ2_deg, hw1, hw2, hun1, hun2⟩
    choose f1 f2 hf12 hf1_deg hf2_deg hf1_w hf2_w hf1_un hf2_un using hpair_ex
    let Lf : ({w // w ∈ BV \ Core} × Bool) → W := fun p => if p.2 then f1 p.1 else f2 p.1
    have hLf_inj : Function.Injective Lf := by
      rintro ⟨w₁, b₁⟩ ⟨w₂, b₂⟩ heq
      have hw_eq : w₁ = w₂ := by
        apply Subtype.ext
        cases b₁ <;> cases b₂ <;> simp only [Lf, Bool.false_eq_true, ↓reduceIte] at heq
        · exact hf2_un w₂ w₁.1 w₁.2 (heq ▸ hf2_w w₁)
        · exact hf1_un w₂ w₁.1 w₁.2 (heq ▸ hf2_w w₁)
        · exact hf2_un w₂ w₁.1 w₁.2 (heq ▸ hf1_w w₁)
        · exact hf1_un w₂ w₁.1 w₁.2 (heq ▸ hf1_w w₁)
      subst hw_eq
      cases b₁ <;> cases b₂
      · rfl
      · simp only [Lf, Bool.false_eq_true, ↓reduceIte] at heq; exact (hf12 w₁ heq.symm).elim
      · simp only [Lf, Bool.false_eq_true, ↓reduceIte] at heq; exact (hf12 w₁ heq).elim
      · rfl
    have hsub : Finset.univ.image Lf ⊆ Finset.univ.filter (fun w : W => T.degree w = 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨w, b⟩, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases b
      · exact hf2_deg w
      · exact hf1_deg w
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hLf_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_bool, mul_comm] at hle
    exact hle
  -- Order lemma for `bList = P.support.filter (fun w => decide (3 ≤ T.degree w))`.
  have hbList_order : ∀ (i j : ℕ) (hij : i < j) (hj : j < bList.length),
      let vi := bList[i]'(by omega)
      let vj := bList[j]
      have hvi : vi ∈ P.support := List.mem_of_mem_filter (List.getElem_mem (l := bList) (n := i) (by omega))
      have hvj : vj ∈ P.support := List.mem_of_mem_filter (List.getElem_mem hj)
      vi ∈ (P.takeUntil vj hvj).support ∧ vj ∈ (P.dropUntil vi hvi).support := by
    intro i j hij hj
    dsimp only
    have hi : i < bList.length := by omega
    let vi := bList[i]'hi
    let vj := bList[j]
    have hvi : vi ∈ P.support := List.mem_of_mem_filter (List.getElem_mem hi)
    have hvj : vj ∈ P.support := List.mem_of_mem_filter (List.getElem_mem hj)
    have hvi_ne_vj : vi ≠ vj := fun h => by
      have := nodup_getElem_eq hbList_nodup hi hj h; omega
    -- Split `P.support` at `vj`.
    have hsupp_j : P.support = (P.takeUntil vj hvj).support ++ (P.dropUntil vj hvj).support.tail :=
      walk_support_take_drop P hvj
    let l1 := (P.takeUntil vj hvj).support.filter (fun w => decide (3 ≤ T.degree w))
    let l2 := (P.dropUntil vj hvj).support.tail.filter (fun w => decide (3 ≤ T.degree w))
    have hb_split : bList = l1 ++ l2 := by
      dsimp only [bList, l1, l2]; rw [hsupp_j, List.filter_append]
    have hvj_l1 : vj ∈ l1 := List.mem_filter.mpr
      ⟨SimpleGraph.Walk.end_mem_support _, (List.mem_filter.mp (List.getElem_mem hj)).2⟩
    have hvj_last : l1.getLast (List.ne_nil_of_mem hvj_l1) = vj := by
      have hlastP : (P.takeUntil vj hvj).support.getLast (by simp) = vj :=
        SimpleGraph.Walk.getLast_support _
      have hne_t : (P.takeUntil vj hvj).support ≠ [] := by simp
      have hsplit_t : (P.takeUntil vj hvj).support = (P.takeUntil vj hvj).support.dropLast ++ [vj] :=
        (List.dropLast_append_getLast hne_t).symm.trans (by rw [hlastP])
      have hflt : l1 = ((P.takeUntil vj hvj).support.dropLast.filter (fun w => decide (3 ≤ T.degree w))) ++ [vj] := by
        dsimp only [l1]; rw [hsplit_t, List.filter_append, List.filter_cons]
        have hq : decide (3 ≤ T.degree vj) = true := (List.mem_filter.mp (List.getElem_mem hj)).2
        simp [hq]
      simp [hflt]
    have hl1_pos : 0 < l1.length := List.length_pos_of_mem hvj_l1
    have hj_eq : j = l1.length - 1 := by
      have hget : bList[l1.length - 1]'(by rw [hb_split, List.length_append]; omega) = vj := by
        have hlt_app : l1.length - 1 < (l1 ++ l2).length := by rw [List.length_append]; omega
        have h1 : (l1 ++ l2)[l1.length - 1]'hlt_app = l1[l1.length - 1]'(by omega) :=
          List.getElem_append_left (by omega)
        rw [← List.getLast_eq_getElem (List.ne_nil_of_mem hvj_l1), hvj_last] at h1
        simpa [hb_split] using h1
      exact (nodup_getElem_eq hbList_nodup hj (by rw [hb_split, List.length_append]; omega) hget.symm)
    have hvi_in_take : vi ∈ (P.takeUntil vj hvj).support := by
      have hi_lt : i < l1.length := by omega
      have hget : bList[i]'hi = l1[i] := by
        have hlt_app : i < (l1 ++ l2).length := by rw [List.length_append]; omega
        have h1 : (l1 ++ l2)[i]'hlt_app = l1[i]'hi_lt := List.getElem_append_left hi_lt
        simpa [hb_split] using h1
      rw [show vi = l1[i] from hget]
      exact List.mem_of_mem_filter (List.getElem_mem hi_lt)
    refine ⟨hvi_in_take, ?_⟩
    -- Symmetrically split `P.support` at `vi`!
    have hsupp_i : P.support = (P.takeUntil vi hvi).support ++ (P.dropUntil vi hvi).support.tail :=
      walk_support_take_drop P hvi
    let m1 := (P.takeUntil vi hvi).support.filter (fun w => decide (3 ≤ T.degree w))
    let m2 := (P.dropUntil vi hvi).support.tail.filter (fun w => decide (3 ≤ T.degree w))
    have hb_split_i : bList = m1 ++ m2 := by
      dsimp only [bList, m1, m2]; rw [hsupp_i, List.filter_append]
    have hvi_m1 : vi ∈ m1 := List.mem_filter.mpr
      ⟨SimpleGraph.Walk.end_mem_support _, (List.mem_filter.mp (List.getElem_mem hi)).2⟩
    have hvi_last : m1.getLast (List.ne_nil_of_mem hvi_m1) = vi := by
      have hlastP : (P.takeUntil vi hvi).support.getLast (by simp) = vi :=
        SimpleGraph.Walk.getLast_support _
      have hne_t : (P.takeUntil vi hvi).support ≠ [] := by simp
      have hsplit_t : (P.takeUntil vi hvi).support = (P.takeUntil vi hvi).support.dropLast ++ [vi] :=
        (List.dropLast_append_getLast hne_t).symm.trans (by rw [hlastP])
      have hflt : m1 = ((P.takeUntil vi hvi).support.dropLast.filter (fun w => decide (3 ≤ T.degree w))) ++ [vi] := by
        dsimp only [m1]; rw [hsplit_t, List.filter_append, List.filter_cons]
        have hq : decide (3 ≤ T.degree vi) = true := (List.mem_filter.mp (List.getElem_mem hi)).2
        simp [hq]
      simp [hflt]
    have hm1_pos : 0 < m1.length := List.length_pos_of_mem hvi_m1
    have hi_eq : i = m1.length - 1 := by
      have hget : bList[m1.length - 1]'(by rw [hb_split_i, List.length_append]; omega) = vi := by
        have hlt_app : m1.length - 1 < (m1 ++ m2).length := by rw [List.length_append]; omega
        have h1 : (m1 ++ m2)[m1.length - 1]'hlt_app = m1[m1.length - 1]'(by omega) :=
          List.getElem_append_left (by omega)
        rw [← List.getLast_eq_getElem (List.ne_nil_of_mem hvi_m1), hvi_last] at h1
        simpa [hb_split_i] using h1
      exact nodup_getElem_eq hbList_nodup hi (by rw [hb_split_i, List.length_append]; omega) hget.symm
    have hjm1 : m1.length ≤ j := by omega
    have hj_m2 : j - m1.length < m2.length := by rw [hb_split_i, List.length_append] at hj; omega
    have hget_j : bList[j] = m2[j - m1.length] := by
      have := List.getElem_append_right (as := m1) (bs := m2) (i := j) (h₂ := by rw [← hb_split_i]; exact hj) hjm1
      simpa [hb_split_i] using this
    change vj ∈ (P.dropUntil vi hvi).support
    rw [show vj = m2[j - m1.length] from hget_j]
    exact List.mem_of_mem_tail (List.mem_of_mem_filter (List.getElem_mem hj_m2))
  -- Helper: given a path `R : T.Walk r₀ ℓ` containing `w, z` (`w ≠ z`, both `≠ r₀`), one of them
  -- occurs later on `R`, giving a prefix `R' : T.Walk r₀ target` (`target ∈ {w, z}`) containing
  -- `{r₀, w, z}` with the same first step `R'.snd = R.snd`!
  have hprefix_both : ∀ (r₀ ℓ w z : W) (R : T.Walk r₀ ℓ), R.IsPath →
      w ∈ R.support → z ∈ R.support → w ≠ r₀ → z ≠ r₀ →
      ∃ (target : W) (R' : T.Walk r₀ target),
        (target = w ∨ target = z) ∧ R'.IsPath ∧
        r₀ ∈ R'.support ∧ w ∈ R'.support ∧ z ∈ R'.support ∧
        ¬R'.Nil ∧ ¬R.Nil ∧ R'.snd = R.snd := by
    intro r₀ ℓ w z R hR hwR hzR hwr hzr
    have hRne : ¬R.Nil := by
      intro h; rw [SimpleGraph.Walk.nil_iff_support_eq] at h
      rw [h, List.mem_singleton] at hwR; exact hwr hwR
    have hsnd_take : ∀ (t : W) (ht : t ∈ R.support), t ≠ r₀ → (R.takeUntil t ht).snd = R.snd :=
      fun t ht htr => walk_takeUntil_snd R ht htr
    by_cases hz_in : z ∈ (R.takeUntil w hwR).support
    · exact ⟨w, R.takeUntil w hwR, Or.inl rfl, hR.takeUntil hwR,
        SimpleGraph.Walk.start_mem_support _, SimpleGraph.Walk.end_mem_support _, hz_in,
        SimpleGraph.Walk.not_nil_of_ne hwr.symm, hRne, hsnd_take w hwR hwr⟩
    · have hw_in : w ∈ (R.takeUntil z hzR).support := by
        by_contra hw_not
        have hsupp : R.support = (R.takeUntil w hwR).support ++ (R.dropUntil w hwR).support.tail :=
          walk_support_take_drop R hwR
        have hz_drop : z ∈ (R.dropUntil w hwR).support := by
          rw [hsupp, List.mem_append] at hzR
          exact List.mem_of_mem_tail (hzR.resolve_left hz_in)
        -- Then `(R.takeUntil w hwR).append ((R.dropUntil w hwR).takeUntil z hz_drop)` is a path from `r₀` to `z` containing `w`, hence equals `R.takeUntil z hzR`!
        have hcomb : ((R.takeUntil w hwR).append ((R.dropUntil w hwR).takeUntil z hz_drop)).IsPath := by
          refine walk_append_isPath_of_inter_eq_mid (hR.takeUntil hwR) ((hR.dropUntil hwR).takeUntil hz_drop) ?_
          intro x hx1 hx2
          have hnd := hR.support_nodup
          rw [hsupp, List.nodup_append] at hnd
          by_contra hxw
          have hx2' : x ∈ (R.dropUntil w hwR).support :=
            SimpleGraph.Walk.support_takeUntil_subset _ hz_drop hx2
          have hx2t : x ∈ (R.dropUntil w hwR).support.tail :=
            walk_mem_support_tail_of_ne _ hx2' hxw
          exact hnd.2.2 x hx1 x hx2t rfl
        have heq := (hT.existsUnique_path r₀ z).unique hcomb (hR.takeUntil hzR)
        apply hw_not
        rw [← heq, SimpleGraph.Walk.support_append]
        exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
      exact ⟨z, R.takeUntil z hzR, Or.inr rfl, hR.takeUntil hzR,
        SimpleGraph.Walk.start_mem_support _, hw_in, SimpleGraph.Walk.end_mem_support _,
        SimpleGraph.Walk.not_nil_of_ne hzr.symm, hRne, hsnd_take z hzR hzr⟩
  -- Split into `d = 3` and `d = 4`!
  by_cases hd3 : d = 3
  · have hlen3 : bList.length = 3 := hbList_len.trans hd3
    let v₁ := bList[0]'(by omega)
    let v₂ := bList[1]'(by omega)
    let v₃ := bList[2]'(by omega)
    have hv1_mem : v₁ ∈ bOn s₁ s₂ := (hbList_mem v₁).mp (List.getElem_mem (by omega))
    have hv2_mem : v₂ ∈ bOn s₁ s₂ := (hbList_mem v₂).mp (List.getElem_mem (by omega))
    have hv3_mem : v₃ ∈ bOn s₁ s₂ := (hbList_mem v₃).mp (List.getElem_mem (by omega))
    have hv1_3 : 3 ≤ T.degree v₁ := (Finset.mem_filter.mp hv1_mem).2.1
    have hv2_3 : 3 ≤ T.degree v₂ := (Finset.mem_filter.mp hv2_mem).2.1
    have hv3_3 : 3 ≤ T.degree v₃ := (Finset.mem_filter.mp hv3_mem).2.1
    have hv1_P : v₁ ∈ P.support := (Finset.mem_filter.mp hv1_mem).2.2
    have hv2_P : v₂ ∈ P.support := (Finset.mem_filter.mp hv2_mem).2.2
    have hv3_P : v₃ ∈ P.support := (Finset.mem_filter.mp hv3_mem).2.2
    have h12 : v₁ ≠ v₂ := fun h => by
      have := nodup_getElem_eq hbList_nodup (by omega) (by omega) h; omega
    have h23 : v₂ ≠ v₃ := fun h => by
      have := nodup_getElem_eq hbList_nodup (by omega) (by omega) h; omega
    have h13 : v₁ ≠ v₃ := fun h => by
      have := nodup_getElem_eq hbList_nodup (by omega) (by omega) h; omega
    have h1_before_2 : v₁ ∈ (P.takeUntil v₂ hv2_P).support := (hbList_order 0 1 (by omega) (by omega)).1
    have h3_after_2 : v₃ ∈ (P.dropUntil v₂ hv2_P).support := (hbList_order 1 2 (by omega) (by omega)).2
    let Q1 : T.Walk v₁ v₂ := (P.takeUntil v₂ hv2_P).dropUntil v₁ h1_before_2
    let Q3 : T.Walk v₂ v₃ := (P.dropUntil v₂ hv2_P).takeUntil v₃ h3_after_2
    have hQ1 : Q1.IsPath := (hP.takeUntil hv2_P).dropUntil h1_before_2
    have hQ3 : Q3.IsPath := (hP.dropUntil hv2_P).takeUntil h3_after_2
    have hQ1_ne : ¬Q1.reverse.Nil := SimpleGraph.Walk.not_nil_of_ne h12.symm
    have hQ3_ne : ¬Q3.Nil := SimpleGraph.Walk.not_nil_of_ne h23
    have hQ13_snd_ne : Q1.reverse.snd ≠ Q3.snd := by
      intro heq
      have hsupp : P.support = (P.takeUntil v₂ hv2_P).support ++ (P.dropUntil v₂ hv2_P).support.tail :=
        walk_support_take_drop P hv2_P
      have hnd := hP.support_nodup
      rw [hsupp, List.nodup_append] at hnd
      have h1m : Q1.reverse.snd ∈ (P.takeUntil v₂ hv2_P).support := by
        have : Q1.reverse.snd ∈ Q1.support := by
          have := walk_snd_mem_support Q1.reverse
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
        exact SimpleGraph.Walk.support_dropUntil_subset _ h1_before_2 this
      have h3m : Q3.snd ∈ (P.dropUntil v₂ hv2_P).support.tail := by
        have h3eq : Q3.snd = (P.dropUntil v₂ hv2_P).snd :=
          walk_takeUntil_snd (P.dropUntil v₂ hv2_P) h3_after_2 h23.symm
        rw [h3eq]
        exact walk_snd_mem_support_tail _ (by
          intro h; rw [SimpleGraph.Walk.nil_iff_support_eq] at h
          rw [h, List.mem_singleton] at h3_after_2; exact h23 h3_after_2.symm)
      exact hnd.2.2 _ h1m _ h3m heq
    have hCore_sub : ({v₂} : Finset W) ⊆ BV := by
      intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2_3⟩
    have hcard_sdiff : (BV \ {v₂}).card = branchCount T - 1 := by
      have := Finset.card_sdiff_add_card_eq_card hCore_sub
      rw [Finset.card_singleton] at this; omega
    have hbound := hleaves_from_core {v₂} v₂ hCore_sub (Finset.mem_singleton_self v₂) (by
      intro w hw y hwy hy_ne
      have hw3 : 3 ≤ T.degree w := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
      have hwv2 : w ≠ v₂ := by simpa using (Finset.mem_sdiff.mp hw).2
      obtain ⟨ℓ, Q, hℓdeg, hQ, hw_notQ⟩ := tree_exists_leaf_beyond_edge hT hwy
      let L : T.Walk w ℓ := SimpleGraph.Walk.cons hwy Q
      have hL : L.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]; exact List.nodup_cons.mpr ⟨hw_notQ, hQ.support_nodup⟩
      let R : T.Walk v₂ ℓ := (pathOf v₂ w).append L
      have hR : R.IsPath := tree_append_isPath_of_first_step_ne hT (hpathOf v₂ w) hL (fun _ _ => by simpa [L] using hy_ne.symm)
      have hReq : pathOf v₂ ℓ = R := (hT.existsUnique_path v₂ ℓ).unique (hpathOf v₂ ℓ) hR
      have hwR : w ∈ R.support := by
        rw [SimpleGraph.Walk.support_append]; exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
      have hyR : y ∈ R.support := by
        rw [SimpleGraph.Walk.support_append]
        exact List.mem_append_right _ (by simp [L, SimpleGraph.Walk.start_mem_support])
      refine ⟨ℓ, hℓdeg, hReq ▸ hwR, hReq ▸ hyR, fun z hz hzP => ?_⟩
      by_contra hzw
      have hz3 : 3 ≤ T.degree z := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2
      have hzv2 : z ≠ v₂ := by simpa using (Finset.mem_sdiff.mp hz).2
      obtain ⟨target, R', ht_eq, hR', hv2R', hwR', hzR', hR'ne, _, hR'snd⟩ :=
        hprefix_both v₂ ℓ w z R hR hwR (hReq ▸ hzP) hwv2 hzv2
      have ht3 : 3 ≤ T.degree target := ht_eq.elim (fun h => h ▸ hw3) (fun h => h ▸ hz3)
      -- Pick whichever of `Q1` (from `v₁` to `v₂`) or `Q3.reverse` (from `v₃` to `v₂`) has reverse-first-step `≠ R'.snd`!
      by_cases hsnd1 : Q1.reverse.snd ≠ R'.snd
      · have hcomb : (Q1.append R').IsPath :=
          tree_append_isPath_of_first_step_ne hT hQ1 hR' (fun _ _ => hsnd1)
        have hv1_notR' : v₁ ∉ R'.support := by
          intro hmem
          have hnd := hcomb.support_nodup
          rw [SimpleGraph.Walk.support_append, List.nodup_append] at hnd
          have h1_in : v₁ ∈ Q1.support := SimpleGraph.Walk.start_mem_support Q1
          have h1_t : v₁ ∈ R'.support.tail := by
            cases hq : R' with
            | nil => rw [hq] at hR'ne; exact (hR'ne .nil).elim
            | cons _ _ =>
              rw [hq, SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
              simpa [hq] using hmem.resolve_left h12
          exact hnd.2.2 v₁ h1_in v₁ h1_t rfl
        have hv1_ne_w : v₁ ≠ w := fun h => hv1_notR' (h ▸ hwR')
        have hv1_ne_z : v₁ ≠ z := fun h => hv1_notR' (h ▸ hzR')
        have hsub : ({v₁, v₂, w, z} : Finset W) ⊆
            Finset.univ.filter (fun x : W => 3 ≤ T.degree x ∧ x ∈ (Q1.append R').support) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · rcases hx with rfl | rfl | rfl | rfl <;> assumption
          · rw [SimpleGraph.Walk.support_append]
            rcases hx with rfl | rfl | rfl | rfl
            · exact List.mem_append_left _ (SimpleGraph.Walk.start_mem_support Q1)
            · exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support Q1)
            · exact List.mem_append_right _ (by
                cases hq : R' with
                | nil => rw [hq] at hR'ne; exact (hR'ne .nil).elim
                | cons _ _ =>
                  rw [hq, SimpleGraph.Walk.support_cons, List.mem_cons] at hwR'
                  simpa [hq] using hwR'.resolve_left hwv2)
            · exact List.mem_append_right _ (by
                cases hq : R' with
                | nil => rw [hq] at hR'ne; exact (hR'ne .nil).elim
                | cons _ _ =>
                  rw [hq, SimpleGraph.Walk.support_cons, List.mem_cons] at hzR'
                  simpa [hq] using hzR'.resolve_left hzv2)
        have hcard4 : ({v₁, v₂, w, z} : Finset W).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, hv1_ne_w, hv1_ne_z]),
            Finset.card_insert_of_notMem (by simp [hwv2.symm, hzv2.symm]),
            Finset.card_pair (Ne.symm hzw)]
        have h4 := Finset.card_le_card hsub; rw [hcard4] at h4
        have := hmax_branch_path v₁ target _ hcomb hv1_3 ht3
        omega
      · push Not at hsnd1
        have hsnd3 : Q3.reverse.reverse.snd ≠ R'.snd := by
          rw [SimpleGraph.Walk.reverse_reverse, ← hsnd1]; exact hQ13_snd_ne.symm
        have hcomb : (Q3.reverse.append R').IsPath :=
          tree_append_isPath_of_first_step_ne hT hQ3.reverse hR' (fun _ _ => hsnd3)
        have hv3_notR' : v₃ ∉ R'.support := by
          intro hmem
          have hnd := hcomb.support_nodup
          rw [SimpleGraph.Walk.support_append, List.nodup_append] at hnd
          have h3_in : v₃ ∈ Q3.reverse.support := SimpleGraph.Walk.start_mem_support _
          have h3_t : v₃ ∈ R'.support.tail := by
            cases hq : R' with
            | nil => rw [hq] at hR'ne; exact (hR'ne .nil).elim
            | cons _ _ =>
              rw [hq, SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
              simpa [hq] using hmem.resolve_left h23.symm
          exact hnd.2.2 v₃ h3_in v₃ h3_t rfl
        have hv3_ne_w : v₃ ≠ w := fun h => hv3_notR' (h ▸ hwR')
        have hv3_ne_z : v₃ ≠ z := fun h => hv3_notR' (h ▸ hzR')
        have hsub : ({v₃, v₂, w, z} : Finset W) ⊆
            Finset.univ.filter (fun x : W => 3 ≤ T.degree x ∧ x ∈ (Q3.reverse.append R').support) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · rcases hx with rfl | rfl | rfl | rfl <;> assumption
          · rw [SimpleGraph.Walk.support_append]
            rcases hx with rfl | rfl | rfl | rfl
            · exact List.mem_append_left _ (SimpleGraph.Walk.start_mem_support _)
            · exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
            · exact List.mem_append_right _ (by
                cases hq : R' with
                | nil => rw [hq] at hR'ne; exact (hR'ne .nil).elim
                | cons _ _ =>
                  rw [hq, SimpleGraph.Walk.support_cons, List.mem_cons] at hwR'
                  simpa [hq] using hwR'.resolve_left hwv2)
            · exact List.mem_append_right _ (by
                cases hq : R' with
                | nil => rw [hq] at hR'ne; exact (hR'ne .nil).elim
                | cons _ _ =>
                  rw [hq, SimpleGraph.Walk.support_cons, List.mem_cons] at hzR'
                  simpa [hq] using hzR'.resolve_left hzv2)
        have hcard4 : ({v₃, v₂, w, z} : Finset W).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [h23.symm, hv3_ne_w, hv3_ne_z]),
            Finset.card_insert_of_notMem (by simp [hwv2.symm, hzv2.symm]),
            Finset.card_pair (Ne.symm hzw)]
        have h4 := Finset.card_le_card hsub; rw [hcard4] at h4
        have := hmax_branch_path v₃ target _ hcomb hv3_3 ht3
        omega)
    rw [hcard_sdiff] at hbound; omega
  · -- Remaining case: `d = 4`!
    have hd4 : d = 4 := by omega
    have hlen4 : bList.length = 4 := hbList_len.trans hd4
    let v₁ := bList[0]'(by omega)
    let v₂ := bList[1]'(by omega)
    let v₃ := bList[2]'(by omega)
    let v₄ := bList[3]'(by omega)
    have hv1_mem : v₁ ∈ bOn s₁ s₂ := (hbList_mem v₁).mp (List.getElem_mem (by omega))
    have hv2_mem : v₂ ∈ bOn s₁ s₂ := (hbList_mem v₂).mp (List.getElem_mem (by omega))
    have hv3_mem : v₃ ∈ bOn s₁ s₂ := (hbList_mem v₃).mp (List.getElem_mem (by omega))
    have hv4_mem : v₄ ∈ bOn s₁ s₂ := (hbList_mem v₄).mp (List.getElem_mem (by omega))
    have hv1_3 : 3 ≤ T.degree v₁ := (Finset.mem_filter.mp hv1_mem).2.1
    have hv2_3 : 3 ≤ T.degree v₂ := (Finset.mem_filter.mp hv2_mem).2.1
    have hv3_3 : 3 ≤ T.degree v₃ := (Finset.mem_filter.mp hv3_mem).2.1
    have hv4_3 : 3 ≤ T.degree v₄ := (Finset.mem_filter.mp hv4_mem).2.1
    have hv1_P : v₁ ∈ P.support := (Finset.mem_filter.mp hv1_mem).2.2
    have hv2_P : v₂ ∈ P.support := (Finset.mem_filter.mp hv2_mem).2.2
    have hv3_P : v₃ ∈ P.support := (Finset.mem_filter.mp hv3_mem).2.2
    have hv4_P : v₄ ∈ P.support := (Finset.mem_filter.mp hv4_mem).2.2
    have h12 : v₁ ≠ v₂ := fun h => by have := nodup_getElem_eq hbList_nodup (by omega) (by omega) h; omega
    have h13 : v₁ ≠ v₃ := fun h => by have := nodup_getElem_eq hbList_nodup (by omega) (by omega) h; omega
    have h14 : v₁ ≠ v₄ := fun h => by have := nodup_getElem_eq hbList_nodup (by omega) (by omega) h; omega
    have h23 : v₂ ≠ v₃ := fun h => by have := nodup_getElem_eq hbList_nodup (by omega) (by omega) h; omega
    have h24 : v₂ ≠ v₄ := fun h => by have := nodup_getElem_eq hbList_nodup (by omega) (by omega) h; omega
    have h34 : v₃ ≠ v₄ := fun h => by have := nodup_getElem_eq hbList_nodup (by omega) (by omega) h; omega
    have h1_bef_3 : v₁ ∈ (P.takeUntil v₃ hv3_P).support := (hbList_order 0 2 (by omega) (by omega)).1
    have h2_bef_3 : v₂ ∈ (P.takeUntil v₃ hv3_P).support := (hbList_order 1 2 (by omega) (by omega)).1
    have h3_aft_2 : v₃ ∈ (P.dropUntil v₂ hv2_P).support := (hbList_order 1 2 (by omega) (by omega)).2
    have h4_aft_2 : v₄ ∈ (P.dropUntil v₂ hv2_P).support := (hbList_order 1 3 (by omega) (by omega)).2
    have h3_bef_4 : v₃ ∈ (P.takeUntil v₄ hv4_P).support := (hbList_order 2 3 (by omega) (by omega)).1
    have h2_bef_4 : v₂ ∈ (P.takeUntil v₄ hv4_P).support := (hbList_order 1 3 (by omega) (by omega)).1
    -- Subpaths along `P`: `P13` (`v₁ → v₃`, passes through `v₂`), `P24` (`v₂ → v₄`, passes through `v₃`), `P23` (`v₂ → v₃`).
    let P13 : T.Walk v₁ v₃ := (P.takeUntil v₃ hv3_P).dropUntil v₁ h1_bef_3
    let P24 : T.Walk v₂ v₄ := (P.dropUntil v₂ hv2_P).takeUntil v₄ h4_aft_2
    let P23 : T.Walk v₂ v₃ := (P.dropUntil v₂ hv2_P).takeUntil v₃ h3_aft_2
    have hP13 : P13.IsPath := (hP.takeUntil hv3_P).dropUntil h1_bef_3
    have hP24 : P24.IsPath := (hP.dropUntil hv2_P).takeUntil h4_aft_2
    have hP23 : P23.IsPath := (hP.dropUntil hv2_P).takeUntil h3_aft_2
    have hv2_in_P13 : v₂ ∈ P13.support := by
      -- Since `v₂ ∈ (P.takeUntil v₃)` and `v₂` is after `v₁`, `v₂ ∉ (P.takeUntil v₁)`.
      have h12_ord := hbList_order 0 1 (by omega) (by omega)
      have hsupp : (P.takeUntil v₃ hv3_P).support =
          ((P.takeUntil v₃ hv3_P).takeUntil v₁ h1_bef_3).support ++ P13.support.tail :=
        walk_support_take_drop (P.takeUntil v₃ hv3_P) h1_bef_3
      have htake1_eq : (P.takeUntil v₃ hv3_P).takeUntil v₁ h1_bef_3 = P.takeUntil v₁ hv1_P :=
        (hT.existsUnique_path s₁ v₁).unique ((hP.takeUntil hv3_P).takeUntil h1_bef_3) (hP.takeUntil hv1_P)
      have hv2_not1 : v₂ ∉ (P.takeUntil v₁ hv1_P).support := by
        intro hm
        have hnd := hP.support_nodup
        rw [walk_support_take_drop P hv1_P, List.nodup_append] at hnd
        have hv2_d : v₂ ∈ (P.dropUntil v₁ hv1_P).support.tail :=
          walk_mem_support_tail_of_ne _ h12_ord.2 h12.symm
        exact hnd.2.2 v₂ hm v₂ hv2_d rfl
      rw [hsupp, htake1_eq, List.mem_append] at h2_bef_3
      exact List.mem_of_mem_tail (h2_bef_3.resolve_left hv2_not1)
    have hv3_in_P24 : v₃ ∈ P24.support := by
      have hsupp4 : (P.dropUntil v₂ hv2_P).support = P24.support ++ ((P.dropUntil v₂ hv2_P).dropUntil v₄ h4_aft_2).support.tail :=
        walk_support_take_drop (P.dropUntil v₂ hv2_P) h4_aft_2
      rw [hsupp4, List.mem_append] at h3_aft_2
      refine h3_aft_2.resolve_right fun htail => ?_
      have hdrop4_eq : (P.dropUntil v₂ hv2_P).dropUntil v₄ h4_aft_2 = P.dropUntil v₄ hv4_P :=
        (hT.existsUnique_path v₄ s₂).unique ((hP.dropUntil hv2_P).dropUntil h4_aft_2) (hP.dropUntil hv4_P)
      rw [hdrop4_eq] at htail
      have hnd := hP.support_nodup
      rw [walk_support_take_drop P hv4_P, List.nodup_append] at hnd
      exact hnd.2.2 v₃ h3_bef_4 v₃ htail rfl
    -- Key property of `P23`: every vertex of `P23.support` other than `v₂, v₃` has degree `< 3` (hence `= 2`)!
    have hP23_internal_deg2 : ∀ x ∈ P23.support, x ≠ v₂ → x ≠ v₃ → T.degree x = 2 := by
      intro x hxP23 hx2 hx3
      have hxP : x ∈ P.support :=
        SimpleGraph.Walk.support_dropUntil_subset P hv2_P
          (SimpleGraph.Walk.support_takeUntil_subset _ h3_aft_2 hxP23)
      have hx_not_bv : ¬(3 ≤ T.degree x) := by
        intro hx3deg
        have hx_bOn : x ∈ bOn s₁ s₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx3deg, hxP⟩
        have hx_list : x ∈ bList := (hbList_mem x).mpr hx_bOn
        obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx_list
        have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk_cases with rfl | rfl | rfl | rfl
        · -- `x = v₁`: impossible since `x ∈ P23 ⊆ P.dropUntil v₂` and `v₁ ∈ P.takeUntil v₂`!
          have hx_eq : x = v₁ := hkx.symm
          subst hx_eq
          have hnd := hP.support_nodup
          rw [walk_support_take_drop P hv2_P, List.nodup_append] at hnd
          have hv1_t := (hbList_order 0 1 (by omega) (by omega)).1
          have hv1_d : v₁ ∈ (P.dropUntil v₂ hv2_P).support.tail :=
            walk_mem_support_tail_of_ne _ (SimpleGraph.Walk.support_takeUntil_subset _ h3_aft_2 hxP23) hx2
          exact hnd.2.2 v₁ hv1_t v₁ hv1_d rfl
        · exact hx2 hkx.symm
        · exact hx3 hkx.symm
        · -- `x = v₄`: impossible since `x ∈ P23 ⊆ P.takeUntil v₃`, while `v₄ ∈ (P.dropUntil v₃).tail`!
          have hx_eq : x = v₄ := hkx.symm
          subst hx_eq
          have hnd := hP.support_nodup
          rw [walk_support_take_drop P hv3_P, List.nodup_append] at hnd
          have hv4_t : v₄ ∈ (P.takeUntil v₃ hv3_P).support := by
            have hP23_eq : P23 = (P.takeUntil v₃ hv3_P).dropUntil v₂ h2_bef_3 :=
              (hT.existsUnique_path v₂ v₃).unique hP23 ((hP.takeUntil hv3_P).dropUntil h2_bef_3)
            rw [hP23_eq] at hxP23
            exact SimpleGraph.Walk.support_dropUntil_subset _ h2_bef_3 hxP23
          have hv4_d : v₄ ∈ (P.dropUntil v₃ hv3_P).support.tail :=
            walk_mem_support_tail_of_ne _ (hbList_order 2 3 (by omega) (by omega)).2 h34.symm
          exact hnd.2.2 v₄ hv4_t v₄ hv4_d rfl
      -- Also `T.degree x ≠ 1` since `x` is strictly between `v₂` and `v₃` on `P23` (has 2 neighbors on `P23`)!
      have h1ne : ¬(P23.takeUntil x hxP23).reverse.Nil := SimpleGraph.Walk.not_nil_of_ne hx2
      have h2ne : ¬(P23.dropUntil x hxP23).Nil := SimpleGraph.Walk.not_nil_of_ne hx3
      let n₁ := (P23.takeUntil x hxP23).reverse.snd
      let n₂ := (P23.dropUntil x hxP23).snd
      have hn12 : n₁ ≠ n₂ := by
        intro heq
        have hnd := hP23.support_nodup
        rw [walk_support_take_drop P23 hxP23, List.nodup_append] at hnd
        have hm1 : n₁ ∈ (P23.takeUntil x hxP23).support := by
          have := walk_snd_mem_support (P23.takeUntil x hxP23).reverse
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
        exact hnd.2.2 n₁ hm1 n₂ (walk_snd_mem_support_tail _ h2ne) heq
      have hdeg2 : 2 ≤ T.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : ({n₁, n₂} : Finset W) ⊆ T.neighborFinset x := by
          intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ((P23.takeUntil x hxP23).reverse.adj_snd h1ne)
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ((P23.dropUntil x hxP23).adj_snd h2ne)
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hn12] at this
      omega
    -- Any path `R' : T.Walk v₂ target` with `3 ≤ T.degree target`, `target ∉ {v₂, v₃}`, and `R'.snd = P23.snd` MUST pass through `v₃`!
    have hpass_v3 : ∀ (target : W) (R' : T.Walk v₂ target), R'.IsPath →
        3 ≤ T.degree target → target ≠ v₂ → target ≠ v₃ →
        R'.snd = P23.snd → v₃ ∈ R'.support := by
      intro target R' hR' ht3 ht2 ht3ne hsnd
      -- Induction on `q.length` along `P23` (from `v₂` to `v₃`): every vertex of `P23` lies on `R'`!
      have hwalk_sub : ∀ (n : ℕ) (u : W) (q : T.Walk u v₃), q.length = n →
          (∃ (pref : T.Walk v₂ u), pref.append q = P23) →
          (huR : u ∈ R'.support) → u ≠ v₂ → v₃ ∈ R'.support := by
        intro n
        induction n with
        | zero =>
          intro u q hq0 _ huR _
          cases q with
          | nil => exact huR
          | cons _ _ => simp at hq0
        | succ k ih =>
          intro u q hqk
          cases q with
          | nil => simp at hqk
          | @cons _ b _ hab rest =>
            rintro ⟨pref, hpref⟩ haR ha2
            have ha_in_P23 : u ∈ P23.support := by
              rw [← hpref, SimpleGraph.Walk.support_append]
              exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support pref)
            have ha_ne_v3 : u ≠ v₃ := by
              intro heq; subst heq
              have hnd := hP23.support_nodup
              rw [← hpref, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
              have hm1 : v₃ ∈ pref.support := SimpleGraph.Walk.end_mem_support pref
              have hm2 : v₃ ∈ (SimpleGraph.Walk.cons hab rest).support.tail := by
                simp [SimpleGraph.Walk.end_mem_support]
              exact hnd.2.2 v₃ hm1 v₃ hm2 rfl
            have ha_deg2 : T.degree u = 2 := hP23_internal_deg2 u ha_in_P23 ha2 ha_ne_v3
            have ha_ne_target : u ≠ target := fun h => by rw [h] at ha_deg2; omega
            have hpref_ne : ¬pref.reverse.Nil := SimpleGraph.Walk.not_nil_of_ne ha2
            let pred_a := pref.reverse.snd
            have hpred_adj : T.Adj u pred_a := pref.reverse.adj_snd hpref_ne
            have hpred_ne_b : pred_a ≠ b := by
              intro heq
              have hnd := hP23.support_nodup
              rw [← hpref, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
              have hm1 : pred_a ∈ pref.support := by
                have := walk_snd_mem_support pref.reverse
                rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
              have hm2 : b ∈ (SimpleGraph.Walk.cons hab rest).support.tail := by
                simp [SimpleGraph.Walk.start_mem_support]
              exact hnd.2.2 pred_a hm1 b hm2 heq
            have hnb_a : T.neighborFinset u = {pred_a, b} := by
              refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hpred_adj
                · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hab
              · rw [SimpleGraph.card_neighborFinset_eq_degree, ha_deg2, Finset.card_pair hpred_ne_b]
            have hdrop_ne : ¬(R'.dropUntil u haR).Nil := SimpleGraph.Walk.not_nil_of_ne ha_ne_target
            let nxt := (R'.dropUntil u haR).snd
            have hnxt_mem : nxt ∈ T.neighborFinset u :=
              (SimpleGraph.mem_neighborFinset _ _ _).mpr ((R'.dropUntil u haR).adj_snd hdrop_ne)
            have htake_eq_pref : R'.takeUntil u haR = pref := by
              have hpref_path : pref.IsPath := by
                have hsp := hP23.support_nodup
                rw [← hpref, SimpleGraph.Walk.support_append, List.nodup_append] at hsp
                exact (SimpleGraph.Walk.isPath_def _).mpr hsp.1
              exact (hT.existsUnique_path v₂ u).unique (hR'.takeUntil haR) hpref_path
            have hnxt_ne_pred : nxt ≠ pred_a := by
              intro heq
              have hnd := hR'.support_nodup
              rw [walk_support_take_drop R' haR, htake_eq_pref, List.nodup_append] at hnd
              have hm1 : pred_a ∈ pref.support := by
                have := walk_snd_mem_support pref.reverse
                rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
              exact hnd.2.2 pred_a hm1 nxt (walk_snd_mem_support_tail _ hdrop_ne) heq.symm
            rw [hnb_a, Finset.mem_insert, Finset.mem_singleton] at hnxt_mem
            have hnxt_b : nxt = b := hnxt_mem.resolve_left hnxt_ne_pred
            have hbR : b ∈ R'.support :=
              SimpleGraph.Walk.support_dropUntil_subset_support R' haR
                (hnxt_b ▸ walk_snd_mem_support (R'.dropUntil u haR))
            have hb_ne_v2 : b ≠ v₂ := by
              intro heq; subst heq
              have hnd := hP23.support_nodup
              rw [← hpref, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
              exact hnd.2.2 v₂ (SimpleGraph.Walk.start_mem_support pref) v₂
                (by simp [SimpleGraph.Walk.start_mem_support]) rfl
            refine ih b rest (by simp at hqk; omega) ⟨pref.concat hab, ?_⟩ hbR hb_ne_v2
            rw [SimpleGraph.Walk.concat_append]; exact hpref
      -- Base step: `P23 = cons hstep rest`, so `P23.snd ∈ R'.support` and `P23.snd ≠ v₂`!
      obtain ⟨w₁, hstep, rest, hq⟩ := walk_exists_cons P23 (SimpleGraph.Walk.not_nil_of_ne h23)
      have hw1_R' : w₁ ∈ R'.support := by
        have : R'.snd = w₁ := by rw [hsnd, hq]; simp
        rw [← this]; exact walk_snd_mem_support R'
      have hw1_ne : w₁ ≠ v₂ := T.ne_of_adj hstep.symm
      exact hwalk_sub rest.length w₁ rest rfl ⟨SimpleGraph.Walk.cons hstep .nil, by rw [hq]; rfl⟩ hw1_R' hw1_ne
    -- Now apply `hleaves_from_core` with `Core = {v₂, v₃}` and `r₀ = v₂`!
    have hCore_sub : ({v₂, v₃} : Finset W) ⊆ BV := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2_3⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv3_3⟩
    have hcard_sdiff : (BV \ {v₂, v₃}).card = branchCount T - 2 := by
      have := Finset.card_sdiff_add_card_eq_card hCore_sub
      rw [Finset.card_pair h23] at this; omega
    have hP24_snd : P24.snd = P23.snd := by
      have htake : P24.takeUntil v₃ hv3_in_P24 = P23 :=
        (hT.existsUnique_path v₂ v₃).unique (hP24.takeUntil hv3_in_P24) hP23
      rw [← htake]
      exact (walk_takeUntil_snd P24 hv3_in_P24 h23.symm).symm
    have hP13_rev_snd : P13.reverse.snd = P23.reverse.snd := by
      have hdrop : P13.dropUntil v₂ hv2_in_P13 = P23 :=
        (hT.existsUnique_path v₂ v₃).unique (hP13.dropUntil hv2_in_P13) hP23
      have hsp := SimpleGraph.Walk.take_spec P13 hv2_in_P13
      have hrev : P13.reverse = P23.reverse.append (P13.takeUntil v₂ hv2_in_P13).reverse := by
        rw [← hdrop, ← SimpleGraph.Walk.reverse_append, hsp]
      rw [hrev]
      exact walk_append_snd P23.reverse _ (SimpleGraph.Walk.not_nil_of_ne h23.symm)
    have hbound := hleaves_from_core {v₂, v₃} v₂ hCore_sub (by simp) (by
      intro w hw y hwy hy_ne
      have hw3 : 3 ≤ T.degree w := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
      have hw_notC : w ≠ v₂ ∧ w ≠ v₃ := by simpa using (Finset.mem_sdiff.mp hw).2
      obtain ⟨ℓ, Q, hℓdeg, hQ, hw_notQ⟩ := tree_exists_leaf_beyond_edge hT hwy
      let L : T.Walk w ℓ := SimpleGraph.Walk.cons hwy Q
      have hL : L.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]; exact List.nodup_cons.mpr ⟨hw_notQ, hQ.support_nodup⟩
      let R : T.Walk v₂ ℓ := (pathOf v₂ w).append L
      have hR : R.IsPath := tree_append_isPath_of_first_step_ne hT (hpathOf v₂ w) hL (fun _ _ => by simpa [L] using hy_ne.symm)
      have hReq : pathOf v₂ ℓ = R := (hT.existsUnique_path v₂ ℓ).unique (hpathOf v₂ ℓ) hR
      have hwR : w ∈ R.support := by
        rw [SimpleGraph.Walk.support_append]; exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
      have hyR : y ∈ R.support := by
        rw [SimpleGraph.Walk.support_append]
        exact List.mem_append_right _ (by simp [L, SimpleGraph.Walk.start_mem_support])
      refine ⟨ℓ, hℓdeg, hReq ▸ hwR, hReq ▸ hyR, fun z hz hzP => ?_⟩
      by_contra hzw
      have hz3 : 3 ≤ T.degree z := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2
      have hz_notC : z ≠ v₂ ∧ z ≠ v₃ := by simpa using (Finset.mem_sdiff.mp hz).2
      obtain ⟨target, R', ht_eq, hR', hv2R', hwR', hzR', hR'ne, _, _⟩ :=
        hprefix_both v₂ ℓ w z R hR hwR (hReq ▸ hzP) hw_notC.1 hz_notC.1
      have ht3 : 3 ≤ T.degree target := ht_eq.elim (fun h => h ▸ hw3) (fun h => h ▸ hz3)
      have ht_notC : target ≠ v₂ ∧ target ≠ v₃ := ht_eq.elim (fun h => h ▸ hw_notC) (fun h => h ▸ hz_notC)
      by_cases hsnd : R'.snd = P23.snd
      · -- Case B: `R'` passes through `v₃`, so `P13.append (R'.dropUntil v₃)` has 5 branch vertices `{v₁, v₂, v₃, w, z}`!
        have hv3_R' : v₃ ∈ R'.support := hpass_v3 target R' hR' ht3 ht_notC.1 ht_notC.2 hsnd
        have htake3 : R'.takeUntil v₃ hv3_R' = P23 :=
          (hT.existsUnique_path v₂ v₃).unique (hR'.takeUntil hv3_R') hP23
        let R'' : T.Walk v₃ target := R'.dropUntil v₃ hv3_R'
        have hR'' : R''.IsPath := hR'.dropUntil hv3_R'
        have hR''_ne : ¬R''.Nil := SimpleGraph.Walk.not_nil_of_ne ht_notC.2.symm
        have hR''_snd : P13.reverse.snd ≠ R''.snd := by
          rw [hP13_rev_snd]
          intro heq
          have hnd := hR'.support_nodup
          rw [walk_support_take_drop R' hv3_R', htake3, List.nodup_append] at hnd
          have hm1 : P23.reverse.snd ∈ P23.support := by
            have := walk_snd_mem_support P23.reverse
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          exact hnd.2.2 _ hm1 _ (walk_snd_mem_support_tail R'' hR''_ne) heq
        have hcomb : (P13.append R'').IsPath :=
          tree_append_isPath_of_first_step_ne hT hP13 hR'' (fun _ _ => hR''_snd)
        -- Both `w` and `z` lie in `R''.support.tail` (they cannot lie in `P23.support` because all internal vertices of `P23` have degree 2!).
        have hw_R'' : w ∈ R''.support.tail := by
          rw [walk_support_take_drop R' hv3_R', htake3, List.mem_append] at hwR'
          refine hwR'.resolve_left fun h => ?_
          have := hP23_internal_deg2 w h hw_notC.1 hw_notC.2; omega
        have hz_R'' : z ∈ R''.support.tail := by
          rw [walk_support_take_drop R' hv3_R', htake3, List.mem_append] at hzR'
          refine hzR'.resolve_left fun h => ?_
          have := hP23_internal_deg2 z h hz_notC.1 hz_notC.2; omega
        have hdisj_P13 : ∀ x ∈ P13.support, x ∉ R''.support.tail := by
          have hnd := hcomb.support_nodup
          rw [SimpleGraph.Walk.support_append, List.nodup_append] at hnd
          exact fun x hx hxt => hnd.2.2 x hx x hxt rfl
        have hv1_ne_w : v₁ ≠ w := fun h => hdisj_P13 v₁ (SimpleGraph.Walk.start_mem_support P13) (h ▸ hw_R'')
        have hv1_ne_z : v₁ ≠ z := fun h => hdisj_P13 v₁ (SimpleGraph.Walk.start_mem_support P13) (h ▸ hz_R'')
        have hsub : ({v₁, v₂, v₃, w, z} : Finset W) ⊆
            Finset.univ.filter (fun x : W => 3 ≤ T.degree x ∧ x ∈ (P13.append R'').support) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
          · rw [SimpleGraph.Walk.support_append]
            rcases hx with rfl | rfl | rfl | rfl | rfl
            · exact List.mem_append_left _ (SimpleGraph.Walk.start_mem_support P13)
            · exact List.mem_append_left _ hv2_in_P13
            · exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support P13)
            · exact List.mem_append_right _ hw_R''
            · exact List.mem_append_right _ hz_R''
        have hcard5 : ({v₁, v₂, v₃, w, z} : Finset W).card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h13, hv1_ne_w, hv1_ne_z]),
            Finset.card_insert_of_notMem (by simp [h23, hw_notC.1.symm, hz_notC.1.symm]),
            Finset.card_insert_of_notMem (by simp [hw_notC.2.symm, hz_notC.2.symm]),
            Finset.card_pair (Ne.symm hzw)]
        have h5 := Finset.card_le_card hsub; rw [hcard5] at h5
        have := hmax_branch_path v₁ target _ hcomb hv1_3 ht3
        omega
      · -- Case A: `R'.snd ≠ P23.snd = P24.snd`, so `P24.reverse.append R'` has 5 branch vertices `{v₄, v₃, v₂, w, z}`!
        have hcomb : (P24.reverse.append R').IsPath := by
          refine tree_append_isPath_of_first_step_ne hT hP24.reverse hR' fun _ _ => ?_
          rw [SimpleGraph.Walk.reverse_reverse, hP24_snd]; exact Ne.symm hsnd
        have hw_t : w ∈ R'.support.tail := by
          cases hq : R' with
          | nil => rw [hq] at hR'ne; exact (hR'ne .nil).elim
          | cons _ _ =>
            rw [hq, SimpleGraph.Walk.support_cons, List.mem_cons] at hwR'
            simpa [hq] using hwR'.resolve_left hw_notC.1
        have hz_t : z ∈ R'.support.tail := by
          cases hq : R' with
          | nil => rw [hq] at hR'ne; exact (hR'ne .nil).elim
          | cons _ _ =>
            rw [hq, SimpleGraph.Walk.support_cons, List.mem_cons] at hzR'
            simpa [hq] using hzR'.resolve_left hz_notC.1
        have hdisj_P24 : ∀ x ∈ P24.reverse.support, x ∉ R'.support.tail := by
          have hnd := hcomb.support_nodup
          rw [SimpleGraph.Walk.support_append, List.nodup_append] at hnd
          exact fun x hx hxt => hnd.2.2 x hx x hxt rfl
        have hv4_ne_w : v₄ ≠ w := fun h => hdisj_P24 v₄ (SimpleGraph.Walk.start_mem_support _) (h ▸ hw_t)
        have hv4_ne_z : v₄ ≠ z := fun h => hdisj_P24 v₄ (SimpleGraph.Walk.start_mem_support _) (h ▸ hz_t)
        have hsub : ({v₄, v₃, v₂, w, z} : Finset W) ⊆
            Finset.univ.filter (fun x : W => 3 ≤ T.degree x ∧ x ∈ (P24.reverse.append R').support) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
          · rw [SimpleGraph.Walk.support_append]
            rcases hx with rfl | rfl | rfl | rfl | rfl
            · exact List.mem_append_left _ (SimpleGraph.Walk.start_mem_support _)
            · exact List.mem_append_left _ (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse])
            · exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
            · exact List.mem_append_right _ hw_t
            · exact List.mem_append_right _ hz_t
        have hcard5 : ({v₄, v₃, v₂, w, z} : Finset W).card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [h34.symm, h24.symm, hv4_ne_w, hv4_ne_z]),
            Finset.card_insert_of_notMem (by simp [h23.symm, hw_notC.2.symm, hz_notC.2.symm]),
            Finset.card_insert_of_notMem (by simp [hw_notC.1.symm, hz_notC.1.symm]),
            Finset.card_pair (Ne.symm hzw)]
        have h5 := Finset.card_le_card hsub; rw [hcard5] at h5
        have := hmax_branch_path v₄ target _ hcomb hv4_3 ht3
        omega)
    rw [hcard_sdiff] at hbound; omega

end OffPathBranchBound

/-! ## Section 3: Path Discharging Inequality (`path_discharging_ineq`) -/

section PathDischarging

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **Path Discharging Inequality (Draft 1, §3.3 "Counting off the path")**:
Given a tree `T` (`2 ≤ |W|`), valid gray matching `E_gray`, distinct leaves `s₁, s₂` with path
`P`, a nonempty black cut `B ⊆ E(T)` split into `B_on = B ∩ E(P)` and `B_off = B \ B_on`, and
gray edges `F_gray ⊆ E_gray` all off `P` each touching `B`:
letting `r = activeCompCount T B` and `d = |{w : deg w ≥ 3 ∧ w ∈ P.support}|`,
`2 * |B_off| + |B_on| + |F_gray| + 4 ≤ 4 * r + (branchCount T - d)`! -/
theorem path_discharging_ineq {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W)
    {E_gray B F_gray : Finset (Sym2 W)}
    (hgray : ValidGrayMatching T E_gray)
    (hB_sub : B ⊆ T.edgeFinset) (hB_ne : B.Nonempty)
    (hF_sub : F_gray ⊆ E_gray)
    (hF_touch : ∀ g ∈ F_gray, ∃ b ∈ B, ∃ v : W, v ∈ g ∧ v ∈ b)
    {s₁ s₂ : W} (hs₁ : T.degree s₁ = 1) (hs₂ : T.degree s₂ = 1)
    {P : T.Walk s₁ s₂} (hP : P.IsPath)
    (hF_offP : ∀ g ∈ F_gray, g ∉ P.edges) :
    let B_on := B.filter (fun e => e ∈ P.edges)
    let B_off := B \ B_on
    let d := (Finset.univ.filter (fun w : W => 3 ≤ T.degree w ∧ w ∈ P.support)).card
    2 * B_off.card + B_on.card + F_gray.card + 4 ≤
      4 * activeCompCount T B + (branchCount T - d) := by
  classical
  let B_on := B.filter (fun e => e ∈ P.edges)
  let B_off := B \ B_on
  let F := T.deleteEdges (B : Set (Sym2 W))
  have hF_acyc : F.IsAcyclic := hT.isAcyclic.anti (SimpleGraph.deleteEdges_le _)
  have hB_on_sub : B_on ⊆ B := Finset.filter_subset _ _
  have hB_off_sub : B_off ⊆ B := Finset.sdiff_subset
  have hB_split : B_off.card + B_on.card = B.card := Finset.card_sdiff_add_card_eq_card hB_on_sub
  have hcomp_tot : Fintype.card F.ConnectedComponent = B.card + 1 := by
    rw [← numComponents_eq_fintype_card]; exact tree_deleteEdges_numComponents hT hB_sub
  let actSet := Finset.univ.filter (fun c : F.ConnectedComponent => ∃ v : W, v ∈ c ∧ T.degree v ≤ 2)
  let inactSet := Finset.univ.filter (fun c : F.ConnectedComponent => ∀ v : W, v ∈ c → 3 ≤ T.degree v)
  let inactOn := inactSet.filter (fun c => ∃ v ∈ P.support, v ∈ c)
  let inactOff := inactSet.filter (fun c => ∀ v ∈ P.support, v ∉ c)
  have hr_eq : activeCompCount T B = actSet.card := by
    unfold activeCompCount; rw [Nat.card_eq_fintype_card]
    convert Fintype.card_ofFinset (p := {c : F.ConnectedComponent | ∃ v : W, v ∈ c ∧ T.degree v ≤ 2})
      actSet (by intro c; simp [actSet])
  have hdisj_ai : Disjoint actSet inactSet := by
    rw [Finset.disjoint_left]; intro c h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨v, hv, hle⟩
    have := (Finset.mem_filter.mp h2).2 v hv; omega
  have hunion_ai : actSet ∪ inactSet = Finset.univ := by
    ext c; simp only [actSet, inactSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h : ∃ v : W, v ∈ c ∧ T.degree v ≤ 2
    · exact Or.inl h
    · right; push Not at h; intro v hv; have := h v hv; omega
  have hdisj_onoff : Disjoint inactOn inactOff := by
    rw [Finset.disjoint_left]; intro c h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨v, hvP, hvc⟩
    exact (Finset.mem_filter.mp h2).2 v hvP hvc
  have hunion_onoff : inactOn ∪ inactOff = inactSet := by
    ext c; simp only [inactOn, inactOff, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hex : ∃ v ∈ P.support, v ∈ c
      · exact Or.inl ⟨h, hex⟩
      · push Not at hex; exact Or.inr ⟨h, hex⟩
  have htot_eq : actSet.card + inactOn.card + inactOff.card = B_off.card + B_on.card + 1 := by
    have h1 : actSet.card + inactSet.card = B.card + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj_ai, hunion_ai, Finset.card_univ, hcomp_tot]
    have h2 : inactOn.card + inactOff.card = inactSet.card := by
      rw [← Finset.card_union_of_disjoint hdisj_onoff, hunion_onoff]
    omega
  -- Helper: `edgeSubsetDeg B v = edgeSubsetDeg B_off v + edgeSubsetDeg B_on v`.
  have hdeg_split : ∀ v : W, edgeSubsetDeg B v = edgeSubsetDeg B_off v + edgeSubsetDeg B_on v := by
    intro v
    unfold edgeSubsetDeg
    have hdisj : Disjoint (B_off.filter (fun e => v ∈ e)) (B_on.filter (fun e => v ∈ e)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    have hun : B_off.filter (fun e => v ∈ e) ∪ B_on.filter (fun e => v ∈ e) = B.filter (fun e => v ∈ e) := by
      ext e; simp only [B_off, B_on, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [← hun, Finset.card_union_of_disjoint hdisj]
  -- Step 1: Every `g ∈ F_gray` touches `B_off` at a distinct degree-2 vertex (in an active component).
  have hFg_le_act_off : F_gray.card ≤ ∑ c ∈ actSet, ∑ v : ↥c, edgeSubsetDeg B_off v.1 := by
    have hchoose : ∀ g ∈ F_gray, ∃ v : W, v ∈ g ∧ T.degree v = 2 ∧ 1 ≤ edgeSubsetDeg B_off v := by
      intro g hg
      obtain ⟨b, hbB, v, hvg, hvb⟩ := hF_touch g hg
      have hv2 : T.degree v = 2 := hgray.endpoints_deg_two g (hF_sub hg) v hvg
      have hv_notP : v ∉ P.support := by
        intro hvP
        have hvs1 : v ≠ s₁ := fun h => by rw [h] at hv2; omega
        have hvs2 : v ≠ s₂ := fun h => by rw [h] at hv2; omega
        -- `v` is internal to `P`, so its 2 `P`-neighbors exhaust `T.neighborFinset v`, forcing `g ∈ P.edges`!
        have h1ne : ¬(P.takeUntil v hvP).reverse.Nil := SimpleGraph.Walk.not_nil_of_ne hvs1
        have h2ne : ¬(P.dropUntil v hvP).Nil := SimpleGraph.Walk.not_nil_of_ne hvs2
        let n₁ := (P.takeUntil v hvP).reverse.snd
        let n₂ := (P.dropUntil v hvP).snd
        have hn12 : n₁ ≠ n₂ := by
          intro heq
          have hnd := hP.support_nodup
          rw [walk_support_take_drop P hvP, List.nodup_append] at hnd
          have hm1 : n₁ ∈ (P.takeUntil v hvP).support := by
            have := walk_snd_mem_support (P.takeUntil v hvP).reverse
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          exact hnd.2.2 n₁ hm1 n₂ (walk_snd_mem_support_tail _ h2ne) heq
        have hnb_v : T.neighborFinset v = {n₁, n₂} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ((P.takeUntil v hvP).reverse.adj_snd h1ne)
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ((P.dropUntil v hvP).adj_snd h2ne)
          · rw [SimpleGraph.card_neighborFinset_eq_degree, hv2, Finset.card_pair hn12]
        have hg_edge : g ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp (hgray.subset_edges (hF_sub hg))
        obtain ⟨u, hu_eq⟩ : ∃ u : W, g = s(v, u) := by
          induction g using Sym2.ind with
          | _ a c =>
            simp only [Sym2.mem_iff] at hvg
            rcases hvg with rfl | rfl
            · exact ⟨c, rfl⟩
            · exact ⟨a, Sym2.eq_swap⟩
        have hvu : T.Adj v u := by rw [hu_eq] at hg_edge; exact hg_edge
        have hu_in : u ∈ T.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvu
        rw [hnb_v, Finset.mem_insert, Finset.mem_singleton] at hu_in
        apply hF_offP g hg
        rw [hu_eq]
        rcases hu_in with rfl | rfl
        · have he1 : s(v, n₁) ∈ (P.takeUntil v hvP).reverse.edges :=
            walk_snd_edge_mem_edges (P.takeUntil v hvP).reverse h1ne
          rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he1
          exact SimpleGraph.Walk.edges_takeUntil_subset P hvP he1
        · have he2 : s(v, n₂) ∈ (P.dropUntil v hvP).edges :=
            walk_snd_edge_mem_edges (P.dropUntil v hvP) h2ne
          exact SimpleGraph.Walk.edges_dropUntil_subset P hvP he2
      have hb_notP : b ∉ P.edges := fun hbP => hv_notP (walk_mem_support_of_mem_edges P hbP hvb)
      have hb_off : b ∈ B_off := Finset.mem_sdiff.mpr ⟨hbB, fun h => hb_notP (Finset.mem_filter.mp h).2⟩
      exact ⟨v, hvg, hv2, Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb_off, hvb⟩⟩⟩
    choose fv hfv_mem hfv_deg hfv_bdeg using fun g : {g // g ∈ F_gray} => hchoose g.1 g.2
    let Vtouch : Finset W := Finset.univ.image fv
    have hfv_inj : Function.Injective fv := fun g₁ g₂ heq => Subtype.ext
      (hgray.is_matching g₁.1 (hF_sub g₁.2) g₂.1 (hF_sub g₂.2) (fv g₁) (hfv_mem g₁) (heq ▸ hfv_mem g₂))
    have hcard_Vt : F_gray.card = Vtouch.card := by
      rw [Finset.card_image_of_injective _ hfv_inj, Finset.card_univ, Fintype.card_coe]
    have hVt_le : Vtouch.card ≤ ∑ v ∈ Vtouch, edgeSubsetDeg B_off v := by
      calc Vtouch.card = ∑ _v ∈ Vtouch, 1 := by simp
        _ ≤ ∑ v ∈ Vtouch, edgeSubsetDeg B_off v := Finset.sum_le_sum fun v hv => by
            rcases Finset.mem_image.mp hv with ⟨g, _, rfl⟩; exact hfv_bdeg g
    have hVt_act : ∑ v ∈ Vtouch, edgeSubsetDeg B_off v ≤ ∑ c ∈ actSet, ∑ v : ↥c, edgeSubsetDeg B_off v.1 := by
      have hsub_sum : ∑ v ∈ Vtouch, edgeSubsetDeg B_off v ≤
          ∑ v ∈ Finset.univ.filter (fun v : W => F.connectedComponentMk v ∈ actSet), edgeSubsetDeg B_off v := by
        refine Finset.sum_le_sum_of_subset fun v hv => ?_
        rcases Finset.mem_image.mp hv with ⟨g, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fv g, rfl, by have := hfv_deg g; omega⟩⟩
      have hact_eq : ∑ v ∈ Finset.univ.filter (fun v : W => F.connectedComponentMk v ∈ actSet), edgeSubsetDeg B_off v =
          ∑ c ∈ actSet, ∑ v : ↥c, edgeSubsetDeg B_off v.1 := by
        have hcomp_ind := sum_over_components (F := F)
          (fun v => if F.connectedComponentMk v ∈ actSet then edgeSubsetDeg B_off v else 0)
        rw [← Finset.sum_filter] at hcomp_ind; rw [← hcomp_ind]
        have hinner : ∀ c : F.ConnectedComponent,
            (∑ v : ↥c, if F.connectedComponentMk v.1 ∈ actSet then edgeSubsetDeg B_off v.1 else 0) =
            if c ∈ actSet then ∑ v : ↥c, edgeSubsetDeg B_off v.1 else 0 := fun c => by
          by_cases hc : c ∈ actSet
          · simp only [hc, ↓reduceIte]
            refine Finset.sum_congr rfl fun v _ => ?_
            have hcv : F.connectedComponentMk v.1 = c := v.2; simp [hcv, hc]
          · simp only [hc, ↓reduceIte]
            refine Finset.sum_eq_zero fun v _ => ?_
            have hcv : F.connectedComponentMk v.1 = c := v.2; simp [hcv, hc]
        simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter]
      exact hsub_sum.trans hact_eq.le
    omega
  -- Step 2: Every inactive component has `∑ edgeSubsetDeg B ≥ 3`.
  have hinact_B_ge3 : ∀ c ∈ inactSet, 3 ≤ ∑ v : ↥c, edgeSubsetDeg B v.1 := by
    intro c hc
    have hc' := (Finset.mem_filter.mp hc).2
    have hFsum := acyclic_sum_degree_component hF_acyc c
    have hsplit : (∑ v : ↥c, F.degree v.1) + (∑ v : ↥c, edgeSubsetDeg B v.1) = ∑ v : ↥c, T.degree v.1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => deleteEdges_degree_add_edgeSubsetDeg hB_sub v.1
    have hTsum : 3 * Fintype.card ↥c ≤ ∑ v : ↥c, T.degree v.1 := by
      calc 3 * Fintype.card ↥c = ∑ _v : ↥c, 3 := by simp [mul_comm]
        _ ≤ ∑ v : ↥c, T.degree v.1 := Finset.sum_le_sum fun v _ => hc' v.1 v.2
    have hcard_pos : 1 ≤ Fintype.card ↥c := by
      obtain ⟨v, hv⟩ := c.nonempty_supp; exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
    omega
  -- Step 3: Every `c ∈ inactOff` has `∑ edgeSubsetDeg B_off ≥ 3`.
  have hinactOff_ge3 : ∀ c ∈ inactOff, 3 ≤ ∑ v : ↥c, edgeSubsetDeg B_off v.1 := by
    intro c hc
    have hcin := (Finset.mem_filter.mp hc).1
    have hcmiss := (Finset.mem_filter.mp hc).2
    have h0 : ∀ v : ↥c, edgeSubsetDeg B_on v.1 = 0 := fun v => by
      rw [edgeSubsetDeg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hve
      exact hcmiss v.1 (walk_mem_support_of_mem_edges P (Finset.mem_filter.mp he).2 hve) v.2
    have heq : ∑ v : ↥c, edgeSubsetDeg B_off v.1 = ∑ v : ↥c, edgeSubsetDeg B v.1 :=
      Finset.sum_congr rfl fun v _ => by have := hdeg_split v.1; have := h0 v; omega
    rw [heq]; exact hinact_B_ge3 c hcin
  -- Step 4: Every `c ∈ inactOn` meets `P` in a contiguous nonempty interval `[lo, hi]` strictly inside `(0, len - 1)`:
  -- hence `∑ edgeSubsetDeg B_on ≤ 2` (so `∑ edgeSubsetDeg B_off ≥ 1`).
  have hP_comp_interval : ∀ c ∈ inactOn, (∑ v : ↥c, edgeSubsetDeg B_on v.1) ≤ 2 := by
    -- Cleaner: extract the exact entry index `lo` and exit index `hi` of `c` along `P.support`!
    intro c hc
    have hcin := (Finset.mem_filter.mp hc).1
    have hchit := (Finset.mem_filter.mp hc).2
    have hs1_not : s₁ ∉ c := fun h => by have := (Finset.mem_filter.mp hcin).2 s₁ h; omega
    have hs2_not : s₂ ∉ c := fun h => by have := (Finset.mem_filter.mp hcin).2 s₂ h; omega
    -- Convexity of `c` along `P.support`: if `i ≤ k ≤ j` and `P.support[i] ∈ c` and `P.support[j] ∈ c`, then `P.support[k] ∈ c`!
    have hconvex : ∀ (i k j : ℕ) (hi : i < P.support.length) (hk : k < P.support.length) (hj : j < P.support.length),
        i ≤ k → k ≤ j → P.support[i] ∈ c → P.support[j] ∈ c → P.support[k] ∈ c := by
      intro i k j hi hk hj hik hkj hci hcj
      let a := P.support[i]; let b := P.support[j]; let m := P.support[k]
      have hreach_F : F.Reachable a b := SimpleGraph.ConnectedComponent.exact (hci.trans hcj.symm)
      obtain ⟨qF⟩ := hreach_F
      -- `qF.toPath` lifted to `T` is the unique path from `a` to `b` in `T`, and stays in `c`!
      let qT : T.Walk a b := qF.toPath.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
      have hqT_path : qT.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
        exact qF.toPath.2.support_nodup.map (fun _ _ h => h)
      have hqT_in_c : ∀ x ∈ qT.support, x ∈ c := by
        intro x hx
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩
        have hyF : F.Reachable a y := ⟨qF.toPath.1.takeUntil y hy⟩
        exact (SimpleGraph.ConnectedComponent.sound hyF).symm.trans hci
      -- Show `m` lies on the subpath of `P` from `a` to `b`, which equals `qT`!
      have haP : a ∈ P.support := List.getElem_mem hi
      have hbP : b ∈ P.support := List.getElem_mem hj
      have hmP : m ∈ P.support := List.getElem_mem hk
      -- Using `P.support` split at `a` and `b`:
      have hlen_take : ∀ (idx : ℕ) (hidx : idx < P.support.length),
          (P.takeUntil P.support[idx] (List.getElem_mem hidx)).support.length = idx + 1 := by
        intro idx hidx
        have hsupp : P.support = (P.takeUntil P.support[idx] (List.getElem_mem hidx)).support ++
            (P.dropUntil P.support[idx] (List.getElem_mem hidx)).support.tail :=
          walk_support_take_drop P (List.getElem_mem hidx)
        have hpos : 0 < (P.takeUntil P.support[idx] (List.getElem_mem hidx)).support.length := by simp
        have hlast : (P.takeUntil P.support[idx] (List.getElem_mem hidx)).support[
            (P.takeUntil P.support[idx] (List.getElem_mem hidx)).support.length - 1]'(by omega) = P.support[idx] := by
          rw [← List.getLast_eq_getElem (by simp), SimpleGraph.Walk.getLast_support]
        have hlt : (P.takeUntil P.support[idx] (List.getElem_mem hidx)).support.length - 1 < P.support.length := by
          have hlen_eq := congrArg List.length hsupp; rw [List.length_append] at hlen_eq; omega
        have hget : P.support[(P.takeUntil P.support[idx] (List.getElem_mem hidx)).support.length - 1] = P.support[idx] := by
          have hlt_app : (P.takeUntil P.support[idx] (List.getElem_mem hidx)).support.length - 1 <
              ((P.takeUntil P.support[idx] (List.getElem_mem hidx)).support ++
                (P.dropUntil P.support[idx] (List.getElem_mem hidx)).support.tail).length := by
            rw [List.length_append]; omega
          have h1 : ((P.takeUntil P.support[idx] (List.getElem_mem hidx)).support ++
              (P.dropUntil P.support[idx] (List.getElem_mem hidx)).support.tail)[
              (P.takeUntil P.support[idx] (List.getElem_mem hidx)).support.length - 1]'hlt_app =
              (P.takeUntil P.support[idx] (List.getElem_mem hidx)).support[
                (P.takeUntil P.support[idx] (List.getElem_mem hidx)).support.length - 1]'(by omega) :=
            List.getElem_append_left (by omega)
          simpa [hsupp, hlast] using h1
        have heq := nodup_getElem_eq hP.support_nodup hlt hidx hget
        omega
      have ha_in_tb : a ∈ (P.takeUntil b hbP).support := by
        have hlen : (P.takeUntil b hbP).support.length = j + 1 := hlen_take j hj
        have hsupp : P.support = (P.takeUntil b hbP).support ++ (P.dropUntil b hbP).support.tail :=
          walk_support_take_drop P hbP
        have hlt_app : i < ((P.takeUntil b hbP).support ++ (P.dropUntil b hbP).support.tail).length := by
          rw [List.length_append]; omega
        have h1 : ((P.takeUntil b hbP).support ++ (P.dropUntil b hbP).support.tail)[i]'hlt_app =
            (P.takeUntil b hbP).support[i]'(by omega) := List.getElem_append_left (by omega)
        have hget : (P.takeUntil b hbP).support[i]'(by omega) = a := by
          rw [← h1]; simp only [← hsupp]; rfl
        rw [← hget]; exact List.getElem_mem _
      have hm_in_tb : m ∈ (P.takeUntil b hbP).support := by
        have hlen : (P.takeUntil b hbP).support.length = j + 1 := hlen_take j hj
        have hsupp : P.support = (P.takeUntil b hbP).support ++ (P.dropUntil b hbP).support.tail :=
          walk_support_take_drop P hbP
        have hlt_app : k < ((P.takeUntil b hbP).support ++ (P.dropUntil b hbP).support.tail).length := by
          rw [List.length_append]; omega
        have h1 : ((P.takeUntil b hbP).support ++ (P.dropUntil b hbP).support.tail)[k]'hlt_app =
            (P.takeUntil b hbP).support[k]'(by omega) := List.getElem_append_left (by omega)
        have hget : (P.takeUntil b hbP).support[k]'(by omega) = m := by
          rw [← h1]; simp only [← hsupp]; rfl
        rw [← hget]; exact List.getElem_mem _
      have hsub_eq : (P.takeUntil b hbP).dropUntil a ha_in_tb = qT :=
        (hT.existsUnique_path a b).unique ((hP.takeUntil hbP).dropUntil ha_in_tb) hqT_path
      have hm_in_drop : m ∈ ((P.takeUntil b hbP).dropUntil a ha_in_tb).support := by
        by_cases hki : k = i
        · have : m = a := by simp [m, a, hki]
          rw [this]; exact SimpleGraph.Walk.start_mem_support _
        · have hsupp_a : (P.takeUntil b hbP).support =
              ((P.takeUntil b hbP).takeUntil a ha_in_tb).support ++
              ((P.takeUntil b hbP).dropUntil a ha_in_tb).support.tail :=
            walk_support_take_drop (P.takeUntil b hbP) ha_in_tb
          have hta_eq : (P.takeUntil b hbP).takeUntil a ha_in_tb = P.takeUntil a haP :=
            (hT.existsUnique_path s₁ a).unique ((hP.takeUntil hbP).takeUntil ha_in_tb) (hP.takeUntil haP)
          have hm_not_ta : m ∉ (P.takeUntil a haP).support := by
            intro hm_in
            obtain ⟨t, ht, htm⟩ := List.getElem_of_mem hm_in
            have hlen_a : (P.takeUntil a haP).support.length = i + 1 := hlen_take i hi
            have hsupp_P : P.support = (P.takeUntil a haP).support ++ (P.dropUntil a haP).support.tail :=
              walk_support_take_drop P haP
            have hget := List.getElem_append_left (as := (P.takeUntil a haP).support)
              (bs := (P.dropUntil a haP).support.tail) (h := ht) (h' := by rw [List.length_append]; omega)
            have hPt : P.support[t]'(by rw [hsupp_P, List.length_append]; omega) = m := by
              simpa [hsupp_P, htm] using hget
            have heq := nodup_getElem_eq hP.support_nodup (by rw [hsupp_P, List.length_append]; omega) hk hPt
            omega
          rw [hsupp_a, hta_eq, List.mem_append] at hm_in_tb
          exact List.mem_of_mem_tail (hm_in_tb.resolve_left hm_not_ta)
      rw [hsub_eq] at hm_in_drop
      exact hqT_in_c m hm_in_drop
    -- Let `idxSet := Finset.univ.filter (fun i : Fin P.support.length => P.support[i] ∈ c)` (nonempty!).
    let idxSet : Finset (Fin P.support.length) :=
      Finset.univ.filter (fun i : Fin P.support.length => P.support[i] ∈ c)
    have hidx_ne : idxSet.Nonempty := by
      rcases hchit with ⟨v, hvP, hvc⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hvP
      exact ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc⟩⟩
    let lo := idxSet.min' hidx_ne
    let hi := idxSet.max' hidx_ne
    have hlo_c : P.support[lo] ∈ c := (Finset.mem_filter.mp (Finset.min'_mem idxSet hidx_ne)).2
    have hhi_c : P.support[hi] ∈ c := (Finset.mem_filter.mp (Finset.max'_mem idxSet hidx_ne)).2
    have hlo_pos : 0 < lo.val := by
      by_contra h0
      have hlo0 : lo.val = 0 := by omega
      have hget0 : P.support[0]'(by simp) = s₁ := by
        rw [← List.head_eq_getElem_zero]; exact SimpleGraph.Walk.head_support P
      have : P.support[lo] = s₁ := by
        have h1 : P.support[lo] = P.support[0]'(by simp) := by
          change P.support[lo.val]'lo.isLt = P.support[0]'(by simp); congr 1
        exact h1.trans hget0
      exact hs1_not (this ▸ hlo_c)
    have hhi_lt : hi.val + 1 < P.support.length := by
      by_contra hge
      have hhieq : hi.val = P.support.length - 1 := by omega
      have hgetL : P.support[P.support.length - 1]'(by simp) = s₂ := by
        rw [← List.getLast_eq_getElem (by simp)]; exact SimpleGraph.Walk.getLast_support P
      have : P.support[hi] = s₂ := by
        have h1 : P.support[hi] = P.support[P.support.length - 1]'(by simp) := by
          change P.support[hi.val]'hi.isLt = P.support[P.support.length - 1]'(by simp); congr 1
        exact h1.trans hgetL
      exact hs2_not (this ▸ hhi_c)
    -- Every edge of `P` is `s(P.support[k], P.support[k+1])` for some `k < P.length = P.support.length - 1`.
    have hP_edges_idx : ∀ e ∈ P.edges, ∃ k : ℕ, ∃ hk : k + 1 < P.support.length,
        e = s(P.support[k]'(by omega), P.support[k + 1]'hk) := by
      intro e he
      have hgen : ∀ {a b : W} (q : T.Walk a b), ∀ e ∈ q.edges,
          ∃ k : ℕ, ∃ hk : k + 1 < q.support.length,
            e = s(q.support[k]'(by omega), q.support[k + 1]'hk) := by
        intro a b q
        induction q with
        | nil => intro e he; simp at he
        | @cons u v _ huv rest ih =>
          intro e he
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he'
          · refine ⟨0, by simp, ?_⟩
            cases rest <;> simp
          · obtain ⟨k, hk, rfl⟩ := ih e he'
            exact ⟨k + 1, by simp only [SimpleGraph.Walk.support_cons, List.length_cons]; omega,
              by simp [SimpleGraph.Walk.support_cons]⟩
      exact hgen P e he
    -- Define the 2 boundary edges of `c` on `P`: `e_lo = s(P[lo - 1], P[lo])` and `e_hi = s(P[hi], P[hi + 1])`.
    let e_lo : Sym2 W := s(P.support[lo.val - 1]'(by omega), P.support[lo])
    let e_hi : Sym2 W := s(P.support[hi], P.support[hi.val + 1]'hhi_lt)
    -- Any edge `e ∈ B_on` with an endpoint `v ∈ c` has its OTHER endpoint outside `c` (since `e ∈ B` disconnects endpoints in `F = T - B`!), so `e = e_lo` (with `v = P[lo]`) or `e = e_hi` (with `v = P[hi]`)!
    have he_boundary : ∀ (v : ↥c) (e : Sym2 W), e ∈ B_on → v.1 ∈ e →
        (v.1 = P.support[lo] ∧ e = e_lo) ∨ (v.1 = P.support[hi] ∧ e = e_hi) := by
      intro v e heBon hve
      have heB : e ∈ B := hB_on_sub heBon
      have heP : e ∈ P.edges := (Finset.mem_filter.mp heBon).2
      obtain ⟨k, hk, rfl⟩ := hP_edges_idx e heP
      -- The two endpoints `a := P.support[k]` and `b := P.support[k+1]` cannot BOTH be in `c`!
      have hnot_both : ¬(P.support[k]'(by omega) ∈ c ∧ P.support[k + 1]'hk ∈ c) := by
        rintro ⟨ha, hb⟩
        have he_adj : T.Adj (P.support[k]'(by omega)) (P.support[k + 1]'hk) :=
          SimpleGraph.mem_edgeFinset.mp (hB_sub heB)
        obtain ⟨qF⟩ := SimpleGraph.ConnectedComponent.exact (ha.trans hb.symm)
        let qT : T.Walk (P.support[k]'(by omega)) (P.support[k + 1]'hk) :=
          qF.toPath.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
        have hqT_path : qT.IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
          exact qF.toPath.2.support_nodup.map (fun _ _ h => h)
        have hedge_path : (SimpleGraph.Walk.cons he_adj .nil).IsPath := by
          rw [SimpleGraph.Walk.isPath_def]; simp [T.ne_of_adj he_adj]
        have heq := (hT.existsUnique_path _ _).unique hqT_path hedge_path
        have hmem_e : s(P.support[k]'(by omega), P.support[k + 1]'hk) ∈ qT.edges := by rw [heq]; simp
        rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem_e
        rcases hmem_e with ⟨e', he', heq'⟩
        have hFedge := qF.toPath.1.edges_subset_edgeSet he'
        have hnotB : e' ∉ B := by
          rw [SimpleGraph.edgeSet_deleteEdges] at hFedge; exact hFedge.2
        have heq'' : e' = s(P.support[k]'(by omega), P.support[k + 1]'hk) := by
          simpa using heq'
        exact hnotB (heq'' ▸ heB)
      simp only [Sym2.mem_iff] at hve
      rcases hve with h1 | h2
      · -- `v.1 = P[k] ∈ c`, so `P[k+1] ∉ c`. Since `k ∈ idxSet`, `k ≤ hi`; if `k < hi`, convexity gives `P[k+1] ∈ c`, contradiction! So `k = hi`!
        have hk_in : (⟨k, by omega⟩ : Fin P.support.length) ∈ idxSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ v.2⟩
        have hk_le : k ≤ hi.val := Finset.le_max' idxSet ⟨k, by omega⟩ hk_in
        have hk_eq : k = hi.val := by
          by_contra hne
          have hkp_in : P.support[k + 1]'hk ∈ c :=
            hconvex k (k + 1) hi.val (by omega) hk hi.isLt (by omega) (by omega) (h1 ▸ v.2) hhi_c
          exact hnot_both ⟨h1 ▸ v.2, hkp_in⟩
        right
        subst hk_eq; exact ⟨h1, rfl⟩
      · -- `v.1 = P[k+1] ∈ c`, so `P[k] ∉ c`. Since `k+1 ∈ idxSet`, `lo ≤ k+1`; if `lo < k+1`, convexity gives `P[k] ∈ c`, contradiction! So `k + 1 = lo`!
        have hkp_in : (⟨k + 1, hk⟩ : Fin P.support.length) ∈ idxSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 ▸ v.2⟩
        have hlo_le : lo.val ≤ k + 1 := Finset.min'_le idxSet ⟨k + 1, hk⟩ hkp_in
        have hk_eq : k = lo.val - 1 := by
          by_contra hne
          have hk_in : P.support[k]'(by omega) ∈ c :=
            hconvex lo.val k (k + 1) lo.isLt (by omega) hk (by omega) (by omega) hlo_c (h2 ▸ v.2)
          exact hnot_both ⟨hk_in, h2 ▸ v.2⟩
        left
        have hkp_eq : k + 1 = lo.val := by omega
        have ha_eq : P.support[k]'(by omega) = P.support[lo.val - 1]'(by omega) := by congr 1
        have hb_eq : P.support[k + 1]'hk = P.support[lo] := by
          change P.support[k + 1]'hk = P.support[lo.val]'lo.isLt; congr 1
        exact ⟨h2.trans hb_eq, by dsimp only [e_lo]; rw [ha_eq, hb_eq]⟩
    -- Part (a): `∑ v : ↥c, edgeSubsetDeg B_on v.1 ≤ 2` via injection into `{0, 1}`.
    let pairs : Finset (↥c × Sym2 W) :=
      Finset.univ.biUnion (fun v : ↥c => (B_on.filter (fun e => v.1 ∈ e)).image (fun e => (v, e)))
    have hcard_p : pairs.card = ∑ v : ↥c, edgeSubsetDeg B_on v.1 := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        rfl
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro p h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    have hsub2 : pairs ⊆ {(⟨P.support[lo], hlo_c⟩, e_lo), (⟨P.support[hi], hhi_c⟩, e_hi)} := by
      intro ⟨v, e⟩ hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨v', _, himg⟩
      rcases Finset.mem_image.mp himg with ⟨e', he', heq⟩
      have hv' : v' = v := (Prod.mk.inj heq).1
      have he'' : e' = e := (Prod.mk.inj heq).2
      subst hv' he''
      rcases Finset.mem_filter.mp he' with ⟨heBon, hve⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Subtype.ext_iff]
      exact he_boundary v' e' heBon hve
    rw [← hcard_p]
    exact (Finset.card_le_card hsub2).trans Finset.card_le_two
  -- From Step 4(a): every `c ∈ inactOn` has `∑ edgeSubsetDeg B_off ≥ 1`.
  have hinactOn_ge1 : ∀ c ∈ inactOn, 1 ≤ ∑ v : ↥c, edgeSubsetDeg B_off v.1 := by
    intro c hc
    have h1 := hinact_B_ge3 c (Finset.mem_filter.mp hc).1
    have h2 := hP_comp_interval c hc
    have hsp : (∑ v : ↥c, edgeSubsetDeg B_off v.1) + (∑ v : ↥c, edgeSubsetDeg B_on v.1) =
        ∑ v : ↥c, edgeSubsetDeg B v.1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => (hdeg_split v.1).symm
    omega
  -- From Step 4(b): `inactOn.card ≤ B_on.card`!
  have hinactOn_le_Bon : inactOn.card ≤ B_on.card := by
    have hentry_ex : ∀ c : {c // c ∈ inactOn}, ∃ e ∈ B_on,
        ∃ k : ℕ, ∃ hk : k + 1 < P.support.length,
          e = s(P.support[k]'(by omega), P.support[k + 1]'hk) ∧ P.support[k + 1]'hk ∈ c.1 := by
      intro ⟨c, hc⟩
      let idxSet : Finset (Fin P.support.length) :=
        Finset.univ.filter (fun i : Fin P.support.length => P.support[i] ∈ c)
      have hidx_ne : idxSet.Nonempty := by
        rcases (Finset.mem_filter.mp hc).2 with ⟨w, hwP, hwc⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hwP
        exact ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwc⟩⟩
      let lo := idxSet.min' hidx_ne
      have hlo_c : P.support[lo] ∈ c := (Finset.mem_filter.mp (Finset.min'_mem idxSet hidx_ne)).2
      have hlo_pos : 0 < lo.val := by
        by_contra h0
        have hlo0 : lo.val = 0 := by omega
        have hget0 : P.support[0]'(by simp) = s₁ := by
          rw [← List.head_eq_getElem_zero]; exact SimpleGraph.Walk.head_support P
        have : P.support[lo] = s₁ := by
          have h1 : P.support[lo] = P.support[0]'(by simp) := by
            change P.support[lo.val]'lo.isLt = P.support[0]'(by simp); congr 1
          exact h1.trans hget0
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2 s₁ (this ▸ hlo_c); omega
      have hprev_notc : P.support[lo.val - 1]'(by omega) ∉ c := fun hm => by
        have hle := Finset.min'_le idxSet ⟨lo.val - 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        change lo.val ≤ lo.val - 1 at hle; omega
      have helo_P : s(P.support[lo.val - 1]'(by omega), P.support[lo]) ∈ P.edges := by
        have hgen2 : ∀ {a b : W} (q : T.Walk a b) (k : ℕ) (hk : k + 1 < q.support.length),
            s(q.support[k]'(by omega), q.support[k + 1]'hk) ∈ q.edges := by
          intro a b q
          induction q with
          | nil => intro k hk; simp at hk
          | @cons x y _ hxy rest ih =>
            intro k hk; cases k with
            | zero => rw [SimpleGraph.Walk.edges_cons]; cases rest <;> simp
            | succ k =>
              rw [SimpleGraph.Walk.edges_cons]
              exact List.mem_cons_of_mem _ (ih k (by simp only [SimpleGraph.Walk.support_cons, List.length_cons] at hk; omega))
        have h1 : lo.val - 1 + 1 = lo.val := by omega
        have hlo_eq : P.support[lo.val - 1 + 1]'(by omega) = P.support[lo] := by
          change P.support[lo.val - 1 + 1]'(by omega) = P.support[lo.val]'lo.isLt; congr 1
        rw [← hlo_eq]; exact hgen2 P (lo.val - 1) (by omega)
      have helo_B : s(P.support[lo.val - 1]'(by omega), P.support[lo]) ∈ B := by
        by_contra hnotB
        have hadjT : T.Adj (P.support[lo.val - 1]'(by omega)) P.support[lo] :=
          P.edges_subset_edgeSet helo_P
        have hadjF : F.Adj (P.support[lo.val - 1]'(by omega)) P.support[lo] :=
          (SimpleGraph.deleteEdges_adj ..).mpr ⟨hadjT, hnotB⟩
        exact hprev_notc ((SimpleGraph.ConnectedComponent.sound hadjF.reachable).trans hlo_c)
      have h1 : lo.val - 1 + 1 = lo.val := by omega
      have hlo_eq : P.support[lo.val - 1 + 1]'(by omega) = P.support[lo] := by
        change P.support[lo.val - 1 + 1]'(by omega) = P.support[lo.val]'lo.isLt; congr 1
      exact ⟨s(P.support[lo.val - 1]'(by omega), P.support[lo]),
        Finset.mem_filter.mpr ⟨helo_B, helo_P⟩, lo.val - 1, by omega,
        by rw [hlo_eq], by rw [hlo_eq]; exact hlo_c⟩
    choose fe hfe_Bon fk hfk_lt hfe_eq hfk_in using hentry_ex
    have hfe_inj : Function.Injective fe := by
      intro c₁ c₂ heq
      have hlt1 := hfk_lt c₁; have hlt2 := hfk_lt c₂
      have hpair : s(P.support[fk c₁]'(by omega), P.support[fk c₁ + 1]'hlt1) =
          s(P.support[fk c₂]'(by omega), P.support[fk c₂ + 1]'hlt2) :=
        (hfe_eq c₁).symm.trans (heq.trans (hfe_eq c₂))
      rw [Sym2.eq_iff] at hpair
      have hk_eq : fk c₁ = fk c₂ := by
        rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact nodup_getElem_eq hP.support_nodup (by omega) (by omega) h1
        · have e1 := nodup_getElem_eq hP.support_nodup (by omega) (by omega) h1
          have e2 := nodup_getElem_eq hP.support_nodup (by omega) (by omega) h2
          omega
      apply Subtype.ext
      have hsame_v : P.support[fk c₁ + 1]'(hfk_lt c₁) = P.support[fk c₂ + 1]'(hfk_lt c₂) := by
        congr 1; omega
      have h1 : F.connectedComponentMk (P.support[fk c₁ + 1]'(hfk_lt c₁)) = c₁.1 := hfk_in c₁
      have h2 : F.connectedComponentMk (P.support[fk c₂ + 1]'(hfk_lt c₂)) = c₂.1 := hfk_in c₂
      rw [← h1, ← h2, hsame_v]
    have hsub : Finset.univ.image fe ⊆ B_on := fun e he => by
      rcases Finset.mem_image.mp he with ⟨c, _, rfl⟩; exact hfe_Bon c
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hfe_inj, Finset.card_univ, Fintype.card_coe] at hle
  -- Step 5: Sum `edgeSubsetDeg B_off` across `actSet`, `inactOn`, `inactOff`!
  have htot_off : ∑ c : F.ConnectedComponent, ∑ v : ↥c, edgeSubsetDeg B_off v.1 = 2 * B_off.card := by
    rw [sum_over_components (F := F) (fun v => edgeSubsetDeg B_off v)]
    exact sum_edgeSubsetDeg (hB_off_sub.trans hB_sub)
  have hsplit_off : (∑ c ∈ actSet, ∑ v : ↥c, edgeSubsetDeg B_off v.1) +
      (∑ c ∈ inactOn, ∑ v : ↥c, edgeSubsetDeg B_off v.1) +
      (∑ c ∈ inactOff, ∑ v : ↥c, edgeSubsetDeg B_off v.1) = 2 * B_off.card := by
    rw [add_assoc, ← Finset.sum_union hdisj_onoff, hunion_onoff, ← Finset.sum_union hdisj_ai, hunion_ai]
    exact htot_off
  have hon_sum : inactOn.card ≤ ∑ c ∈ inactOn, ∑ v : ↥c, edgeSubsetDeg B_off v.1 := by
    calc inactOn.card = ∑ _c ∈ inactOn, 1 := by simp
      _ ≤ ∑ c ∈ inactOn, ∑ v : ↥c, edgeSubsetDeg B_off v.1 := Finset.sum_le_sum hinactOn_ge1
  have hoff_sum : 3 * inactOff.card ≤ ∑ c ∈ inactOff, ∑ v : ↥c, edgeSubsetDeg B_off v.1 := by
    calc 3 * inactOff.card = ∑ _c ∈ inactOff, 3 := by simp [mul_comm]
      _ ≤ ∑ c ∈ inactOff, ∑ v : ↥c, edgeSubsetDeg B_off v.1 := Finset.sum_le_sum hinactOff_ge3
  -- Step 6: `inactOff.card ≤ branchCount T - d`!
  have hoff_le_bd : inactOff.card ≤
      branchCount T - (Finset.univ.filter (fun w : W => 3 ≤ T.degree w ∧ w ∈ P.support)).card := by
    let rep : F.ConnectedComponent → W := fun c => c.nonempty_supp.some
    have hrep_inj : Set.InjOn rep (inactOff : Set F.ConnectedComponent) := fun c₁ _ c₂ _ h => by
      have h1 : F.connectedComponentMk (rep c₁) = c₁ := c₁.nonempty_supp.some_mem
      have h2 : F.connectedComponentMk (rep c₂) = c₂ := c₂.nonempty_supp.some_mem
      rw [← h1, ← h2, h]
    let BV_off := Finset.univ.filter (fun w : W => 3 ≤ T.degree w ∧ w ∉ P.support)
    let BV_on := Finset.univ.filter (fun w : W => 3 ≤ T.degree w ∧ w ∈ P.support)
    have hrep_sub : inactOff.image rep ⊆ BV_off := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨c, hc, rfl⟩
      have hcin := (Finset.mem_filter.mp hc).1
      have hcmiss := (Finset.mem_filter.mp hc).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hcin).2 (rep c) c.nonempty_supp.some_mem,
        fun hPmem => hcmiss (rep c) hPmem c.nonempty_supp.some_mem⟩
    have hBV_split : BV_off.card + BV_on.card = branchCount T := by
      have hd : Disjoint BV_off BV_on := by
        rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
      have hu : BV_off ∪ BV_on = Finset.univ.filter (fun w : W => 3 ≤ T.degree w) := by
        ext v; simp only [BV_off, BV_on, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [← Finset.card_union_of_disjoint hd, hu]; rfl
    have hle : inactOff.card ≤ BV_off.card := by
      rw [← Finset.card_image_of_injOn hrep_inj]; exact Finset.card_le_card hrep_sub
    change inactOff.card ≤ branchCount T - BV_on.card
    omega
  -- Combine Steps 1, 4, 5, 6!
  change 2 * B_off.card + B_on.card + F_gray.card + 4 ≤
    4 * activeCompCount T B +
      (branchCount T - (Finset.univ.filter (fun w : W => 3 ≤ T.degree w ∧ w ∈ P.support)).card)
  rw [hr_eq]
  omega

end PathDischarging

/-! ## Section 4: Contracting Gray Edges on `P`, Path-SDR to Hamilton Path, and `paper_trace` -/

section TraceableMain

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 800000 in
/-- **Contraction of gray edges on `P` + Path-SDR to Hamilton path (Draft 1, §3.3)**:
Given a base tree `bt : BaseTree G`, distinct leaves `s₁, s₂` with path `P`, and `hHuang : HuangTheorem1_1`,
if `G` has NO Hamilton path, then there exists a vertex cover `C ⊆ bt.U` with
`|C| < 2 * |B_off| + |B_on| + |F_gray| + |D|` where `B` = black edges hit by `C`, `N` = gray
edges OFF `P` hit by `C`, `F_gray ⊆ N` those touching `B`, `D = N \ F_gray`, and `B ∪ D` nonempty! -/
theorem non_traceable_gives_path_cut {G : SimpleGraph V} [DecidableRel G.Adj] (bt : BaseTree G)
    (hHuang : HuangTheorem1_1)
    {s₁ s₂ : Fin bt.n} (hs₁ : bt.T.degree s₁ = 1) (hs₂ : bt.T.degree s₂ = 1) (hs12 : s₁ ≠ s₂)
    {P : bt.T.Walk s₁ s₂} (hP : P.IsPath)
    (hnoham : ¬HasHamiltonianPath G) :
    ∃ (B F_gray D : Finset (Sym2 (Fin bt.n))) (S : Finset V),
      B ⊆ bt.E_black ∧
      F_gray ⊆ bt.E_gray ∧
      D ⊆ bt.E_gray ∧
      (∀ g ∈ F_gray, g ∉ P.edges) ∧
      (∀ g ∈ F_gray, ∃ b ∈ B, ∃ w : Fin bt.n, w ∈ g ∧ w ∈ b) ∧
      (B.Nonempty ∨ D.Nonempty) ∧
      (B = ∅ → F_gray = ∅) ∧
      IsSeparatingSet G S ∧
      (if B.Nonempty then activeCompCount bt.T B else 1) + D.card ≤ compAfterDelete G S ∧
      S.card + 1 ≤ 2 * (B \ B.filter (fun e => e ∈ P.edges)).card +
        (B.filter (fun e => e ∈ P.edges)).card + F_gray.card + 2 * D.card := by
  classical
  -- Let `G_P := bt.E_gray.filter (· ∈ P.edges)` be the gray edges on `P`.
  let G_P : Finset (Sym2 (Fin bt.n)) := bt.E_gray.filter (fun e => e ∈ P.edges)
  have hGP_sub : G_P ⊆ bt.E_gray := Finset.filter_subset _ _
  have hGP_edges : G_P ⊆ bt.T.edgeFinset := hGP_sub.trans bt.validGrayMatching.subset_edges
  -- Equivalence relation on `Fin bt.n` identifying endpoints of each edge in `G_P` (a matching!).
  let rel : Fin bt.n → Fin bt.n → Prop := fun a b => a = b ∨ s(a, b) ∈ G_P
  have hrel_equiv : Equivalence rel := by
    refine ⟨fun _ => Or.inl rfl, fun h => h.elim (fun e => Or.inl e.symm) (fun m => Or.inr (Sym2.eq_swap ▸ m)), ?_⟩
    rintro a b c (rfl | hab) (rfl | hbc)
    · exact Or.inl rfl
    · exact Or.inr hbc
    · exact Or.inr hab
    · have heq := bt.validGrayMatching.is_matching s(a, b) (hGP_sub hab) s(b, c) (hGP_sub hbc) b
        (Sym2.mem_mk_right a b) (Sym2.mem_mk_left b c)
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact (bt.T.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hGP_edges hab)) h1).elim
      · exact Or.inl h1
  let st : Setoid (Fin bt.n) := ⟨rel, hrel_equiv⟩
  let W' := Quotient st
  letI : DecidableRel st.r := fun a b => Classical.propDecidable _
  letI : DecidableEq W' := Classical.decEq W'
  let mk : Fin bt.n → W' := Quotient.mk st
  have hmk_eq : ∀ a b : Fin bt.n, mk a = mk b ↔ a = b ∨ s(a, b) ∈ G_P := fun a b => Quotient.eq'
  haveI : Fintype W' := Fintype.ofSurjective mk Quotient.mk_surjective
  -- Contracted graph `T'` on `W'`.
  let T' : SimpleGraph W' :=
    { Adj := fun x y => x ≠ y ∧ ∃ a b : Fin bt.n, mk a = x ∧ mk b = y ∧ bt.T.Adj a b
      symm := ⟨fun x y ⟨hne, a, b, ha, hb, hab⟩ => ⟨hne.symm, b, a, hb, ha, hab.symm⟩⟩
      loopless := ⟨fun x ⟨hne, _⟩ => hne rfl⟩ }
  letI : DecidableRel T'.Adj := fun x y => Classical.propDecidable _
  -- Helper: any `a ≠ b` with `mk a = mk b` are adjacent in `bt.T` via `s(a, b) ∈ G_P`.
  have hmk_adj : ∀ a b : Fin bt.n, mk a = mk b → a ≠ b → bt.T.Adj a b := fun a b h hne =>
    SimpleGraph.mem_edgeFinset.mp (hGP_edges (((hmk_eq a b).mp h).resolve_left hne))
  -- Key uniqueness: distinct edges `e₁, e₂ ∈ bt.T.edgeFinset \ G_P` map to DISTINCT edges of `T'`!
  have hmap_edge_inj : ∀ a₁ b₁ a₂ b₂ : Fin bt.n,
      bt.T.Adj a₁ b₁ → s(a₁, b₁) ∉ G_P →
      bt.T.Adj a₂ b₂ → s(a₂, b₂) ∉ G_P →
      s(mk a₁, mk b₁) = s(mk a₂, mk b₂) → s(a₁, b₁) = s(a₂, b₂) := by
    intro a₁ b₁ a₂ b₂ h1 hn1 h2 hn2 hseq
    have hmk1_ne : mk a₁ ≠ mk b₁ := fun h => hn1 (((hmk_eq a₁ b₁).mp h).resolve_left (bt.T.ne_of_adj h1))
    -- Auxiliary: if `mk a₁ = mk a₂` and `mk b₁ = mk b₂`, then `a₁ = a₂ ∧ b₁ = b₂` (else a cycle of length 3 or 4 in `bt.T`!).
    have hdir : ∀ x₁ y₁ x₂ y₂ : Fin bt.n, bt.T.Adj x₁ y₁ → bt.T.Adj x₂ y₂ →
        mk x₁ ≠ mk y₁ → mk x₁ = mk x₂ → mk y₁ = mk y₂ → x₁ = x₂ ∧ y₁ = y₂ := by
      intro x₁ y₁ x₂ y₂ hxy1 hxy2 hneq hmx hmy
      -- Build a walk from `x₁` to `y₁` via `x₁ -(if ≠) x₂ - y₂ -(if ≠) y₁` and compare with the unique path `x₁ - y₁`!
      have hdisj_xy : x₁ ≠ y₂ ∧ x₂ ≠ y₁ := ⟨fun h => hneq (h ▸ hmy.symm), fun h => hneq (hmx.trans (h ▸ rfl))⟩
      by_cases hx : x₁ = x₂ <;> by_cases hy : y₁ = y₂
      · exact ⟨hx, hy⟩
      · subst hx
        have h_y : bt.T.Adj y₁ y₂ := hmk_adj y₁ y₂ hmy hy
        exact (isTree_no_triangle bt.isTree hxy1 h_y hxy2).elim
      · subst hy
        have h_x : bt.T.Adj x₁ x₂ := hmk_adj x₁ x₂ hmx hx
        exact (isTree_no_triangle bt.isTree h_x hxy2 hxy1).elim
      · have h_x : bt.T.Adj x₁ x₂ := hmk_adj x₁ x₂ hmx hx
        have h_y : bt.T.Adj y₂ y₁ := hmk_adj y₂ y₁ hmy.symm (Ne.symm hy)
        have hpath3 : (SimpleGraph.Walk.cons h_x (.cons hxy2 (.cons h_y .nil)) : bt.T.Walk x₁ y₁).IsPath := by
          rw [SimpleGraph.Walk.isPath_def]
          simp [hx, hdisj_xy.1, bt.T.ne_of_adj hxy1, bt.T.ne_of_adj hxy2, hdisj_xy.2, Ne.symm hy]
        have hpath1 : (SimpleGraph.Walk.cons hxy1 .nil : bt.T.Walk x₁ y₁).IsPath := by
          rw [SimpleGraph.Walk.isPath_def]; simp [bt.T.ne_of_adj hxy1]
        have heq := (bt.isTree.existsUnique_path x₁ y₁).unique hpath3 hpath1
        have hlen := congrArg SimpleGraph.Walk.length heq
        simp at hlen
    rw [Sym2.eq_iff] at hseq
    rcases hseq with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · obtain ⟨rfl, rfl⟩ := hdir a₁ b₁ a₂ b₂ h1 h2 hmk1_ne hA hB; rfl
    · obtain ⟨rfl, rfl⟩ := hdir a₁ b₁ b₂ a₂ h1 h2.symm hmk1_ne hA hB; exact Sym2.eq_swap
  -- `T'` is a tree: connected + `|E(T')| + 1 = |W'|`!
  have hT'_conn : T'.Connected := by
    have : Nonempty W' := ⟨mk s₁⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    obtain ⟨b, rfl⟩ := Quotient.exists_rep y
    obtain ⟨q⟩ := bt.isTree.connected a b
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u v _ huv _ ih =>
      by_cases heq : mk u = mk v
      · dsimp only [mk] at heq; rwa [heq]
      · exact (SimpleGraph.Adj.reachable (show T'.Adj (mk u) (mk v) from ⟨heq, u, v, rfl, rfl, huv⟩)).trans ih
  have hT'_edges_eq : T'.edgeFinset = (bt.T.edgeFinset \ G_P).image (Sym2.map mk) := by
    ext e'
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · intro he'
      induction e' using Sym2.ind with
      | _ x y =>
        rcases he' with ⟨hne, a, b, rfl, rfl, hab⟩
        have hnotGP : s(a, b) ∉ G_P := fun h => hne ((hmk_eq a b).mpr (Or.inr h))
        exact ⟨s(a, b), ⟨hab, hnotGP⟩, rfl⟩
    · rintro ⟨e, ⟨heT, heNotGP⟩, rfl⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hne : mk a ≠ mk b := fun h => heNotGP (((hmk_eq a b).mp h).resolve_left (bt.T.ne_of_adj heT))
        exact ⟨hne, a, b, rfl, rfl, heT⟩
  have hT'_edges_card : T'.edgeFinset.card = bt.T.edgeFinset.card - G_P.card := by
    rw [hT'_edges_eq, Finset.card_image_of_injOn]
    · have := Finset.card_sdiff_add_card_eq_card hGP_edges; omega
    · intro e₁ he₁ e₂ he₂ heq
      rcases Finset.mem_sdiff.mp he₁ with ⟨h1T, h1N⟩
      rcases Finset.mem_sdiff.mp he₂ with ⟨h2T, h2N⟩
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          exact hmap_edge_inj a₁ b₁ a₂ b₂ (SimpleGraph.mem_edgeFinset.mp h1T) h1N
            (SimpleGraph.mem_edgeFinset.mp h2T) h2N heq
  -- Vertex count of `W'`: `|W'| + |G_P| = bt.n`!
  have hW'_card : Fintype.card W' + G_P.card = bt.n := by
    -- Partition `W'` into classes of size 2 (bijective with `G_P`) and size 1.
    let classOf (x : W') : Finset (Fin bt.n) := Finset.univ.filter (fun a => mk a = x)
    have hsum_cls : ∑ x : W', (classOf x).card = bt.n := by
      have hpart := Finset.card_eq_sum_card_fiberwise (f := mk) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      exact hpart.symm
    let pairCls : Finset W' := Finset.univ.filter (fun x : W' => (classOf x).card = 2)
    have hcls_size : ∀ x : W', (classOf x).card = if x ∈ pairCls then 2 else 1 := by
      intro x
      obtain ⟨a, rfl⟩ := Quotient.exists_rep x
      change (classOf (mk a)).card = if mk a ∈ pairCls then 2 else 1
      by_cases hex : ∃ b : Fin bt.n, s(a, b) ∈ G_P
      · obtain ⟨b, hab⟩ := hex
        have hab_ne : a ≠ b := bt.T.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hGP_edges hab))
        have hcls : classOf (mk a) = {a, b} := by
          ext c; simp only [classOf, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, hmk_eq]
          constructor
          · rintro (rfl | hca)
            · exact Or.inl rfl
            · right
              have heq := bt.validGrayMatching.is_matching s(c, a) (hGP_sub hca) s(a, b) (hGP_sub hab) a
                (Sym2.mem_mk_right c a) (Sym2.mem_mk_left a b)
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
              · exact (bt.T.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hGP_edges hca)) h1).elim
              · exact h1
          · rintro (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Sym2.eq_swap ▸ hab)
        have hc2 : (classOf (mk a)).card = 2 := by rw [hcls, Finset.card_pair hab_ne]
        simp [pairCls, hc2]
      · push Not at hex
        have hcls : classOf (mk a) = {a} := by
          ext c; simp only [classOf, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, hmk_eq]
          constructor
          · rintro (rfl | hca)
            · rfl
            · exact (hex c (Sym2.eq_swap ▸ hca)).elim
          · rintro rfl; exact Or.inl rfl
        have hc1 : (classOf (mk a)).card = 1 := by rw [hcls, Finset.card_singleton]
        simp [pairCls, hc1]
    have hpair_card : pairCls.card = G_P.card := by
      -- Bijection `G_P → pairCls` sending `e = s(a, b)` to `mk a`!
      have hrep_ex : ∀ e : {e // e ∈ G_P}, ∃ a : Fin bt.n, a ∈ e.1 := fun ⟨e, _⟩ => by
        induction e using Sym2.ind with | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
      choose ea hea using hrep_ex
      let f : {e // e ∈ G_P} → W' := fun e => mk (ea e)
      have hf_mem : ∀ e : {e // e ∈ G_P}, f e ∈ pairCls := by
        rintro ⟨e, he⟩
        have heT := SimpleGraph.mem_edgeFinset.mp (hGP_edges he)
        have hex : ∃ b : Fin bt.n, s(ea ⟨e, he⟩, b) ∈ G_P := by
          have hm := hea ⟨e, he⟩
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Sym2.mem_iff] at hm
            rcases hm with h | h
            · exact ⟨b, by rw [h]; exact he⟩
            · exact ⟨a, by rw [h, Sym2.eq_swap]; exact he⟩
        obtain ⟨b, hab⟩ := hex
        have hab_ne : ea ⟨e, he⟩ ≠ b := bt.T.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hGP_edges hab))
        have hcls_ge : 2 ≤ (classOf (f ⟨e, he⟩)).card := by
          have hsub : ({ea ⟨e, he⟩, b} : Finset (Fin bt.n)) ⊆ classOf (f ⟨e, he⟩) := by
            intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmk_eq _ _).mpr ?_⟩
            rcases hc with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Sym2.eq_swap ▸ hab)
          exact (Finset.card_pair hab_ne ▸ Finset.card_le_card hsub)
        have hsz := hcls_size (f ⟨e, he⟩)
        by_contra hnot; simp [hnot] at hsz; omega
      have hf_inj : Function.Injective f := by
        rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hfeq
        apply Subtype.ext
        rcases (hmk_eq _ _).mp hfeq with heq | hgp
        · exact bt.validGrayMatching.is_matching e₁ (hGP_sub he₁) e₂ (hGP_sub he₂) (ea ⟨e₁, he₁⟩)
            (hea ⟨e₁, he₁⟩) (heq ▸ hea ⟨e₂, he₂⟩)
        · have h1 := bt.validGrayMatching.is_matching e₁ (hGP_sub he₁) _ (hGP_sub hgp) (ea ⟨e₁, he₁⟩)
            (hea ⟨e₁, he₁⟩) (Sym2.mem_mk_left _ _)
          have h2 := bt.validGrayMatching.is_matching e₂ (hGP_sub he₂) _ (hGP_sub hgp) (ea ⟨e₂, he₂⟩)
            (hea ⟨e₂, he₂⟩) (Sym2.mem_mk_right _ _)
          exact h1.trans h2.symm
      have hf_surj : ∀ x ∈ pairCls, ∃ e : {e // e ∈ G_P}, f e = x := by
        intro x hx
        have hc2 : (classOf x).card = 2 := (Finset.mem_filter.mp hx).2
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (classOf x).card)
        have hma : mk a = x := (Finset.mem_filter.mp ha).2
        have hmb : mk b = x := (Finset.mem_filter.mp hb).2
        have hgp : s(a, b) ∈ G_P := ((hmk_eq a b).mp (hma.trans hmb.symm)).resolve_left hab
        refine ⟨⟨s(a, b), hgp⟩, ?_⟩
        have hm := hea ⟨s(a, b), hgp⟩
        simp only [Sym2.mem_iff] at hm
        rcases hm with h | h
        · dsimp only [f]; rw [h]; exact hma
        · dsimp only [f]; rw [h]; exact hmb
      have himg : Finset.univ.image f = pairCls := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨e, heq⟩ => heq ▸ hf_mem e, hf_surj x⟩
      rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe]
    have hsum2 : ∑ x : W', (classOf x).card = Fintype.card W' + pairCls.card := by
      have : ∑ x : W', (classOf x).card = ∑ x : W', (1 + if x ∈ pairCls then 1 else 0) :=
        Finset.sum_congr rfl fun x _ => by rw [hcls_size x]; split_ifs <;> omega
      rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        Finset.sum_boole, Nat.cast_id]
      simp
    omega
  have hT'_tree : T'.IsTree := by
    refine isTree_of_connected_and_card_edgeFinset hT'_conn ?_
    have hT_edges := bt.isTree.card_edgeFinset
    rw [Fintype.card_fin] at hT_edges
    have hGP_le : G_P.card ≤ bt.T.edgeFinset.card := Finset.card_le_card hGP_edges
    omega
  -- Define inverse map from `e' ∈ T'.edgeFinset` to its unique preimage `preEdge e' ∈ bt.T.edgeFinset \ G_P`.
  have hpre_ex : ∀ e' : Sym2 W', e' ∈ T'.edgeFinset →
      ∃ e ∈ bt.T.edgeFinset \ G_P, Sym2.map mk e = e' := fun e' he' => by
    rw [hT'_edges_eq] at he'; exact Finset.mem_image.mp he'
  let preEdge (e' : Sym2 W') : Sym2 (Fin bt.n) :=
    if h : e' ∈ T'.edgeFinset then (hpre_ex e' h).choose else s(s₁, s₂)
  have hpre_spec : ∀ e' : Sym2 W', (he' : e' ∈ T'.edgeFinset) →
      preEdge e' ∈ bt.T.edgeFinset \ G_P ∧ Sym2.map mk (preEdge e') = e' := fun e' he' => by
    simp only [preEdge, he', ↓reduceDIte]; exact (hpre_ex e' he').choose_spec
  have hpre_map : ∀ e ∈ bt.T.edgeFinset \ G_P, preEdge (Sym2.map mk e) = e := by
    intro e he
    have he' : Sym2.map mk e ∈ T'.edgeFinset := by
      rw [hT'_edges_eq]; exact Finset.mem_image_of_mem _ he
    obtain ⟨hmem, hmap⟩ := hpre_spec (Sym2.map mk e) he'
    rcases Finset.mem_sdiff.mp hmem with ⟨h1T, h1N⟩
    rcases Finset.mem_sdiff.mp he with ⟨h2T, h2N⟩
    generalize hpe : preEdge (Sym2.map mk e) = e₁ at h1T h1N hmap
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e using Sym2.ind with
      | _ a₂ b₂ =>
        exact hmap_edge_inj a₁ b₁ a₂ b₂ (SimpleGraph.mem_edgeFinset.mp h1T) h1N
          (SimpleGraph.mem_edgeFinset.mp h2T) h2N hmap
  -- Build the contracted `TreeHypergraphSystem T' {x : V // x ∈ bt.U \ ∅}`!
  let U0 := {x : V // x ∈ bt.U \ ∅}
  let sys' : TreeHypergraphSystem T' U0 :=
    { sub := fun x => (bt.Q x.1).image mk
      sub_nonempty := fun x => (bt.Q_nonempty x.1).image mk
      sub_conn := fun x => by
        have : Nonempty ↑(((bt.Q x.1).image mk : Finset W') : Set W') := by
          obtain ⟨w, hw⟩ := bt.Q_nonempty x.1
          exact ⟨⟨mk w, Finset.mem_coe.mpr (Finset.mem_image_of_mem mk hw)⟩⟩
        refine ⟨fun a b => ?_⟩
        rcases Finset.mem_image.mp a.2 with ⟨a₀, ha₀, hma⟩
        rcases Finset.mem_image.mp b.2 with ⟨b₀, hb₀, hmb⟩
        obtain ⟨q⟩ := bt.Q_conn x.1 ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩
        have hstep : ∀ {u v : ↑(bt.Q x.1 : Set (Fin bt.n))},
            (bt.T.induce (bt.Q x.1 : Set (Fin bt.n))).Walk u v →
            (T'.induce (((bt.Q x.1).image mk : Finset W') : Set W')).Reachable
              ⟨mk u.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem mk u.2)⟩
              ⟨mk v.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem mk v.2)⟩ := by
          intro u v r
          induction r with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons u₁ v₁ _ huv _ ih =>
            by_cases heq : mk u₁.1 = mk v₁.1
            · have hsub : (⟨mk u₁.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem mk u₁.2)⟩ :
                  ↑(((bt.Q x.1).image mk : Finset W') : Set W')) =
                  ⟨mk v₁.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem mk v₁.2)⟩ := Subtype.ext heq
              rwa [hsub]
            · exact (SimpleGraph.Adj.reachable (show (T'.induce _).Adj _ _ from
                ⟨heq, u₁.1, v₁.1, rfl, rfl, huv⟩)).trans ih
        have hr := hstep q
        have ha_eq : (⟨mk a₀, Finset.mem_coe.mpr (Finset.mem_image_of_mem mk ha₀)⟩ :
            ↑(((bt.Q x.1).image mk : Finset W') : Set W')) = a := Subtype.ext hma
        have hb_eq : (⟨mk b₀, Finset.mem_coe.mpr (Finset.mem_image_of_mem mk hb₀)⟩ :
            ↑(((bt.Q x.1).image mk : Finset W') : Set W')) = b := Subtype.ext hmb
        rwa [ha_eq, hb_eq] at hr
      edges := fun e' => if e' ∈ T'.edgeFinset then (bt.hypergraphSystem ∅).edges (preEdge e') else ∅
      edges_valid := fun e' he' h hh => by
        simp only [he', ↓reduceIte] at hh
        obtain ⟨hpre_mem, hpre_map'⟩ := hpre_spec e' he'
        have hpreT : preEdge e' ∈ bt.T.edgeFinset := (Finset.mem_sdiff.mp hpre_mem).1
        rcases (bt.hypergraphSystem ∅).edges_valid (preEdge e') hpreT h hh with
          ⟨x, rfl, hx⟩ | ⟨x, y, hxy, rfl, t, u, htu, ht, hu⟩
        · left; refine ⟨x, rfl, fun w' hw' => ?_⟩
          rw [← hpre_map'] at hw'
          rcases Sym2.mem_map.mp hw' with ⟨w, hw, rfl⟩
          exact Finset.mem_image_of_mem mk (hx w hw)
        · right; refine ⟨x, y, hxy, rfl, mk t, mk u, ?_, Finset.mem_image_of_mem mk ht,
            Finset.mem_image_of_mem mk hu⟩
          rw [← hpre_map', htu]; rfl
      loop_complete := fun e' he' x hx => by
        simp only [he', ↓reduceIte]
        obtain ⟨hpre_mem, hpre_map'⟩ := hpre_spec e' he'
        have hpreT : preEdge e' ∈ bt.T.edgeFinset := (Finset.mem_sdiff.mp hpre_mem).1
        have hpreNotGP : preEdge e' ∉ G_P := (Finset.mem_sdiff.mp hpre_mem).2
        refine (bt.hypergraphSystem ∅).loop_complete (preEdge e') hpreT x fun w hw => ?_
        -- Write `preEdge e' = s(t, u)` with `bt.T.Adj t u`, `mk t ≠ mk u`, and `mk t, mk u ∈ (bt.Q x.1).image mk`.
        generalize hpe : preEdge e' = e at hpreT hpreNotGP hpre_map' hw
        induction e using Sym2.ind with
        | _ t u =>
          have htu : bt.T.Adj t u := SimpleGraph.mem_edgeFinset.mp hpreT
          have hmkt_ne : mk t ≠ mk u := fun h => hpreNotGP (((hmk_eq t u).mp h).resolve_left (bt.T.ne_of_adj htu))
          have hmt : mk t ∈ (bt.Q x.1).image mk := hx (mk t) (by rw [← hpre_map']; exact Sym2.mem_map.mpr ⟨t, Sym2.mem_mk_left t u, rfl⟩)
          have hmu : mk u ∈ (bt.Q x.1).image mk := hx (mk u) (by rw [← hpre_map']; exact Sym2.mem_map.mpr ⟨u, Sym2.mem_mk_right t u, rfl⟩)
          rcases Finset.mem_image.mp hmt with ⟨t', ht', hmt'⟩
          rcases Finset.mem_image.mp hmu with ⟨u', hu', hmu'⟩
          -- Show both `t ∈ bt.Q x.1` and `u ∈ bt.Q x.1` by comparing the path `t' -(if ≠) t - u -(if ≠) u'` with the path inside `bt.Q x.1`!
          obtain ⟨qQ⟩ := bt.Q_conn x.1 ⟨t', ht'⟩ ⟨u', hu'⟩
          let qT : bt.T.Walk t' u' := qQ.toPath.1.map (SimpleGraph.Embedding.induce _).toHom
          have hqT_supp : qT.support = qQ.toPath.1.support.map Subtype.val :=
            SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce (bt.Q x.1 : Set (Fin bt.n))).toHom qQ.toPath.1
          have hqT_path : qT.IsPath := (SimpleGraph.Walk.isPath_def _).mpr (by
            rw [hqT_supp]; exact qQ.toPath.2.support_nodup.map Subtype.val_injective)
          have hqT_in_Q : ∀ z ∈ qT.support, z ∈ bt.Q x.1 := by
            intro z hz; rw [hqT_supp, List.mem_map] at hz
            rcases hz with ⟨z', _, rfl⟩; exact z'.2
          have hdisj1 : t' ≠ u := fun h => hmkt_ne (hmt'.symm.trans (h ▸ rfl))
          have hdisj2 : t ≠ u' := fun h => hmkt_ne ((congrArg mk h).trans hmu')
          have hdisj3 : t' ≠ u' := fun h => hmkt_ne (hmt'.symm.trans (h ▸ hmu'))
          have htu_in_qT : t ∈ qT.support ∧ u ∈ qT.support := by
            by_cases ht_eq : t' = t <;> by_cases hu_eq : u' = u
            · subst ht_eq hu_eq
              exact ⟨SimpleGraph.Walk.start_mem_support _, SimpleGraph.Walk.end_mem_support _⟩
            · subst ht_eq
              have huu' : bt.T.Adj u u' := hmk_adj u u' hmu'.symm (Ne.symm hu_eq)
              have hp2 : (SimpleGraph.Walk.cons htu (.cons huu' .nil) : bt.T.Walk t' u').IsPath := by
                rw [SimpleGraph.Walk.isPath_def]; simp [hdisj1, hdisj3, Ne.symm hu_eq]
              have heq := (bt.isTree.existsUnique_path t' u').unique hqT_path hp2
              rw [heq]; simp
            · subst hu_eq
              have ht't : bt.T.Adj t' t := hmk_adj t' t hmt' ht_eq
              have hp2 : (SimpleGraph.Walk.cons ht't (.cons htu .nil) : bt.T.Walk t' u').IsPath := by
                rw [SimpleGraph.Walk.isPath_def]; simp [ht_eq, hdisj3, bt.T.ne_of_adj htu]
              have heq := (bt.isTree.existsUnique_path t' u').unique hqT_path hp2
              rw [heq]; simp
            · have ht't : bt.T.Adj t' t := hmk_adj t' t hmt' ht_eq
              have huu' : bt.T.Adj u u' := hmk_adj u u' hmu'.symm (Ne.symm hu_eq)
              have hp3 : (SimpleGraph.Walk.cons ht't (.cons htu (.cons huu' .nil)) : bt.T.Walk t' u').IsPath := by
                rw [SimpleGraph.Walk.isPath_def]; simp [ht_eq, hdisj1, hdisj3, bt.T.ne_of_adj htu, hdisj2, Ne.symm hu_eq]
              have heq := (bt.isTree.existsUnique_path t' u').unique hqT_path hp3
              rw [heq]; simp
          simp only [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact hqT_in_Q w htu_in_qT.1
          · exact hqT_in_Q w htu_in_qT.2 }
  -- Multiplicities `q'` on `T'`: `1` on black edges of `P`, `1` on gray edges off `P`, `2` on black edges off `P`.
  let qP (e : Sym2 (Fin bt.n)) : ℕ :=
    if e ∈ P.edges then (if e ∈ bt.E_gray then 0 else 1)
    else (if e ∈ bt.E_gray then 1 else 2)
  let q' (e' : Sym2 W') : ℕ := qP (preEdge e')
  have hq'_ge1 : ∀ e' ∈ T'.edgeFinset, 1 ≤ q' e' := by
    intro e' he'
    have hnotGP : preEdge e' ∉ G_P := (Finset.mem_sdiff.mp (hpre_spec e' he').1).2
    dsimp only [q', qP]
    split_ifs with h1 h2
    · exact (hnotGP (Finset.mem_filter.mpr ⟨h2, h1⟩)).elim
    · omega
    · omega
    · omega
  -- Step A: Show `¬HasQSDR sys' q'` (because a `q'`-SDR produces a Hamilton path of `G`!).
  have hno_sdr : ¬HasQSDR sys' q' := by
    intro hsdr
    apply hnoham
    obtain ⟨M', hM'sub, hM'disj, hM'cross⟩ := hsdr
    -- Pull `M'` back to `bt.T.edgeFinset \ G_P`.
    let M (e : Sym2 (Fin bt.n)) : Finset (Finset U0) :=
      if e ∈ bt.T.edgeFinset \ G_P then M' (Sym2.map mk e) else ∅
    have hM_spec : ∀ e ∈ bt.T.edgeFinset \ G_P,
        M e ⊆ (bt.hypergraphSystem ∅).edges e ∧ (M e).card = qP e := by
      intro e he
      have he' : Sym2.map mk e ∈ T'.edgeFinset := by
        rw [hT'_edges_eq]; exact Finset.mem_image_of_mem _ he
      obtain ⟨hsub', hcard'⟩ := hM'sub (Sym2.map mk e) he'
      have hpe := hpre_map e he
      simp only [M, he, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · intro h hh
        have := hsub' hh
        simp only [sys', he', ↓reduceIte, hpe] at this
        exact this
      · rw [hcard']; dsimp only [q']; rw [hpe]
    -- Get `i₁, i₂ ∈ bt.I` with `bt.Q i₁ = {s₁}` and `bt.Q i₂ = {s₂}` (`i₁ ≠ i₂`, neither is a gray owner!).
    obtain ⟨i₁, hi₁I, hi₁Q⟩ := bt.leaf_singleton_I hs₁
    obtain ⟨i₂, hi₂I, hi₂Q⟩ := bt.leaf_singleton_I hs₂
    have hi12 : i₁ ≠ i₂ := fun h => hs12 (by
      have : ({s₁} : Finset (Fin bt.n)) = {s₂} := hi₁Q.symm.trans (h ▸ hi₂Q)
      exact Finset.singleton_injective this)
    have hi1_not_gray : ∀ e : {e // e ∈ bt.E_gray}, bt.grayOwner e ≠ i₁ := by
      intro ⟨e, heG⟩ heq
      have hdeg := bt.validGrayMatching.endpoints_deg_two e heG s₁
        ((bt.grayOwner_Q_iff ⟨e, heG⟩ s₁).mp (by rw [heq, hi₁Q]; simp))
      omega
    have hi2_not_gray : ∀ e : {e // e ∈ bt.E_gray}, bt.grayOwner e ≠ i₂ := by
      intro ⟨e, heG⟩ heq
      have hdeg := bt.validGrayMatching.endpoints_deg_two e heG s₂
        ((bt.grayOwner_Q_iff ⟨e, heG⟩ s₂).mp (by rw [heq, hi₂Q]; simp))
      omega
    -- Get the tree walk `steps` from `s₁` to `s₂` traversing `P` once and off-`P` edges twice!
    obtain ⟨P0, hP0, steps, hne, hadj, hhead, hlast, hchain, hcnt, hvisit⟩ :=
      exists_tree_path_doubleBranch_walk bt.isTree (by simpa using bt.card_ge_two) s₁ s₂
    have hP0_eq : P0 = P := (bt.isTree.existsUnique_path s₁ s₂).unique hP0 hP
    subst P0
    have hcnt_le2 : ∀ e ∈ bt.T.edgeFinset, steps.countP (fun x => decide (s(x.1, x.2) = e)) ≤ 2 := by
      intro e he; have := hcnt e he; split_ifs at this <;> omega
    have hnot_onP_of_false : ∀ i : Fin steps.length, stepIsFirst steps i = false →
        s(steps[i].1, steps[i].2) ∉ P.edges := by
      intro i hf hin
      have he : s(steps[i].1, steps[i].2) ∈ bt.T.edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr (hadj steps[i] (List.getElem_mem _))
      have h1 := hcnt _ he; rw [if_pos hin] at h1
      have ht := stepIsFirst_eq_true_of_countP_eq_one steps h1 rfl
      rw [ht] at hf; cases hf
    -- Pick total functions `h1, h2 : Sym2 (Fin bt.n) → Finset U0` (zero subtypes!).
    have hh1_ex : ∀ e : Sym2 (Fin bt.n), ∃ h : Finset U0,
        e ∈ bt.T.edgeFinset \ G_P → h ∈ M e := by
      intro e
      by_cases he : e ∈ bt.T.edgeFinset \ G_P
      · obtain ⟨_, hce⟩ := hM_spec e he
        have hpos : 0 < (M e).card := by
          rw [hce]; dsimp only [qP]
          split_ifs with h1 h2
          · exact ((Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨h2, h1⟩)).elim
          · omega
          · omega
          · omega
        obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos; exact ⟨h, fun _ => hh⟩
      · exact ⟨∅, fun h => (he h).elim⟩
    obtain ⟨h1, hh1_mem⟩ := Classical.axiomOfChoice hh1_ex
    have hh2_ex : ∀ e : Sym2 (Fin bt.n), ∃ h : Finset U0,
        e ∈ bt.T.edgeFinset → e ∉ bt.E_gray → e ∉ P.edges → h ∈ M e ∧ h ≠ h1 e := by
      intro e
      by_cases hc : e ∈ bt.T.edgeFinset ∧ e ∉ bt.E_gray ∧ e ∉ P.edges
      · have heS : e ∈ bt.T.edgeFinset \ G_P := Finset.mem_sdiff.mpr ⟨hc.1, fun hg => hc.2.1 (hGP_sub hg)⟩
        obtain ⟨_, hce⟩ := hM_spec e heS
        have hgt1 : 1 < (M e).card := by rw [hce]; dsimp only [qP]; simp [hc.2.1, hc.2.2]
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
        by_cases ha1 : a = h1 e
        · exact ⟨b, fun _ _ _ => ⟨hb, fun h => hab (ha1.trans h.symm)⟩⟩
        · exact ⟨a, fun _ _ _ => ⟨ha, ha1⟩⟩
      · exact ⟨∅, fun h1' h2' h3' => (hc ⟨h1', h2', h3'⟩).elim⟩
    obtain ⟨h2, hh2_spec⟩ := Classical.axiomOfChoice hh2_ex
    -- Choose blocks directly with pure-Prop `Or` provenance (zero subtypes/dite!).
    have hstep_ex : ∀ i : Fin steps.length,
        ∃ (L : List V) (hneL : L ≠ []),
          L.Nodup ∧ L.IsChain G.Adj ∧
          steps[i].1 ∈ bt.Q (L.head hneL) ∧ steps[i].2 ∈ bt.Q (L.getLast hneL) ∧
          ((∃ eg : {e // e ∈ bt.E_gray}, eg.1 = s(steps[i].1, steps[i].2) ∧
              (eg.1 ∈ P.edges ∨ stepIsFirst steps i = false) ∧ L = [bt.grayOwner eg]) ∨
           (∃ (heS : s(steps[i].1, steps[i].2) ∈ bt.T.edgeFinset \ G_P) (hh : Finset U0),
              hh ∈ M s(steps[i].1, steps[i].2) ∧
              (stepIsFirst steps i = true → hh = h1 s(steps[i].1, steps[i].2)) ∧
              (stepIsFirst steps i = false → s(steps[i].1, steps[i].2) ∉ bt.E_gray ∧
                hh = h2 s(steps[i].1, steps[i].2)) ∧
              ∀ x ∈ L, ∃ hx : x ∈ bt.U \ ∅, ⟨x, hx⟩ ∈ hh)) := by
      intro i
      have hab : bt.T.Adj steps[i].1 steps[i].2 := hadj steps[i] (List.getElem_mem _)
      have he : s(steps[i].1, steps[i].2) ∈ bt.T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
      by_cases hG : s(steps[i].1, steps[i].2) ∈ bt.E_gray ∧
          (s(steps[i].1, steps[i].2) ∈ P.edges ∨ stepIsFirst steps i = false)
      · refine ⟨[bt.grayOwner ⟨_, hG.1⟩], by simp, List.nodup_singleton _, List.isChain_singleton _,
          (bt.grayOwner_Q_iff ⟨_, hG.1⟩ steps[i].1).mpr (Sym2.mem_mk_left _ _),
          (bt.grayOwner_Q_iff ⟨_, hG.1⟩ steps[i].2).mpr (Sym2.mem_mk_right _ _),
          Or.inl ⟨⟨_, hG.1⟩, rfl, hG.2, rfl⟩⟩
      · have heS : s(steps[i].1, steps[i].2) ∈ bt.T.edgeFinset \ G_P :=
          Finset.mem_sdiff.mpr ⟨he, fun hg => hG ⟨(Finset.mem_filter.mp hg).1, Or.inl (Finset.mem_filter.mp hg).2⟩⟩
        by_cases hf : stepIsFirst steps i = true
        · obtain ⟨L, hneL, hnod, hch, hhd, hlt, hmem⟩ :=
            hyperedge_to_block bt ∅ hab ((hM_spec _ heS).1 (hh1_mem _ heS))
          exact ⟨L, hneL, hnod, hch, hhd, hlt, Or.inr ⟨heS, h1 _, hh1_mem _ heS,
            fun _ => rfl, fun h => (by rw [hf] at h; cases h), hmem⟩⟩
        · have hff : stepIsFirst steps i = false := Bool.eq_false_iff.mpr hf
          have hng : s(steps[i].1, steps[i].2) ∉ bt.E_gray := fun hg => hG ⟨hg, Or.inr hff⟩
          have hnp : s(steps[i].1, steps[i].2) ∉ P.edges := hnot_onP_of_false i hff
          obtain ⟨L, hneL, hnod, hch, hhd, hlt, hmem⟩ :=
            hyperedge_to_block bt ∅ hab ((hM_spec _ heS).1 (hh2_spec _ he hng hnp).1)
          exact ⟨L, hneL, hnod, hch, hhd, hlt, Or.inr ⟨heS, h2 _, (hh2_spec _ he hng hnp).1,
            fun h => (hf h).elim, fun _ => ⟨hng, rfl⟩, hmem⟩⟩
    choose blocks hblk_ne hblk_nodup hblk_chain hblk_head hblk_last hblk_prov using hstep_ex
    have hblk_disj : ∀ i j : Fin steps.length, i ≠ j → ∀ x ∈ blocks i, x ∉ blocks j := by
      intro i j hij x hxi hxj
      have hei : s(steps[i].1, steps[i].2) ∈ bt.T.edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr (hadj steps[i] (List.getElem_mem _))
      have hej : s(steps[j].1, steps[j].2) ∈ bt.T.edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr (hadj steps[j] (List.getElem_mem _))
      rcases hblk_prov i with ⟨egi, hegi, hci, hbi⟩ | ⟨heiS, hhi, hhiM, hhi1, hhi2, hbi⟩ <;>
        rcases hblk_prov j with ⟨egj, hegj, hcj, hbj⟩ | ⟨hejS, hhj, hhjM, hhj1, hhj2, hbj⟩
      · rw [hbi, List.mem_singleton] at hxi; rw [hbj, List.mem_singleton] at hxj
        have heq_eg : egi = egj := bt.grayOwner_injective (hxi.symm.trans hxj)
        have he_eq : s(steps[i].1, steps[i].2) = s(steps[j].1, steps[j].2) :=
          hegi.symm.trans ((congrArg Subtype.val heq_eg).trans hegj)
        rcases hci with hinP | hfi
        · have h1 := hcnt _ hei; rw [if_pos (hegi ▸ hinP)] at h1
          have ht1 := stepIsFirst_eq_true_of_countP_eq_one steps h1 rfl
          have ht2 := stepIsFirst_eq_true_of_countP_eq_one steps h1 he_eq.symm
          exact stepIsFirst_ne_of_countP_le_two steps (by omega) hij rfl he_eq.symm (ht1.trans ht2.symm)
        · rcases hcj with hjnP | hfj
          · have h1 := hcnt _ hej; rw [if_pos (hegj ▸ hjnP)] at h1
            have ht1 := stepIsFirst_eq_true_of_countP_eq_one steps h1 he_eq
            have ht2 := stepIsFirst_eq_true_of_countP_eq_one steps h1 rfl
            exact stepIsFirst_ne_of_countP_le_two steps (by omega) hij he_eq rfl (ht1.trans ht2.symm)
          · exact stepIsFirst_ne_of_countP_le_two steps (hcnt_le2 _ hei) hij rfl he_eq.symm (hfi.trans hfj.symm)
      · rw [hbi, List.mem_singleton] at hxi
        obtain ⟨hxU, _⟩ := hbj x hxj
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxU).1).2 (hxi ▸ bt.grayOwner_mem_I egi)
      · rw [hbj, List.mem_singleton] at hxj
        obtain ⟨hxU, _⟩ := hbi x hxi
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxU).1).2 (hxj ▸ bt.grayOwner_mem_I egj)
      · obtain ⟨hxU, hmem_i⟩ := hbi x hxi
        obtain ⟨hxU', hmem_j⟩ := hbj x hxj
        have hei' : Sym2.map mk s(steps[i].1, steps[i].2) ∈ T'.edgeFinset := by
          rw [hT'_edges_eq]; exact Finset.mem_image_of_mem _ heiS
        have hej' : Sym2.map mk s(steps[j].1, steps[j].2) ∈ T'.edgeFinset := by
          rw [hT'_edges_eq]; exact Finset.mem_image_of_mem _ hejS
        have hhi_M' : hhi ∈ M' (Sym2.map mk s(steps[i].1, steps[i].2)) := by
          dsimp only [M] at hhiM; rwa [if_pos heiS] at hhiM
        have hhj_M' : hhj ∈ M' (Sym2.map mk s(steps[j].1, steps[j].2)) := by
          dsimp only [M] at hhjM; rwa [if_pos hejS] at hhjM
        by_cases heq : s(steps[i].1, steps[i].2) = s(steps[j].1, steps[j].2)
        · have hne_f := stepIsFirst_ne_of_countP_le_two steps (hcnt_le2 _ hei) hij rfl heq.symm
          have hne_h : hhi ≠ hhj := by
            by_cases hfi : stepIsFirst steps i = true <;> by_cases hfj : stepIsFirst steps j = true
            · exact (hne_f (hfi.trans hfj.symm)).elim
            · have hfj' : stepIsFirst steps j = false := Bool.eq_false_iff.mpr hfj
              have h1i := hhi1 hfi
              obtain ⟨hng, h1j⟩ := hhj2 hfj'
              rw [h1i, h1j, heq]; exact (hh2_spec _ hej hng (hnot_onP_of_false j hfj')).2.symm
            · have hfi' : stepIsFirst steps i = false := Bool.eq_false_iff.mpr hfi
              obtain ⟨hng, h1i⟩ := hhi2 hfi'
              have h1j := hhj1 hfj
              rw [h1i, h1j, ← heq]; exact (hh2_spec _ hei hng (hnot_onP_of_false i hfi')).2
            · exact (hne_f ((Bool.eq_false_iff.mpr hfi).trans (Bool.eq_false_iff.mpr hfj).symm)).elim
          exact Finset.disjoint_left.mp (hM'disj _ hei' hhi_M' (heq ▸ hhj_M') hne_h) hmem_i hmem_j
        · have hne' : Sym2.map mk s(steps[i].1, steps[i].2) ≠ Sym2.map mk s(steps[j].1, steps[j].2) := fun h => heq (by
            have h1 := hpre_map _ heiS; have h2 := hpre_map _ hejS; rw [← h1, h, h2])
          exact Finset.disjoint_left.mp (hM'cross _ hei' _ hej' hne' hhi hhi_M' hhj hhj_M') hmem_i hmem_j
    have hi_not_blk : ∀ (w : V), w ∈ bt.I → (∀ e : {e // e ∈ bt.E_gray}, bt.grayOwner e ≠ w) →
        ∀ i : Fin steps.length, w ∉ blocks i := by
      intro w hwI hnotg i hwi
      rcases hblk_prov i with ⟨eg, _, _, hbi⟩ | ⟨_, _, _, _, _, hbi⟩
      · rw [hbi, List.mem_singleton] at hwi
        exact hnotg eg hwi.symm
      · obtain ⟨hwU, _⟩ := hbi w hwi
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hwU).1).2 hwI
    exact ⟨i₁, i₂, splice_blocks_into_hamPath bt hi12 (by rw [hi₁Q]; simp) (by rw [hi₂Q]; simp)
      steps hne hhead hlast hchain hvisit blocks hblk_ne hblk_nodup hblk_chain hblk_head hblk_last
      hblk_disj (hi_not_blk i₁ hi₁I hi1_not_gray) (hi_not_blk i₂ hi₂I hi2_not_gray)⟩
  -- Step B: By `hHuang` on `(T', sys', q')`, some `F₀' ⊆ T'.edgeFinset` fails the matching condition!
  have hfail : ∃ F₀' : Finset (Sym2 W'), F₀' ⊆ T'.edgeFinset ∧
      ¬HasMatchingOfSize (sys'.unionEdges F₀') (∑ e' ∈ F₀', q' e') := by
    by_contra hall; push Not at hall
    exact hno_sdr (hHuang.apply hT'_tree sys' q' hq'_ge1 hall)
  obtain ⟨F₀', hF₀'_sub, hno⟩ := hfail
  have hF₀'_ne : F₀'.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hno ⟨∅, Finset.empty_subset _, by simp [hemp], by simp⟩
  obtain ⟨C₀, hC₀_lt, hC₀_cov⟩ := hall_failure_vertex_cover hT'_tree sys' hF₀'_sub hno
  let C : Finset V := C₀.image Subtype.val
  have hCU : C ⊆ bt.U := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact (Finset.mem_sdiff.mp a.2).1
  have hC_card : C.card = C₀.card := Finset.card_image_of_injective _ Subtype.val_injective
  let F₀ : Finset (Sym2 (Fin bt.n)) := F₀'.image preEdge
  have hF₀_sub : F₀ ⊆ bt.T.edgeFinset \ G_P := fun e he => by
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩; exact (hpre_spec e' (hF₀'_sub he')).1
  have hF₀_ne : F₀.Nonempty := hF₀'_ne.image preEdge
  have hpre_inj : Set.InjOn preEdge (F₀' : Set (Sym2 W')) := fun e₁ h1 e₂ h2 heq => by
    have m1 := (hpre_spec e₁ (hF₀'_sub h1)).2
    have m2 := (hpre_spec e₂ (hF₀'_sub h2)).2
    rw [← m1, heq, m2]
  have hq_sum_eq : ∑ e' ∈ F₀', q' e' = ∑ e ∈ F₀, qP e := by
    dsimp only [F₀, q']; exact (Finset.sum_image hpre_inj).symm
  have hC_hit_F0 : ∀ e ∈ F₀, ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C := by
    intro e heF₀ h hh
    rcases Finset.mem_image.mp heF₀ with ⟨e', he', rfl⟩
    have hh' : h ∈ sys'.edges e' := by simp [sys', hF₀'_sub he', hh]
    have hnd := hC₀_cov h (Finset.mem_biUnion.mpr ⟨e', he', hh'⟩)
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨a, haC₀, hah⟩
    exact ⟨a, hah, Finset.mem_image_of_mem Subtype.val haC₀⟩
  -- Define `B`, `N` (gray OFF `P`), `F_gray`, `D`!
  let B : Finset (Sym2 (Fin bt.n)) :=
    bt.E_black.filter (fun e => ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C)
  let N : Finset (Sym2 (Fin bt.n)) :=
    (bt.E_gray \ G_P).filter (fun e => ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C)
  let F_gray : Finset (Sym2 (Fin bt.n)) :=
    N.filter (fun g => ∃ b ∈ B, ∃ w : Fin bt.n, w ∈ g ∧ w ∈ b)
  let D : Finset (Sym2 (Fin bt.n)) := N \ F_gray
  have hB_sub : B ⊆ bt.E_black := Finset.filter_subset _ _
  have hN_sub_diff : N ⊆ bt.E_gray \ G_P := Finset.filter_subset _ _
  have hN_sub_gray : N ⊆ bt.E_gray := hN_sub_diff.trans Finset.sdiff_subset
  have hFg_sub_N : F_gray ⊆ N := Finset.filter_subset _ _
  have hD_sub_N : D ⊆ N := Finset.sdiff_subset
  have hD_sub_gray : D ⊆ bt.E_gray := hD_sub_N.trans hN_sub_gray
  have hFg_offP : ∀ g ∈ F_gray, g ∉ P.edges := fun g hg hPmem => by
    have hgN := hN_sub_diff (hFg_sub_N hg)
    exact (Finset.mem_sdiff.mp hgN).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hgN).1, hPmem⟩)
  have hF₀_sub_BN : F₀ ⊆ B ∪ N := by
    intro e heF₀
    rcases Finset.mem_sdiff.mp (hF₀_sub heF₀) with ⟨heT, heNotGP⟩
    by_cases hg : e ∈ bt.E_gray
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hg, heNotGP⟩, hC_hit_F0 e heF₀⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heT, hg⟩, hC_hit_F0 e heF₀⟩)
  have hBN_disj : Disjoint B N := by
    rw [Finset.disjoint_left]; intro e hB hN
    exact (Finset.mem_sdiff.mp (hB_sub hB)).2 (hN_sub_gray hN)
  let B_on := B.filter (fun e => e ∈ P.edges)
  let B_off := B \ B_on
  have hqP_sum_le : ∑ e ∈ F₀, qP e ≤ 2 * B_off.card + B_on.card + F_gray.card + D.card := by
    have hle : ∑ e ∈ F₀, qP e ≤ ∑ e ∈ B ∪ N, qP e := Finset.sum_le_sum_of_subset hF₀_sub_BN
    rw [Finset.sum_union hBN_disj] at hle
    have hB_disj : Disjoint B_off B_on := Finset.sdiff_disjoint
    have hB_un : B_off ∪ B_on = B := Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
    have hBsum : ∑ e ∈ B, qP e = 2 * B_off.card + B_on.card := by
      rw [← hB_un, Finset.sum_union hB_disj]
      have h1 : ∑ e ∈ B_off, qP e = 2 * B_off.card := by
        have : ∀ e ∈ B_off, qP e = 2 := fun e he => by
          have hB' := hB_sub (Finset.mem_sdiff.mp he).1
          have hnotP : e ∉ P.edges := fun hp =>
            (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1, hp⟩)
          dsimp only [qP]; rw [if_neg hnotP, if_neg (Finset.mem_sdiff.mp hB').2]
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ e ∈ B_on, qP e = B_on.card := by
        have : ∀ e ∈ B_on, qP e = 1 := fun e he => by
          have hB' := hB_sub (Finset.mem_filter.mp he).1
          dsimp only [qP]; rw [if_pos (Finset.mem_filter.mp he).2, if_neg (Finset.mem_sdiff.mp hB').2]
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
      rw [h1, h2]
    have hNsum : ∑ e ∈ N, qP e = N.card := by
      have : ∀ e ∈ N, qP e = 1 := fun e he => by
        have hdiff := hN_sub_diff he
        have hnotP : e ∉ P.edges := fun hp =>
          (Finset.mem_sdiff.mp hdiff).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hdiff).1, hp⟩)
        dsimp only [qP]; rw [if_neg hnotP, if_pos (Finset.mem_sdiff.mp hdiff).1]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    have hNsp : D.card + F_gray.card = N.card := Finset.card_sdiff_add_card_eq_card hFg_sub_N
    omega
  have hB_def : ∀ e ∈ bt.E_black, e ∈ B ↔
      ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C := fun e he => by simp [B, he]
  have hD_hit : ∀ e ∈ D, ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C := fun e he =>
    (Finset.mem_filter.mp (hD_sub_N he)).2
  have hD_disj_B : ∀ d ∈ D, ∀ b ∈ B, ∀ w : Fin bt.n, w ∈ d → w ∉ b := fun d hd b hb w hwd hwb =>
    (Finset.mem_sdiff.mp hd).2 (Finset.mem_filter.mpr ⟨hD_sub_N hd, b, hb, w, hwd, hwb⟩)
  obtain ⟨hS_card, hS_comp⟩ :=
    hall_separating_set_components bt hCU hB_sub hB_def hD_sub_gray hD_hit hD_disj_B
  let D_owners : Finset V := (D.attach).image (fun d => bt.grayOwner ⟨d.1, hD_sub_gray d.2⟩)
  let S : Finset V := C ∪ D_owners
  change S.card = C.card + D.card at hS_card
  change activeCompCount bt.T B + D.card ≤ compAfterDelete G S at hS_comp
  have hFg_emp : B = ∅ → F_gray = ∅ := fun hBe => by ext g; simp [F_gray, hBe]
  have hne_BD : B.Nonempty ∨ D.Nonempty := by
    by_cases hB : B.Nonempty
    · exact Or.inl hB
    · right
      have hBe := Finset.not_nonempty_iff_eq_empty.mp hB
      have hDeq : D = N := by simp [D, hFg_emp hBe]
      obtain ⟨e, heF₀⟩ := hF₀_ne
      have heBN := hF₀_sub_BN heF₀
      rw [hBe, Finset.empty_union, ← hDeq] at heBN
      exact ⟨e, heBN⟩
  have hsep_S : IsSeparatingSet G S := by
    unfold IsSeparatingSet
    by_cases hB : B.Nonempty
    · have h11 := theorem1_1_core_tree_discharging bt.isTree (by simpa using bt.card_ge_two)
        bt.validGrayMatching (hB_sub.trans Finset.sdiff_subset) hB
        (hFg_sub_N.trans hN_sub_gray) (fun g hg => (Finset.mem_filter.mp hg).2)
      dsimp only at h11; have := h11.1; omega
    · have hBe := Finset.not_nonempty_iff_eq_empty.mp hB
      have hD_pos := (hne_BD.resolve_left hB).card_pos
      have hact1 : activeCompCount bt.T B = 1 := by
        rw [hBe]; exact activeCompCount_empty bt.isTree (by simpa using bt.card_ge_two)
      omega
  refine ⟨B, F_gray, D, S, hB_sub, hFg_sub_N.trans hN_sub_gray, hD_sub_gray, hFg_offP,
    fun g hg => (Finset.mem_filter.mp hg).2, hne_BD, hFg_emp, hsep_S, ?_, ?_⟩
  · by_cases hB : B.Nonempty
    · simp only [hB, ↓reduceIte]; exact hS_comp
    · have hBe := Finset.not_nonempty_iff_eq_empty.mp hB
      have hact1 : activeCompCount bt.T B = 1 := by
        rw [hBe]; exact activeCompCount_empty bt.isTree (by simpa using bt.card_ge_two)
      simp only [hB, ↓reduceIte]; omega
  · dsimp only [B_off, B_on] at hqP_sum_le
    omega

/-- **Main Theorem `thm:trace` (Complete End-to-End Traceable Chordal Leafage Theorem)**,
parameterized ONLY by the atomic external citation `HuangTheorem1_1` (`arXiv:2608.10193v2`,
Theorem 1.1) with ZERO unformalized chordal/tree/contraction/discharging glue:

Let `G` be a finite graph on `n ≥ 1` vertices admitting a tree representation `rep : TreeRep G T₀`
whose host tree `T₀` has `L = leafCount T₀` leaves. Then:
- **(i)** If `G` is `4`-tough and `L ≤ 11`, then `G` has a Hamilton path.
- **(ii)** If `L ≥ 12` and `G` is `t`-tough with `t > 5 - 7 / (L - 5)`, then `G` has a Hamilton path. -/
theorem paper_trace {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T₀ : SimpleGraph W} [DecidableRel T₀.Adj]
    (hHuang : HuangTheorem1_1)
    (rep : TreeRep G T₀) (hcard : 1 ≤ Fintype.card V) :
    (IsTough G 4 → leafCount T₀ ≤ 11 → HasHamiltonianPath G) ∧
    (∀ t : ℚ, 12 ≤ leafCount T₀ → 5 - (7 : ℚ) / ((leafCount T₀ : ℚ) - 5) < t → IsTough G t →
      HasHamiltonianPath G) := by
  by_cases hcomp : ∀ x y : V, x ≠ y → G.Adj x y
  · exact ⟨fun _ _ => hasHamiltonianPath_of_complete hcard hcomp,
      fun _ _ _ _ => hasHamiltonianPath_of_complete hcard hcomp⟩
  · have hnc : ∃ x y : V, x ≠ y ∧ ¬G.Adj x y := by push Not at hcomp; exact hcomp
    obtain ⟨bt, hleaf_le, _⟩ := exists_baseTree rep hnc
    have hcard_bt : 2 ≤ Fintype.card (Fin bt.n) := by simpa using bt.card_ge_two
    obtain ⟨s₁, s₂, P, hs₁, hs₂, hs12, hP, hbd_off⟩ := exists_leaf_path_branch_bound bt.isTree hcard_bt
    let d := (Finset.univ.filter (fun w : Fin bt.n => 3 ≤ bt.T.degree w ∧ w ∈ P.support)).card
    -- From `hbd_off` and `leafCount bt.T ≤ leafCount T₀`:
    -- - if `leafCount T₀ ≤ 11`, then `branchCount bt.T - d ≤ 4`;
    -- - if `12 ≤ leafCount T₀`, then `branchCount bt.T - d ≤ leafCount T₀ - 7`!
    have hoff_le_4 : leafCount T₀ ≤ 11 → branchCount bt.T - d ≤ 4 := fun hL11 => by
      dsimp only [d] at hbd_off ⊢
      rcases hbd_off with h | h | h <;> omega
    have hoff_le_L7 : 12 ≤ leafCount T₀ → branchCount bt.T - d ≤ leafCount T₀ - 7 := fun hL12 => by
      dsimp only [d] at hbd_off ⊢
      rcases hbd_off with h | h | h <;> omega
    refine ⟨?_, ?_⟩
    · -- Part (i): `4`-tough & `L ≤ 11`.
      intro ht4 hL11
      by_contra hnoham
      obtain ⟨B, F_gray, D, S, hB_sub, hFg_sub, _, hFg_off, hFg_touch, hne_BD, hFg_emp, hsep_S,
        hcomp_lb, hcut_ub⟩ := non_traceable_gives_path_cut bt hHuang hs₁ hs₂ hs12 hP hnoham
      have hS_ge : (4 : ℚ) * (compAfterDelete G S : ℚ) ≤ (S.card : ℚ) := ht4 S hsep_S
      have hS_nat : 4 * compAfterDelete G S ≤ S.card := by exact_mod_cast hS_ge
      by_cases hB : B.Nonempty
      · have hpd := path_discharging_ineq bt.isTree hcard_bt bt.validGrayMatching
          (hB_sub.trans Finset.sdiff_subset) hB hFg_sub hFg_touch hs₁ hs₂ hP hFg_off
        dsimp only at hpd
        simp only [hB, ↓reduceIte] at hcomp_lb
        have h4 := hoff_le_4 hL11
        change branchCount bt.T - d ≤ 4 at h4
        omega
      · have hBe := Finset.not_nonempty_iff_eq_empty.mp hB
        have hFe := hFg_emp hBe
        simp only [hB, ↓reduceIte] at hcomp_lb
        rw [hBe, hFe] at hcut_ub
        simp only [Finset.empty_sdiff, Finset.filter_empty, Finset.card_empty] at hcut_ub
        omega
    · -- Part (ii): `L ≥ 12` & `τ > 5 - 7 / (L - 5)`.
      intro t hL12 ht htough
      by_contra hnoham
      obtain ⟨B, F_gray, D, S, hB_sub, hFg_sub, _, hFg_off, hFg_touch, hne_BD, hFg_emp, hsep_S,
        hcomp_lb, hcut_ub⟩ := non_traceable_gives_path_cut bt hHuang hs₁ hs₂ hs12 hP hnoham
      let L := leafCount T₀
      have hL5_pos : (0 : ℚ) < (L : ℚ) - 5 := by
        have : (12 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL12
        linarith
      have ht4 : (4 : ℚ) < t := by
        have h7 : (7 : ℚ) / ((L : ℚ) - 5) ≤ 1 := by
          rw [div_le_one hL5_pos]
          have : (12 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL12
          linarith
        linarith
      have hc_ge2 : (2 : ℚ) ≤ (compAfterDelete G S : ℚ) := by exact_mod_cast hsep_S
      have hc_pos : (0 : ℚ) < (compAfterDelete G S : ℚ) := by linarith
      have hS_ge : t * (compAfterDelete G S : ℚ) ≤ (S.card : ℚ) := htough S hsep_S
      have hS_strict : (5 - (7 : ℚ) / ((L : ℚ) - 5)) * (compAfterDelete G S : ℚ) < (S.card : ℚ) :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right ht hc_pos) hS_ge
      by_cases hB : B.Nonempty
      · simp only [hB, ↓reduceIte] at hcomp_lb
        -- Bound 1 (`5c - 7`): from Theorem 1.1 since `Q^P ≤ 2|B| + |F_gray|`!
        have h11 := theorem1_1_core_tree_discharging bt.isTree hcard_bt bt.validGrayMatching
          (hB_sub.trans Finset.sdiff_subset) hB hFg_sub hFg_touch
        dsimp only at h11
        have hB_split : (B \ B.filter (fun e => e ∈ P.edges)).card +
            (B.filter (fun e => e ∈ P.edges)).card = B.card :=
          Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
        have h5c : S.card + 7 ≤ 5 * compAfterDelete G S := by omega
        -- Bound 2 (`4c + L - 12`): from `path_discharging_ineq` + `hoff_le_L7`!
        have hpd := path_discharging_ineq bt.isTree hcard_bt bt.validGrayMatching
          (hB_sub.trans Finset.sdiff_subset) hB hFg_sub hFg_touch hs₁ hs₂ hP hFg_off
        dsimp only at hpd
        have hL7 := hoff_le_L7 hL12
        change branchCount bt.T - d ≤ L - 7 at hL7
        have h4cL : S.card + 12 ≤ 4 * compAfterDelete G S + L := by omega
        -- Combine `S.card ≤ min(5c - 7, 4c + L - 12)` against `(5 - 7/(L-5)) * c < S.card`!
        have hc_q : (compAfterDelete G S : ℚ) * (5 * ((L : ℚ) - 5) - 7) <
            (S.card : ℚ) * ((L : ℚ) - 5) := by
          have hmul := mul_lt_mul_of_pos_right hS_strict hL5_pos
          have hne0 : (L : ℚ) - 5 ≠ 0 := ne_of_gt hL5_pos
          have hlhs : (5 - 7 / ((L : ℚ) - 5)) * (compAfterDelete G S : ℚ) * ((L : ℚ) - 5) =
              (compAfterDelete G S : ℚ) * (5 * ((L : ℚ) - 5) - 7) := by
            field_simp [hne0]
          linarith
        by_cases hcL : compAfterDelete G S ≤ L - 5
        · have h5q : (S.card : ℚ) + 7 ≤ 5 * (compAfterDelete G S : ℚ) := by exact_mod_cast h5c
          have hcLq : (compAfterDelete G S : ℚ) ≤ (L : ℚ) - 5 := by
            have : compAfterDelete G S + 5 ≤ L := by omega
            have hq : (compAfterDelete G S : ℚ) + 5 ≤ (L : ℚ) := by exact_mod_cast this
            linarith
          have h1 := mul_le_mul_of_nonneg_right
            (by linarith : (S.card : ℚ) ≤ 5 * (compAfterDelete G S : ℚ) - 7) (le_of_lt hL5_pos)
          have hid : (compAfterDelete G S : ℚ) * (5 * ((L : ℚ) - 5) - 7) -
              (5 * (compAfterDelete G S : ℚ) - 7) * ((L : ℚ) - 5) =
              7 * (((L : ℚ) - 5) - (compAfterDelete G S : ℚ)) := by ring
          linarith
        · have hLcq : (L : ℚ) - 5 ≤ (compAfterDelete G S : ℚ) := by
            have : L ≤ compAfterDelete G S + 5 := by omega
            have hq : (L : ℚ) ≤ (compAfterDelete G S : ℚ) + 5 := by exact_mod_cast this
            linarith
          have h4q : (S.card : ℚ) + 12 ≤ 4 * (compAfterDelete G S : ℚ) + (L : ℚ) := by
            exact_mod_cast h4cL
          have hL12q : (12 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL12
          have h1 := mul_le_mul_of_nonneg_right
            (by linarith : (S.card : ℚ) ≤ 4 * (compAfterDelete G S : ℚ) + (L : ℚ) - 12) (le_of_lt hL5_pos)
          have hnonneg : (0 : ℚ) ≤ ((compAfterDelete G S : ℚ) - ((L : ℚ) - 5)) * ((L : ℚ) - 12) :=
            mul_nonneg (by linarith) (by linarith)
          have hid : (compAfterDelete G S : ℚ) * (5 * ((L : ℚ) - 5) - 7) -
              (4 * (compAfterDelete G S : ℚ) + (L : ℚ) - 12) * ((L : ℚ) - 5) =
              ((compAfterDelete G S : ℚ) - ((L : ℚ) - 5)) * ((L : ℚ) - 12) := by ring
          linarith
      · have hBe := Finset.not_nonempty_iff_eq_empty.mp hB
        have hFe := hFg_emp hBe
        simp only [hB, ↓reduceIte] at hcomp_lb
        rw [hBe, hFe] at hcut_ub
        simp only [Finset.empty_sdiff, Finset.filter_empty, Finset.card_empty] at hcut_ub
        have hS4 : S.card + 1 ≤ 4 * compAfterDelete G S := by omega
        have hS4q : (S.card : ℚ) < 4 * (compAfterDelete G S : ℚ) := by
          have : (S.card : ℚ) + 1 ≤ 4 * (compAfterDelete G S : ℚ) := by exact_mod_cast hS4
          linarith
        have h4c : 4 * (compAfterDelete G S : ℚ) < t * (compAfterDelete G S : ℚ) :=
          mul_lt_mul_of_pos_right ht4 hc_pos
        linarith

end TraceableMain

end ChvatalToughness

