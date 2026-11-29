/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import ChvatalToughness.ChordalBaseTree
public import ChvatalToughness.PaperDraft1

import Mathlib.Tactic

/-!
# Theorem `thm:leafage` (Chordal Graphs of Bounded Leafage) & Proposition `prop:sharp`

Formalizes the complete end-to-end proof of **Theorem `thm:leafage`** (all four parts:
Hamiltonicity and Hamilton-connectedness at toughness `4` and general leafage thresholds
`5 - 7/L`, `5 - 5/L`) and **Proposition `prop:sharp`** (exact equality in `thm:discharge` for
every `L ≥ 3`) in pure-kernel Lean 4:

- **Walk-list / cycle-list constructors** (`list_to_walk`, `list_to_hamPath`,
  `cyclic_list_to_isHamiltonian`).
- **Unified tree traversal (`exists_tree_path_doubleBranch_walk`)**: every finite tree `T` on
  `≥ 2` vertices and any pair `s₁, s₂ ∈ V(T)` admits a nonempty contiguous directed walk from
  `s₁` to `s₂` using every edge of the unique `(s₁, s₂)`-path once and every off-path edge twice.
- **Splicing engine** (`splice_blocks_into_hamCycle`, `splice_blocks_into_hamPath`): turns any
  tree-anchored disjoint block assignment into a Hamilton cycle or Hamilton `(u, v)`-path.
- **Lemma `lem:sdr` (`sdr_gives_isHamiltonian`)** and **Huang's Lemma 3.3 proved from scratch**
  (`sdr_avoid_gives_hamPathBetween`): zero reliance on Lemma 3.3 as an external assumption.
- **Main Theorem `paper_leafage`**: proves all four parts of `thm:leafage`, parameterized ONLY by
  the single atomic external citation `HuangTheorem1_1` (`arXiv:2608.10193v2`, Theorem 1.1).
- **Proposition `prop:sharp` (`paper_sharp_discharging`)**: explicit caterpillar family for every
  `L ≥ 3` attaining `λ = 0` and `Q = 5r - 6 = 4r + s - 4 = 4r + b - 4 = 4r + L - 6`.
-/

@[expose] public section

namespace ChvatalToughness

open Finset

/-! ## Section 1: Walk-List & Cycle-List Constructors -/

section WalkListHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: in a `Nodup` list, equal indexed elements have equal indices. -/
theorem nodup_getElem_eq {α : Type*} {l : List α} (hnd : l.Nodup)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (h : l[i] = l[j]) : i = j := by
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  exact congrArg Fin.val (@hinj ⟨i, hi⟩ ⟨j, hj⟩ h)

/-- Convert a nonempty `G.Adj`-chain list `L` into a `G.Walk` from `L.head` to `L.getLast`
whose `.support` equals `L`. -/
def listToWalk {G : SimpleGraph V} :
    ∀ (L : List V) (hne : L ≠ []), L.IsChain G.Adj →
      {p : G.Walk (L.head hne) (L.getLast hne) // p.support = L}
  | [], hne, _ => (hne rfl).elim
  | [a], _, _ => ⟨SimpleGraph.Walk.nil, rfl⟩
  | a :: b :: rest, _, hchain =>
    have hne' : b :: rest ≠ [] := List.cons_ne_nil b rest
    have hab : G.Adj a b := (List.isChain_cons_cons.mp hchain).1
    have hrest : (b :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hchain).2
    let ⟨p, hp⟩ := listToWalk (b :: rest) hne' hrest
    ⟨(SimpleGraph.Walk.cons hab (p.copy (List.head_cons (a := b) (l := rest)) rfl)).copy
        (List.head_cons (a := a) (l := b :: rest)).symm (List.getLast_cons hne').symm,
      by rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_copy, hp]⟩

/-- A `Nodup` `G.Adj`-chain containing every vertex of `V` yields `HasHamiltonianPathBetween`. -/
theorem hasHamPathBetween_of_list {G : SimpleGraph V} {u v : V}
    (L : List V) (hne : L ≠ []) (hhead : L.head hne = u) (hlast : L.getLast hne = v)
    (hnodup : L.Nodup) (hmem : ∀ x : V, x ∈ L) (hchain : L.IsChain G.Adj) :
    HasHamiltonianPathBetween G u v := by
  let ⟨p, hp⟩ := listToWalk L hne hchain
  refine ⟨p.copy hhead hlast, ?_⟩
  intro x
  rw [SimpleGraph.Walk.support_copy, hp]
  exact List.count_eq_one_of_mem hnodup (hmem x)

/-- A `Nodup` cyclic `G.Adj`-chain of length `≥ 3` containing every vertex of `V` yields
`G.IsHamiltonian`. -/
theorem isHamiltonian_of_cyclic_list {G : SimpleGraph V}
    (L : List V) (hlen : 3 ≤ L.length) (hnodup : L.Nodup) (hmem : ∀ x : V, x ∈ L)
    (hchain : L.IsChain G.Adj)
    (hclose : G.Adj (L.getLast (List.ne_nil_of_length_pos (by omega)))
                    (L.head (List.ne_nil_of_length_pos (by omega)))) :
    G.IsHamiltonian := by
  have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  let ⟨p, hp⟩ := listToWalk L hne hchain
  let c : G.Walk (L.getLast hne) (L.getLast hne) := SimpleGraph.Walk.cons hclose p
  have hc_tail : c.tail.IsHamiltonian := by
    intro x
    have hct : c.tail.support = L := by
      simpa [c, SimpleGraph.Walk.support_tail_of_not_nil] using hp
    rw [hct]
    exact List.count_eq_one_of_mem hnodup (hmem x)
  have hp_path : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by rw [hp]; exact hnodup)
  have hc_cycle : c.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨?_⟩, by simp [c], ?_⟩
    · simp only [c, SimpleGraph.Walk.edges_cons, List.nodup_cons]
      refine ⟨?_, hp_path.edges_nodup⟩
      intro hmem_e
      have hconsec : ∀ {a b : V} (q : G.Walk a b) (x y : V),
          s(x, y) ∈ q.edges →
          ∃ i : ℕ, ∃ hi : i + 1 < q.support.length,
            (q.support[i] = x ∧ q.support[i + 1] = y) ∨
            (q.support[i] = y ∧ q.support[i + 1] = x) := by
        intro a b q x y hm
        induction q with
        | nil => simp at hm
        | @cons u v _ huv q' ih =>
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hm
          rcases hm with heq | hm'
          · rw [Sym2.eq_iff] at heq
            refine ⟨0, by simp, ?_⟩
            simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero,
              List.getElem_cons_succ]
            have h0 : q'.support[0]'(by simp) = v := by cases q' <;> rfl
            rw [h0]
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          · obtain ⟨i, hi, hpair⟩ := ih hm'
            exact ⟨i + 1, by rw [SimpleGraph.Walk.support_cons, List.length_cons]; omega, by simpa using hpair⟩
      obtain ⟨i, hi, hpair⟩ := hconsec p (L.getLast hne) (L.head hne) hmem_e
      simp only [hp] at hi hpair
      have hi_lt : i < L.length := by omega
      have h0_eq : L[0]'(by omega) = L.head hne := (List.head_eq_getElem_zero hne).symm
      have hlast_eq : L[L.length - 1]'(by omega) = L.getLast hne := (List.getLast_eq_getElem hne).symm
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hi1 : i = L.length - 1 :=
          nodup_getElem_eq hnodup hi_lt (by omega) (h1.trans hlast_eq.symm)
        omega
      · have hi0 : i = 0 :=
          nodup_getElem_eq hnodup hi_lt (by omega) (h1.trans h0_eq.symm)
        have hi1 : i + 1 = L.length - 1 :=
          nodup_getElem_eq hnodup hi (by omega) (h2.trans hlast_eq.symm)
        omega
    · simp only [c, SimpleGraph.Walk.support_cons, List.tail_cons, hp]
      exact hnodup
  exact SimpleGraph.Walk.IsHamiltonianCycle.isHamiltonian ⟨hc_cycle, hc_tail⟩

/-- Every complete graph on `n ≥ 1` vertices is Hamilton-connected! -/
theorem isHamiltonConnected_of_complete {G : SimpleGraph V}
    (hcomp : ∀ x y : V, x ≠ y → G.Adj x y) : IsHamiltonConnected G := by
  intro u v huv
  classical
  let rest : List V := ((Finset.univ.erase u).erase v).toList
  let L : List V := u :: rest ++ [v]
  have hne : L ≠ [] := by simp [L]
  have hhead : L.head hne = u := by simp [L]
  have hlast : L.getLast hne = v := by simp [L]
  have hu_not : u ∉ rest := by simp [rest]
  have hv_not : v ∉ rest := by simp [rest]
  have hnodup : L.Nodup := by
    simp only [L, List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton, not_or]
    refine ⟨⟨hu_not, huv⟩, ?_⟩
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, List.nodup_singleton v, fun a ha b hb => ?_⟩
    rw [List.mem_singleton.mp hb]
    intro h; exact hv_not (h ▸ ha)
  have hmem : ∀ x : V, x ∈ L := by
    intro x
    by_cases hxu : x = u
    · simp [L, hxu]
    · by_cases hxv : x = v
      · simp [L, hxv]
      · simp [L, rest, hxu, hxv]
  have hchain : L.IsChain G.Adj := by
    refine List.isChain_iff_getElem.mpr fun i hi => ?_
    apply hcomp
    intro heq
    have := nodup_getElem_eq hnodup (by omega) hi heq
    omega
  exact hasHamPathBetween_of_list L hne hhead hlast hnodup hmem hchain

/-- Every complete graph on `n ≥ 3` vertices is Hamiltonian. -/
theorem isHamiltonian_of_complete {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V)
    (hcomp : ∀ x y : V, x ≠ y → G.Adj x y) : G.IsHamiltonian := by
  have htop : G = ⊤ := by
    ext u v
    constructor
    · exact fun h => G.ne_of_adj h
    · exact fun h => hcomp u v h
  rw [htop]
  exact SimpleGraph.isHamiltonian_top hcard

end WalkListHelpers

/-! ## Section 2: Unified Tree Traversal (Path Once + Branches Twice) -/

section TreeTraversal

/-- Directed-edge list of a walk `p : T.Walk a b`. -/
def walkDirEdges {W : Type*} {T : SimpleGraph W} :
    ∀ {a b : W}, T.Walk a b → List (W × W)
  | _, _, .nil => []
  | a, _, .cons (v := b) _ rest => (a, b) :: walkDirEdges rest

theorem walkDirEdges_adj {W : Type*} {T : SimpleGraph W} {a b : W} (p : T.Walk a b) :
    ∀ e ∈ walkDirEdges p, T.Adj e.1 e.2 := by
  induction p with
  | nil => simp [walkDirEdges]
  | cons hadj _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | hm
    · exact hadj
    · exact ih e hm

theorem walkDirEdges_map_sym2 {W : Type*} {T : SimpleGraph W} {a b : W} (p : T.Walk a b) :
    (walkDirEdges p).map (fun x => s(x.1, x.2)) = p.edges := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [walkDirEdges, ih]

theorem walkDirEdges_isChain {W : Type*} {T : SimpleGraph W} {a b : W} (p : T.Walk a b) :
    (walkDirEdges p).IsChain (fun x y => x.2 = y.1) := by
  induction p with
  | nil => simp [walkDirEdges]
  | @cons u v w _ q ih =>
    cases q with
    | nil => simp [walkDirEdges]
    | cons _ _ =>
      dsimp only [walkDirEdges]
      rw [List.isChain_cons_cons]
      exact ⟨rfl, ih⟩

theorem walkDirEdges_head {W : Type*} {T : SimpleGraph W} {a b : W} (p : T.Walk a b)
    (hne : walkDirEdges p ≠ []) : (walkDirEdges p).head hne = (a, p.snd) := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons _ _ => simp [walkDirEdges]

theorem walkDirEdges_getLast_snd {W : Type*} {T : SimpleGraph W} {a b : W} (p : T.Walk a b)
    (hne : walkDirEdges p ≠ []) : ((walkDirEdges p).getLast hne).2 = b := by
  induction p with
  | nil => exact (hne rfl).elim
  | @cons u v w _ q ih =>
    cases q with
    | nil => simp [walkDirEdges]
    | cons _ _ =>
      simp only [walkDirEdges, List.getLast_cons (List.cons_ne_nil _ _)]
      exact ih (List.cons_ne_nil _ _)

private theorem tree_path_doubleBranch_walk_aux :
    ∀ (n : ℕ) {U : Type*} [Fintype U] [DecidableEq U]
      (T₀ : SimpleGraph U) [DecidableRel T₀.Adj],
      Fintype.card U = n → T₀.IsTree → 2 ≤ n → ∀ (a b : U),
      ∃ (P : T₀.Walk a b) (_ : P.IsPath) (steps : List (U × U)) (hne : steps ≠ []),
        (∀ x ∈ steps, T₀.Adj x.1 x.2) ∧
        (steps.head hne).1 = a ∧
        (steps.getLast hne).2 = b ∧
        steps.IsChain (fun x y => x.2 = y.1) ∧
        (∀ e ∈ T₀.edgeFinset,
          steps.countP (fun x => decide (s(x.1, x.2) = e)) = if e ∈ P.edges then 1 else 2) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ _ T₀ _ hcardU hT₀ hn2 a b
    obtain ⟨P, hP⟩ := (hT₀.existsUnique_path a b).exists
    by_cases hn_eq2 : n = 2
    · -- Base case `|U| = 2`: `T₀` is a single edge.
      have hedge1 : T₀.edgeFinset.card = 1 := by
        have := hT₀.card_edgeFinset; omega
      obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hedge1
      by_cases hab : a = b
      · subst hab
        have hPnil : P = .nil := (hT₀.existsUnique_path a a).unique hP SimpleGraph.Walk.IsPath.nil
        have hnt : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨z, hza⟩ := exists_ne a
        have haz : T₀.Adj a z := by
          obtain ⟨q, hq⟩ := (hT₀.existsUnique_path a z).exists
          cases q with
          | nil => exact (hza rfl).elim
          | @cons _ w _ haw q' =>
            cases q' with
            | nil => exact haw
            | @cons _ w₂ _ hww₂ q'' =>
              -- 3 distinct vertices `a, w, w₂` in `q.support`, impossible for `n = 2`!
              have hlen3 : 3 ≤ (SimpleGraph.Walk.cons haw (SimpleGraph.Walk.cons hww₂ q'')).support.length := by
                simp
              have hle2 : (SimpleGraph.Walk.cons haw (SimpleGraph.Walk.cons hww₂ q'')).support.length ≤ Fintype.card U :=
                hq.support_nodup.length_le_card
              omega
        have he₀_val : e₀ = s(a, z) := by
          have : s(a, z) ∈ T₀.edgeFinset := SimpleGraph.mem_edgeFinset.mpr haz
          rw [he₀_eq, Finset.mem_singleton] at this; exact this.symm
        refine ⟨P, hP, [(a, z), (z, a)], by simp, ?_, rfl, rfl, by simp, ?_⟩
        · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact haz
          · exact haz.symm
        · intro e he
          rw [he₀_eq, Finset.mem_singleton] at he
          rw [he, he₀_val, hPnil]
          simp [Sym2.eq_swap]
      · have hab_adj : T₀.Adj a b := by
          cases P with
          | nil => exact (hab rfl).elim
          | @cons _ w _ haw q' =>
            cases q' with
            | nil => exact haw
            | @cons _ w₂ _ hww₂ q'' =>
              have hlen3 : 3 ≤ (SimpleGraph.Walk.cons haw (SimpleGraph.Walk.cons hww₂ q'')).support.length := by
                simp
              have hle2 : (SimpleGraph.Walk.cons haw (SimpleGraph.Walk.cons hww₂ q'')).support.length ≤ Fintype.card U :=
                hP.support_nodup.length_le_card
              omega
        have hP_eq : P = SimpleGraph.Walk.cons hab_adj .nil :=
          (hT₀.existsUnique_path a b).unique hP (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hab]))
        have he₀_val : e₀ = s(a, b) := by
          have : s(a, b) ∈ T₀.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab_adj
          rw [he₀_eq, Finset.mem_singleton] at this; exact this.symm
        refine ⟨P, hP, [(a, b)], by simp, ?_, rfl, rfl, by simp, ?_⟩
        · intro x hx; rw [List.mem_singleton.mp hx]; exact hab_adj
        · intro e he
          rw [he₀_eq, Finset.mem_singleton] at he
          rw [he, he₀_val, hP_eq]
          simp
    · -- Inductive case `n ≥ 3`:
      have hn3 : 3 ≤ n := by omega
      by_cases hex_leaf : ∃ z : U, T₀.degree z = 1 ∧ z ≠ a ∧ z ≠ b
      · -- Subcase A: strip leaf `z ∉ {a, b}`, recurse on `T' = T₀ - z`, splice `[(y, z), (z, y)]`.
        obtain ⟨z, hz1, hza, hzb⟩ := hex_leaf
        have hnb1 : (T₀.neighborFinset z).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hz1]
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hnb1
        have hzy : T₀.Adj z y := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hy_eq]; simp)
        have hyz_ne : y ≠ z := T₀.ne_of_adj hzy.symm
        let U' := ↑{w : U | w ≠ z}
        let T' := T₀.induce {w : U | w ≠ z}
        have hT'_tree : T'.IsTree := isTree_induce_ne_leaf hT₀ (by omega) hz1
        have hcardU' : Fintype.card U' = n - 1 := by
          have h : Fintype.card {w : U // ¬w = z} = Fintype.card U - 1 := by
            simpa [Fintype.card_unique] using Fintype.card_subtype_compl (fun w : U => w = z)
          change Fintype.card {w : U // ¬w = z} = n - 1
          omega
        obtain ⟨P', hP', steps', hne', hadj', hhead', hlast', hchain', hcnt'⟩ :=
          ih (n - 1) (by omega) T' hcardU' hT'_tree (by omega) ⟨a, hza.symm⟩ ⟨b, hzb.symm⟩
        -- `P'` lifts to the unique path `P` in `T₀`!
        let emb : T' →g T₀ := (SimpleGraph.Embedding.induce (G := T₀) {w : U | w ≠ z}).toHom
        have hPlift : P'.map emb = P :=
          (hT₀.existsUnique_path a b).unique (hP'.map Subtype.val_injective) hP
        have hPlift_edges : P.edges = P'.edges.map (Sym2.map emb) := by
          rw [← hPlift]; exact SimpleGraph.Walk.edges_map emb P'
        -- Lift `steps'` to `U × U`.
        let liftStep : U' × U' → U × U := fun p => (p.1.1, p.2.1)
        let baseSteps : List (U × U) := steps'.map liftStep
        have hbase_ne : baseSteps ≠ [] := by simp [baseSteps, hne']
        -- Find a visit to `y' = ⟨y, hyz_ne⟩` in `steps'` and splice `[(y, z), (z, y)]`!
        have hy_visit : y = a ∨ ∃ i : ℕ, ∃ hi : i < baseSteps.length, baseSteps[i].2 = y := by
          by_cases hya : y = a
          · exact Or.inl hya
          · right
            have hdeg' := tree_one_le_degree hT'_tree (by rw [hcardU']; omega) ⟨y, hyz_ne⟩
            rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg'
            obtain ⟨v', hv'⟩ := Finset.card_pos.mp hdeg'
            have hyv' : T'.Adj ⟨y, hyz_ne⟩ v' := (SimpleGraph.mem_neighborFinset _ _ _).mp hv'
            have hce := hcnt' s(⟨y, hyz_ne⟩, v') (SimpleGraph.mem_edgeFinset.mpr hyv')
            have hpos : 0 < steps'.countP (fun x => decide (s(x.1, x.2) = s(⟨y, hyz_ne⟩, v'))) := by
              split_ifs at hce <;> omega
            obtain ⟨x, hxmem, hxeq⟩ := List.countP_pos_iff.mp hpos
            have hxeq' : s(x.1, x.2) = s(⟨y, hyz_ne⟩, v') := of_decide_eq_true hxeq
            have hy_end : x.1 = ⟨y, hyz_ne⟩ ∨ x.2 = ⟨y, hyz_ne⟩ := by
              have : (⟨y, hyz_ne⟩ : U') ∈ s(x.1, x.2) := hxeq' ▸ Sym2.mem_mk_left _ _
              simpa [Sym2.mem_iff, eq_comm] using this
            obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hxmem
            rcases hy_end with hx1 | hx2
            · by_cases hi0 : i = 0
              · subst hi0
                have hhd : steps'.head hne' = x := by
                  rw [← hxi]; cases steps' with | nil => exact (hne' rfl).elim | cons _ _ => rfl
                have : (steps'.head hne').1 = ⟨y, hyz_ne⟩ := hhd ▸ hx1
                rw [hhead'] at this
                exact (hya (congrArg Subtype.val this.symm)).elim
              · have him1 : i - 1 + 1 < steps'.length := by omega
                have hlink := List.isChain_iff_getElem.mp hchain' (i - 1) him1
                have hi_eq : i - 1 + 1 = i := by omega
                refine ⟨i - 1, by simp [baseSteps]; omega, ?_⟩
                simp only [baseSteps, List.getElem_map, liftStep]
                have : (steps'[i - 1]'(by omega)).2 = ⟨y, hyz_ne⟩ := by
                  rw [hlink]; simpa [hi_eq, hxi] using hx1
                exact congrArg Subtype.val this
            · refine ⟨i, by simp [baseSteps]; omega, ?_⟩
              simp only [baseSteps, List.getElem_map, liftStep, hxi, hx2]
        -- Helper: count of any edge `e` in `baseSteps` vs `steps'`.
        have hbase_cnt : ∀ e : Sym2 U,
            baseSteps.countP (fun x => decide (s(x.1, x.2) = e)) =
            if e = s(y, z) then 0
            else if h : e ∈ T₀.edgeFinset then (if e ∈ P.edges then 1 else 2) else 0 := by
          intro e
          by_cases heyz : e = s(y, z)
          · rw [heyz, if_pos rfl]
            refine List.countP_eq_zero.mpr fun x hx => ?_
            rcases List.mem_map.mp hx with ⟨x', _, rfl⟩
            simp only [liftStep, decide_eq_true_eq]
            intro heq
            have : z ∈ s(x'.1.1, x'.2.1) := heq ▸ Sym2.mem_mk_right y z
            simp only [Sym2.mem_iff] at this
            rcases this with h1 | h2
            · exact x'.1.2 h1.symm
            · exact x'.2.2 h2.symm
          · rw [if_neg heyz]
            by_cases heT : e ∈ T₀.edgeFinset
            · rw [dif_pos heT]
              have he_set : e ∈ T₀.edgeSet := SimpleGraph.mem_edgeFinset.mp heT
              induction e using Sym2.ind with
              | _ u v =>
                have huz : u ≠ z := by
                  intro hu
                  have hv_nb : v ∈ T₀.neighborFinset z := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hu ▸ he_set)
                  rw [hy_eq, Finset.mem_singleton] at hv_nb
                  exact heyz (by rw [hu, hv_nb, Sym2.eq_swap])
                have hvz : v ≠ z := by
                  intro hv
                  have hu_nb : u ∈ T₀.neighborFinset z := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hv ▸ he_set.symm)
                  rw [hy_eq, Finset.mem_singleton] at hu_nb
                  exact heyz (by rw [hu_nb, hv])
                let e' : Sym2 U' := s(⟨u, huz⟩, ⟨v, hvz⟩)
                have he'T : e' ∈ T'.edgeFinset := SimpleGraph.mem_edgeFinset.mpr he_set
                have hmap_cnt : baseSteps.countP (fun x => decide (s(x.1, x.2) = s(u, v))) =
                    steps'.countP (fun x => decide (s(x.1, x.2) = e')) := by
                  rw [List.countP_map]
                  refine List.countP_congr fun x _ => ?_
                  simp only [Function.comp_apply, liftStep, e', decide_eq_true_eq, Sym2.eq_iff,
                    Subtype.ext_iff]
                have hcnt_e' := hcnt' e' he'T
                rw [hmap_cnt, hcnt_e']
                have hmem_iff : e' ∈ P'.edges ↔ s(u, v) ∈ P.edges := by
                  rw [hPlift_edges, List.mem_map]
                  constructor
                  · rintro hm; exact ⟨e', hm, rfl⟩
                  · rintro ⟨f, hf, hfeq⟩
                    have hfe : f = e' := Sym2.map.injective Subtype.val_injective hfeq
                    rwa [← hfe]
                simp [hmem_iff]
            · rw [dif_neg heT]
              refine List.countP_eq_zero.mpr fun x hx => ?_
              rcases List.mem_map.mp hx with ⟨x', hx', rfl⟩
              simp only [liftStep, decide_eq_true_eq]
              intro heq
              exact heT (heq ▸ SimpleGraph.mem_edgeFinset.mpr (hadj' x' hx'))
        have hsyz_notP : s(y, z) ∉ P.edges := by
          rw [hPlift_edges, List.mem_map]
          rintro ⟨e', _, heq⟩
          induction e' using Sym2.ind with
          | _ u' v' =>
            change s(u'.1, v'.1) = s(y, z) at heq
            have : z ∈ s(u'.1, v'.1) := heq ▸ Sym2.mem_mk_right y z
            simp only [Sym2.mem_iff] at this
            rcases this with h | h
            · exact u'.2 h.symm
            · exact v'.2 h.symm
        have hsyz_notP' : s(z, y) ∉ P.edges := by rwa [Sym2.eq_swap]
        have hbase_adj : ∀ x ∈ baseSteps, T₀.Adj x.1 x.2 := fun x hx => by
          rcases List.mem_map.mp hx with ⟨x', hx', rfl⟩; exact hadj' x' hx'
        have hbase_head : (baseSteps.head hbase_ne).1 = a := by
          have : baseSteps.head hbase_ne = liftStep (steps'.head hne') := by
            cases steps' with | nil => exact (hne' rfl).elim | cons _ _ => rfl
          rw [this]; exact congrArg Subtype.val hhead'
        have hbase_last : (baseSteps.getLast hbase_ne).2 = b := by
          have : baseSteps.getLast hbase_ne = liftStep (steps'.getLast hne') := List.getLast_map hbase_ne
          rw [this]; exact congrArg Subtype.val hlast'
        have hbase_chain : baseSteps.IsChain (fun x y => x.2 = y.1) := by
          rw [List.isChain_iff_getElem] at hchain' ⊢
          intro i hi
          simp only [baseSteps, List.length_map] at hi
          simp only [baseSteps, List.getElem_map, liftStep]
          exact congrArg Subtype.val (hchain' i hi)
        -- Splice `[(y, z), (z, y)]` either at the front (if `y = a`) or right after index `i`!
        rcases hy_visit with hya | ⟨i, hi, hyi⟩
        · let newSteps := (y, z) :: (z, y) :: baseSteps
          refine ⟨P, hP, newSteps, by simp [newSteps], ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hzy.symm
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact hzy
              · exact hbase_adj x hx
          · simp [newSteps, hya]
          · simp only [newSteps, List.getLast_cons (List.cons_ne_nil _ _),
              List.getLast_cons hbase_ne]
            exact hbase_last
          · simp only [newSteps, List.isChain_cons_cons]
            refine ⟨trivial, ?_⟩
            cases hb_eq : baseSteps with
            | nil => exact (hbase_ne hb_eq).elim
            | cons p ps =>
              simp only [List.isChain_cons_cons]
              refine ⟨?_, hb_eq ▸ hbase_chain⟩
              have : p.1 = a := by
                have := hbase_head; simp [hb_eq] at this; exact this
              rw [this, hya]
          · intro e he
            simp only [newSteps, List.countP_cons]
            rw [hbase_cnt e]
            by_cases heyz : e = s(y, z)
            · subst heyz; simp [Sym2.eq_swap, hsyz_notP, hsyz_notP']
            · have hne_zy : s(z, y) ≠ e := fun h => heyz (h.symm.trans Sym2.eq_swap)
              have hne_yz : s(y, z) ≠ e := Ne.symm heyz
              simp [heyz, he, hne_zy, hne_yz]
        · let pref := baseSteps.take (i + 1)
          let suff := baseSteps.drop (i + 1)
          have hsplit : pref ++ suff = baseSteps := List.take_append_drop (i + 1) baseSteps
          let newSteps := pref ++ [(y, z), (z, y)] ++ suff
          have hpref_len : pref.length = i + 1 := by simp [pref]; omega
          have hpref_ne : pref ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hnew_ne : newSteps ≠ [] := by simp [newSteps]
          have hpref_last : (pref.getLast hpref_ne).2 = y := by
            rw [List.getLast_eq_getElem]
            simp only [pref, List.getElem_take, hpref_len, Nat.add_sub_cancel]
            exact hyi
          refine ⟨P, hP, newSteps, hnew_ne, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            simp only [newSteps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with (hp | rfl | rfl) | hs
            · exact hbase_adj x (List.mem_of_mem_take hp)
            · exact hzy.symm
            · exact hzy
            · exact hbase_adj x (List.mem_of_mem_drop hs)
          · have h1 : newSteps.head hnew_ne = pref.head hpref_ne := by
              rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
              simp only [newSteps, List.append_assoc]
              exact List.getElem_append_left (by omega)
            have h2 : pref.head hpref_ne = baseSteps.head hbase_ne := by
              rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
              simp [pref]
            rw [h1, h2, hbase_head]
          · by_cases hsuff : suff = []
            · have hlast1 : newSteps.getLast hnew_ne = (z, y) := by
                simp [newSteps, hsuff]
              rw [hlast1]
              have hlen_suff : suff.length = 0 := by simp [hsuff]
              simp only [suff, List.length_drop] at hlen_suff
              have hi_last : i = baseSteps.length - 1 := by omega
              have hget_last : baseSteps[baseSteps.length - 1]'(by omega) = baseSteps[i] := by
                congr 1; omega
              rw [← hbase_last, List.getLast_eq_getElem, hget_last, hyi]
            · have h1 : newSteps.getLast hnew_ne = suff.getLast hsuff := by
                dsimp only [newSteps]
                exact List.getLast_append_of_ne_nil _ hsuff
              have h2 : suff.getLast hsuff = baseSteps.getLast hbase_ne := by
                have hgl : (pref ++ suff).getLast (by rwa [hsplit]) = suff.getLast hsuff :=
                  List.getLast_append_of_ne_nil _ hsuff
                simpa [hsplit] using hgl.symm
              rw [h1, h2, hbase_last]
          · -- Contiguity of `pref ++ [(y, z), (z, y)] ++ suff`.
            have hchain_pref : pref.IsChain (fun x w => x.2 = w.1) := by
              rw [← hsplit] at hbase_chain
              exact (List.isChain_append.mp hbase_chain).1
            have hchain_suff : suff.IsChain (fun x w => x.2 = w.1) := by
              rw [← hsplit] at hbase_chain
              exact (List.isChain_append.mp hbase_chain).2.1
            have hmid : ([(y, z), (z, y)] : List (U × U)).IsChain (fun x w => x.2 = w.1) := by simp
            rw [show newSteps = (pref ++ [(y, z), (z, y)]) ++ suff from rfl]
            rw [List.isChain_append, List.isChain_append]
            refine ⟨⟨hchain_pref, hmid, fun p hp q hq => ?_⟩, hchain_suff, fun p hp q hq => ?_⟩
            · have hp' : p = pref.getLast hpref_ne := Option.some.inj (hp.symm.trans (List.getLast?_eq_some_getLast hpref_ne))
              have hq' : q = (y, z) := Option.some.inj (hq.symm.trans rfl)
              rw [hp', hq', hpref_last]
            · have hp' : p = (z, y) := by
                have : (pref ++ [(y, z), (z, y)]).getLast? = some (z, y) := by simp
                exact Option.some.inj (hp.symm.trans this)
              have hsne : suff ≠ [] := fun h => by rw [h] at hq; simp at hq
              have hq' : q = suff.head hsne := Option.some.inj (hq.symm.trans (List.head?_eq_some_head hsne))
              rw [← hsplit] at hbase_chain
              have hlink := (List.isChain_append.mp hbase_chain).2.2 (pref.getLast hpref_ne)
                (List.getLast?_eq_some_getLast hpref_ne) (suff.head hsne) (List.head?_eq_some_head hsne)
              rw [hp', hq', ← hlink, hpref_last]
          · intro e he
            have hcp : newSteps.countP (fun x => decide (s(x.1, x.2) = e)) =
                baseSteps.countP (fun x => decide (s(x.1, x.2) = e)) +
                ([(y, z), (z, y)] : List (U × U)).countP (fun x => decide (s(x.1, x.2) = e)) := by
              simp only [newSteps, List.countP_append]
              have : baseSteps.countP (fun x => decide (s(x.1, x.2) = e)) =
                  pref.countP (fun x => decide (s(x.1, x.2) = e)) +
                  suff.countP (fun x => decide (s(x.1, x.2) = e)) := by
                rw [← hsplit, List.countP_append]
              omega
            rw [hcp, hbase_cnt e]
            by_cases heyz : e = s(y, z)
            · subst heyz; simp [Sym2.eq_swap, hsyz_notP, hsyz_notP']
            · have hne_zy : s(z, y) ≠ e := fun h => heyz (h.symm.trans Sym2.eq_swap)
              have hne_yz : s(y, z) ≠ e := Ne.symm heyz
              simp [heyz, he, hne_zy, hne_yz]
      · -- Subcase B: EVERY leaf of `T₀` lies in `{a, b}`!
        -- Then `a ≠ b`, `leafCount T₀ = 2`, `branchCount T₀ = 0`, and `T₀` IS the path `P`!
        push Not at hex_leaf
        obtain ⟨z₁, z₂, hz12, hz1, hz2⟩ := exists_two_leaves_of_isTree hT₀ (by omega)
        have hz1_ab : z₁ = a ∨ z₁ = b := by
          by_cases h1 : z₁ = a
          · exact Or.inl h1
          · exact Or.inr (hex_leaf z₁ hz1 h1)
        have hz2_ab : z₂ = a ∨ z₂ = b := by
          by_cases h2 : z₂ = a
          · exact Or.inl h2
          · exact Or.inr (hex_leaf z₂ hz2 h2)
        have hab : a ≠ b := by
          rcases hz1_ab with rfl | rfl <;> rcases hz2_ab with h | h
          · exact (hz12 h.symm).elim
          · exact fun eq => hz12 (eq.trans h.symm)
          · exact fun eq => hz12 (h.trans eq).symm
          · exact (hz12 h.symm).elim
        -- Every vertex of `T₀` lies in `P.support`, hence `P.edges` contains every edge of `T₀`!
        have hleaf_le2 : leafCount T₀ ≤ 2 := by
          unfold leafCount
          have hsub : Finset.univ.filter (fun v : U => T₀.degree v = 1) ⊆ {a, b} := by
            intro v hv
            have h1 := (Finset.mem_filter.mp hv).2
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases hva : v = a
            · exact Or.inl hva
            · exact Or.inr (hex_leaf v h1 hva)
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
        have hbranch0 : branchCount T₀ = 0 := by
          have := tree_branchCount_add_two_le_leafCount hT₀ (by omega)
          omega
        have hdeg_le2 : ∀ w : U, T₀.degree w ≤ 2 := by
          intro w
          by_contra hgt
          have hw3 : 3 ≤ T₀.degree w := by omega
          have hpos : 0 < branchCount T₀ :=
            Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw3⟩⟩
          omega
        -- In `P`, `a` and `b` have degree 1 in `T₀`, and every internal vertex of `P` has 2
        -- neighbors in `P.support` and total degree `≤ 2`, so `P.support` has no edges leaving it!
        have hall_in_P : ∀ w : U, w ∈ P.support := by
          intro w
          obtain ⟨q⟩ := hT₀.connected a w
          have hstep : ∀ {x y : U}, T₀.Walk x y → x ∈ P.support → y ∈ P.support := by
            intro x y r hxP
            induction r with
            | nil => exact hxP
            | @cons u v _ huv _ ih =>
              apply ih
              -- Show `v ∈ P.support` since `u ∈ P.support` and `T₀.Adj u v`.
              by_contra hvP
              -- `u` has neighbor `v ∉ P.support`, PLUS its neighbor(s) on `P`:
              by_cases hua : u = a
              · rw [hua] at huv
                have ha1 : T₀.degree a = 1 := by
                  rcases hz1_ab with rfl | h1
                  · exact hz1
                  · rcases hz2_ab with rfl | h2
                    · exact hz2
                    · exact (hz12 (h1.trans h2.symm)).elim
                have hPne : ¬P.Nil := SimpleGraph.Walk.not_nil_of_ne hab
                have hnb : T₀.neighborFinset a = {P.snd} := by
                  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
                  · intro x hx; rw [Finset.mem_singleton.mp hx]
                    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (P.adj_snd hPne)
                  · rw [SimpleGraph.card_neighborFinset_eq_degree, ha1, Finset.card_singleton]
                have hv_in : v ∈ T₀.neighborFinset a := (SimpleGraph.mem_neighborFinset _ _ _).mpr huv
                rw [hnb, Finset.mem_singleton] at hv_in
                exact hvP (hv_in ▸ walk_snd_mem_support P)
              · by_cases hub : u = b
                · rw [hub] at huv
                  have hb1 : T₀.degree b = 1 := by
                    rcases hz1_ab with h1 | rfl
                    · rcases hz2_ab with h2 | rfl
                      · exact (hz12 (h1.trans h2.symm)).elim
                      · exact hz2
                    · exact hz1
                  have hPne : ¬P.reverse.Nil := SimpleGraph.Walk.not_nil_of_ne hab.symm
                  have hnb : T₀.neighborFinset b = {P.reverse.snd} := by
                    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
                    · intro x hx; rw [Finset.mem_singleton.mp hx]
                      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (P.reverse.adj_snd hPne)
                    · rw [SimpleGraph.card_neighborFinset_eq_degree, hb1, Finset.card_singleton]
                  have hv_in : v ∈ T₀.neighborFinset b := (SimpleGraph.mem_neighborFinset _ _ _).mpr huv
                  rw [hnb, Finset.mem_singleton] at hv_in
                  have hmem : P.reverse.snd ∈ P.support := by
                    have := walk_snd_mem_support P.reverse
                    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
                  exact hvP (hv_in ▸ hmem)
                · -- `u` is an internal vertex of `P`: it has 2 distinct neighbors on `P`, plus `v ∉ P.support` → `deg ≥ 3`!
                  have h1_ne : ¬(P.takeUntil u hxP).Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm hua)
                  have h2_ne : ¬(P.dropUntil u hxP).Nil := SimpleGraph.Walk.not_nil_of_ne hub
                  let x₁ := (P.takeUntil u hxP).reverse.snd
                  let x₂ := (P.dropUntil u hxP).snd
                  have hx1_adj : T₀.Adj u x₁ := (P.takeUntil u hxP).reverse.adj_snd (by
                    intro h; exact h1_ne (by simpa using h))
                  have hx2_adj : T₀.Adj u x₂ := (P.dropUntil u hxP).adj_snd h2_ne
                  have hx1_mem : x₁ ∈ P.support := by
                    have hm : x₁ ∈ (P.takeUntil u hxP).support := by
                      have := walk_snd_mem_support (P.takeUntil u hxP).reverse
                      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
                    exact SimpleGraph.Walk.support_takeUntil_subset_support P hxP hm
                  have hx2_mem : x₂ ∈ P.support :=
                    SimpleGraph.Walk.support_dropUntil_subset_support P hxP (walk_snd_mem_support _)
                  have hx12_ne : x₁ ≠ x₂ := by
                    intro heq
                    have hm1 : x₁ ∈ (P.takeUntil u hxP).support := by
                      have := walk_snd_mem_support (P.takeUntil u hxP).reverse
                      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
                    have hnodup := hP.support_nodup
                    have hspec := SimpleGraph.Walk.take_spec P hxP
                    have hsupp : P.support = (P.takeUntil u hxP).support ++ (P.dropUntil u hxP).support.tail := by
                      conv_lhs => rw [← hspec]
                      exact SimpleGraph.Walk.support_append _ _
                    rw [hsupp, List.nodup_append] at hnodup
                    have hm2 : x₂ ∈ (P.dropUntil u hxP).support.tail := by
                      cases hq' : P.dropUntil u hxP with
                      | nil => rw [hq'] at h2_ne; exact (h2_ne .nil).elim
                      | cons _ _ => simp [x₂, hq']
                    exact hnodup.2.2 x₁ hm1 x₂ hm2 heq
                  have hv_ne1 : v ≠ x₁ := fun h => hvP (h ▸ hx1_mem)
                  have hv_ne2 : v ≠ x₂ := fun h => hvP (h ▸ hx2_mem)
                  have hsub : ({v, x₁, x₂} : Finset U) ⊆ T₀.neighborFinset u := by
                    intro t ht
                    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                    rcases ht with rfl | rfl | rfl
                    · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr huv
                    · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hx1_adj
                    · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hx2_adj
                  have hle := Finset.card_le_card hsub
                  rw [Finset.card_insert_of_notMem (by simp [hv_ne1, hv_ne2]),
                    Finset.card_pair hx12_ne, SimpleGraph.card_neighborFinset_eq_degree] at hle
                  have := hdeg_le2 u
                  omega
          exact hstep q (SimpleGraph.Walk.start_mem_support P)
        -- Every edge of `T₀` is in `P.edges`!
        have hall_edges : ∀ e ∈ T₀.edgeFinset, e ∈ P.edges := by
          -- `P.edges` is `Nodup` of length `P.length = P.support.length - 1 = n - 1 = |E(T₀)|`!
          have hP_len : P.support.length = n := by
            have h1 : P.support.toFinset = Finset.univ := by
              ext w; simp [hall_in_P w]
            have h2 := List.toFinset_card_of_nodup hP.support_nodup
            rw [h1, Finset.card_univ, hcardU] at h2
            exact h2.symm
          have hPe_len : P.edges.length = n - 1 := by
            rw [SimpleGraph.Walk.length_edges]
            have := SimpleGraph.Walk.length_support P
            omega
          have hPe_sub : P.edges.toFinset ⊆ T₀.edgeFinset := fun e he => by
            rw [List.mem_toFinset] at he
            exact SimpleGraph.mem_edgeFinset.mpr (P.edges_subset_edgeSet he)
          have hPe_eq : P.edges.toFinset = T₀.edgeFinset := by
            refine Finset.eq_of_subset_of_card_le hPe_sub ?_
            rw [List.toFinset_card_of_nodup hP.edges_nodup, hPe_len]
            have := hT₀.card_edgeFinset; omega
          intro e he
          rw [← hPe_eq, List.mem_toFinset] at he
          exact he
        let steps := walkDirEdges P
        have hsteps_ne : steps ≠ [] := by
          cases P with
          | nil => exact (hab rfl).elim
          | cons _ _ => simp [steps, walkDirEdges]
        refine ⟨P, hP, steps, hsteps_ne, walkDirEdges_adj P, ?_, ?_, walkDirEdges_isChain P, ?_⟩
        · rw [walkDirEdges_head P hsteps_ne]
        · exact walkDirEdges_getLast_snd P hsteps_ne
        · intro e he
          have heP := hall_edges e he
          rw [if_pos heP]
          have hmap : steps.countP (fun x => decide (s(x.1, x.2) = e)) =
              P.edges.countP (fun f => decide (f = e)) := by
            rw [← walkDirEdges_map_sym2 P, List.countP_map]
            rfl
          rw [hmap, List.countP_eq_length_filter]
          have hcnt1 : P.edges.count e = 1 := List.count_eq_one_of_mem hP.edges_nodup heP
          rw [List.count_eq_length_filter] at hcnt1
          have heq_filt : P.edges.filter (fun f => decide (f = e)) = P.edges.filter (· == e) := by
            refine List.filter_congr fun f _ => ?_
            by_cases hfe : f = e <;> simp [hfe]
          rw [heq_filt, hcnt1]

/-- **Unified Tree Traversal Lemma**:
On any finite tree `T` with `2 ≤ |V(T)|`, for any vertices `s₁, s₂ : W` and the unique simple
path `P` from `s₁` to `s₂`, there exists a nonempty contiguous directed walk `steps : List (W × W)`
from `s₁` to `s₂` using every edge of `P` exactly once and every edge outside `P` exactly twice. -/
theorem exists_tree_path_doubleBranch_walk {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W)
    (s₁ s₂ : W) :
    ∃ (P : T.Walk s₁ s₂) (_ : P.IsPath) (steps : List (W × W)) (hne : steps ≠ []),
      (∀ x ∈ steps, T.Adj x.1 x.2) ∧
      (steps.head hne).1 = s₁ ∧
      (steps.getLast hne).2 = s₂ ∧
      steps.IsChain (fun x y => x.2 = y.1) ∧
      (∀ e ∈ T.edgeFinset,
        steps.countP (fun x => decide (s(x.1, x.2) = e)) = if e ∈ P.edges then 1 else 2) ∧
      (∀ w : W, w = s₁ ∨ ∃ i : Fin steps.length, steps[i].2 = w) := by
  classical
  obtain ⟨P, hP, steps, hne, hadj, hhead, hlast, hchain, hcnt⟩ :=
    tree_path_doubleBranch_walk_aux (Fintype.card W) T rfl hT hcard s₁ s₂
  refine ⟨P, hP, steps, hne, hadj, hhead, hlast, hchain, hcnt, fun w => ?_⟩
  by_cases hw : w = s₁
  · exact Or.inl hw
  · right
    have hdeg := tree_one_le_degree hT hcard w
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hdeg
    have hwv : T.Adj w v := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
    have hce := hcnt s(w, v) (SimpleGraph.mem_edgeFinset.mpr hwv)
    have hpos : 0 < steps.countP (fun x => decide (s(x.1, x.2) = s(w, v))) := by
      split_ifs at hce <;> omega
    obtain ⟨x, hxmem, hxeq⟩ := List.countP_pos_iff.mp hpos
    have hxeq' : s(x.1, x.2) = s(w, v) := of_decide_eq_true hxeq
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hxmem
    rw [Sym2.eq_iff] at hxeq'
    rcases hxeq' with ⟨h1, _⟩ | ⟨_, h2⟩
    · have hkpos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        have h0 : steps.head hne = steps[0]'(by omega) := List.head_eq_getElem_zero hne
        have hget0 : steps[0]'(by omega) = steps[k]'hk := by congr 1; exact hk0'.symm
        have : (steps.head hne).1 = w := by rw [h0, hget0, hkx, h1]
        exact hw (this.symm.trans hhead)
      have hprev := List.isChain_iff_getElem.mp hchain (k - 1) (by omega)
      have hkm : k - 1 + 1 = k := by omega
      refine ⟨⟨k - 1, by omega⟩, ?_⟩
      change steps[k - 1].2 = w
      rw [hprev]
      simp only [hkm, hkx, h1]
    · exact ⟨⟨k, hk⟩, by change steps[k].2 = w; rw [hkx, h2]⟩

end TreeTraversal

/-! ## Section 3: Splicing Engine, Lemma `lem:sdr`, and Huang's Lemma 3.3 -/

section SplicingAndSDR

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Splice remaining vertices into a closed list of tree-anchored blocks to obtain a Hamilton cycle. -/
theorem splice_blocks_into_hamCycle {G : SimpleGraph V} (bt : BaseTree G)
    (hcard : 3 ≤ Fintype.card V)
    {s₀ : Fin bt.n} (steps : List (Fin bt.n × Fin bt.n)) (hne : steps ≠ [])
    (hhead : (steps.head hne).1 = s₀) (hlast : (steps.getLast hne).2 = s₀)
    (hchain : steps.IsChain (fun x y => x.2 = y.1))
    (hvisit : ∀ w : Fin bt.n, ∃ i : Fin steps.length, steps[i].2 = w)
    (blocks : Fin steps.length → List V)
    (hblk_ne : ∀ i, blocks i ≠ [])
    (hblk_nodup : ∀ i, (blocks i).Nodup)
    (hblk_chain : ∀ i, (blocks i).IsChain G.Adj)
    (hblk_head : ∀ i, steps[i].1 ∈ bt.Q ((blocks i).head (hblk_ne i)))
    (hblk_last : ∀ i, steps[i].2 ∈ bt.Q ((blocks i).getLast (hblk_ne i)))
    (hblk_disj : ∀ i j : Fin steps.length, i ≠ j → ∀ x ∈ blocks i, x ∉ blocks j) :
    G.IsHamiltonian := by
  classical
  -- Choose one slot `slot w : Fin steps.length` with `steps[slot w].2 = w` for each `w : Fin bt.n`.
  choose slot hslot using hvisit
  have hslot_inj : Function.Injective slot := fun w₁ w₂ heq => by
    rw [← hslot w₁, ← hslot w₂, heq]
  -- Vertices already used in `blocks`.
  let used : Finset V := Finset.univ.biUnion (fun i => (blocks i).toFinset)
  -- For each unused vertex `x ∉ used`, pick an anchor node `anchor x ∈ bt.Q x`.
  let anchor : V → Fin bt.n := fun x => (bt.Q_nonempty x).choose
  have hanchor_mem : ∀ x : V, anchor x ∈ bt.Q x := fun x => (bt.Q_nonempty x).choose_spec
  -- Extra list of unused vertices to append immediately after block `i`.
  let extra (i : Fin steps.length) : List V :=
    (Finset.univ.filter (fun x : V => x ∉ used ∧ slot (anchor x) = i)).toList
  let aug (i : Fin steps.length) : List V := blocks i ++ extra i
  have haug_ne : ∀ i, aug i ≠ [] := fun i => List.append_ne_nil_of_left_ne_nil (hblk_ne i) _
  have haug_head : ∀ i, (aug i).head (haug_ne i) = (blocks i).head (hblk_ne i) := fun i =>
    List.head_append_of_ne_nil (hblk_ne i)
  have hextra_mem : ∀ i x, x ∈ extra i ↔ x ∉ used ∧ slot (anchor x) = i := fun i x => by
    simp [extra]
  have hextra_in_Q : ∀ i x, x ∈ extra i → steps[i].2 ∈ bt.Q x := fun i x hx => by
    have hsi := ((hextra_mem i x).mp hx).2
    rw [← hsi, hslot]
    exact hanchor_mem x
  have haug_last_in_Q : ∀ i, steps[i].2 ∈ bt.Q ((aug i).getLast (haug_ne i)) := fun i => by
    by_cases he : extra i = []
    · simp only [aug, he, List.append_nil]
      exact hblk_last i
    · have hgl : (aug i).getLast (haug_ne i) = (extra i).getLast he :=
        List.getLast_append_of_ne_nil _ he
      rw [hgl]
      exact hextra_in_Q i _ (List.getLast_mem he)
  have haug_nodup : ∀ i, (aug i).Nodup := fun i => by
    rw [List.nodup_append]
    refine ⟨hblk_nodup i, Finset.nodup_toList _, fun a ha b hb heq => ?_⟩
    subst heq
    have hna := ((hextra_mem i a).mp hb).1
    exact hna (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr ha⟩)
  have haug_disj : ∀ i j : Fin steps.length, i ≠ j → ∀ x ∈ aug i, x ∉ aug j := by
    intro i j hij x hxi hxj
    rcases List.mem_append.mp hxi with h1 | h1 <;> rcases List.mem_append.mp hxj with h2 | h2
    · exact hblk_disj i j hij x h1 h2
    · exact ((hextra_mem j x).mp h2).1
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr h1⟩)
    · exact ((hextra_mem i x).mp h1).1
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, List.mem_toFinset.mpr h2⟩)
    · exact hij (((hextra_mem i x).mp h1).2.symm.trans ((hextra_mem j x).mp h2).2)
  have haug_chain : ∀ i, (aug i).IsChain G.Adj := fun i => by
    rw [List.isChain_append]
    refine ⟨hblk_chain i, ?_, ?_⟩
    · refine List.isChain_iff_getElem.mpr fun k hk => ?_
      have hne_k : (extra i)[k]'(by omega) ≠ (extra i)[k + 1] := by
        intro heq
        have hnd_e : (extra i).Nodup := Finset.nodup_toList _
        have := nodup_getElem_eq hnd_e (by omega) hk heq
        omega
      exact bt.adj_of_inter _ _ hne_k (Finset.not_disjoint_iff.mpr
        ⟨steps[i].2, hextra_in_Q i _ (List.getElem_mem _), hextra_in_Q i _ (List.getElem_mem _)⟩)
    · intro a ha b hb
      have ha_eq : a = (blocks i).getLast (hblk_ne i) :=
        Option.some.inj (ha.symm.trans (List.getLast?_eq_some_getLast (hblk_ne i)))
      have he_ne : extra i ≠ [] := fun h => by rw [h] at hb; simp at hb
      have hb_eq : b = (extra i).head he_ne :=
        Option.some.inj (hb.symm.trans (List.head?_eq_some_head he_ne))
      have hab_ne : a ≠ b := by
        intro heq; subst heq
        have hma : a ∈ blocks i := ha_eq ▸ List.getLast_mem (hblk_ne i)
        have hmb : a ∈ extra i := hb_eq ▸ List.head_mem he_ne
        exact ((hextra_mem i a).mp hmb).1
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr hma⟩)
      exact bt.adj_of_inter a b hab_ne (Finset.not_disjoint_iff.mpr
        ⟨steps[i].2, ha_eq ▸ hblk_last i, hextra_in_Q i b (hb_eq ▸ List.head_mem he_ne)⟩)
  -- Flatten `List.ofFn aug`!
  let L : List V := (List.ofFn aug).flatten
  have hsteps_pos : 0 < steps.length := List.length_pos_of_ne_nil hne
  have hL_nodup : L.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      rcases List.mem_ofFn.mp hl with ⟨i, rfl⟩
      exact haug_nodup i
    · rw [List.pairwise_ofFn]
      intro i j hij
      exact fun x hxi hxj => haug_disj i j (ne_of_lt hij) x hxi hxj
  have hL_mem : ∀ x : V, x ∈ L := by
    intro x
    rw [List.mem_flatten]
    by_cases hx : x ∈ used
    · rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
      exact ⟨aug i, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_append_left _ (List.mem_toFinset.mp hxi)⟩
    · refine ⟨aug (slot (anchor x)), List.mem_ofFn.mpr ⟨slot (anchor x), rfl⟩,
        List.mem_append_right _ ((hextra_mem _ x).mpr ⟨hx, rfl⟩)⟩
  have hL_len : L.length = Fintype.card V := by
    have h1 : L.toFinset = Finset.univ := by ext x; simp [hL_mem x]
    have h2 := List.toFinset_card_of_nodup hL_nodup
    rw [h1, Finset.card_univ] at h2
    exact h2.symm
  have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  -- Helper: `flatten (List.ofFn aug)` is a chain, and its head / getLast are those of `aug 0` and `aug last`.
  have hflat_props : ∀ (k : ℕ) (hk : k < steps.length),
      ∃ (hpne : ((List.finRange (k + 1)).map (fun j => aug ⟨j.val, by omega⟩)).flatten ≠ []),
        (((List.finRange (k + 1)).map (fun j => aug ⟨j.val, by omega⟩)).flatten).head hpne =
          (aug ⟨0, hsteps_pos⟩).head (haug_ne _) ∧
        (((List.finRange (k + 1)).map (fun j => aug ⟨j.val, by omega⟩)).flatten).getLast hpne =
          (aug ⟨k, hk⟩).getLast (haug_ne _) ∧
        (((List.finRange (k + 1)).map (fun j => aug ⟨j.val, by omega⟩)).flatten).IsChain G.Adj := by
    intro k
    induction k with
    | zero =>
      intro hk
      have heq : ((List.finRange 1).map (fun j => aug ⟨j.val, by omega⟩)).flatten = aug ⟨0, hk⟩ := by
        simp [List.finRange_succ]
      refine ⟨by rw [heq]; exact haug_ne _, ?_, ?_, ?_⟩
      · have h0 : (⟨0, hk⟩ : Fin steps.length) = ⟨0, hsteps_pos⟩ := rfl
        simpa only [heq, h0]
      · simpa only [heq]
      · rw [heq]; exact haug_chain _
    | succ k ih =>
      intro hk
      obtain ⟨hpne, hph, hpl, hpch⟩ := ih (by omega)
      let Pprev := ((List.finRange (k + 1)).map (fun j => aug ⟨j.val, by omega⟩)).flatten
      let nxt := aug ⟨k + 1, hk⟩
      have hsplit : ((List.finRange (k + 2)).map (fun j => aug ⟨j.val, by omega⟩)).flatten =
          Pprev ++ nxt := by
        have hfr : (List.finRange (k + 2)).map (fun j => aug ⟨j.val, by omega⟩) =
            ((List.finRange (k + 1)).map (fun j => aug ⟨j.val, by omega⟩)) ++ [nxt] := by
          refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
          by_cases hlt : i < k + 1
          · rw [List.getElem_append_left (by simp [hlt])]; simp [hlt]
          · have hi_eq : i = k + 1 := by simp at hi1; omega
            subst hi_eq
            rw [List.getElem_append_right (by simp)]
            simp [nxt]
        rw [hfr, List.flatten_append, List.flatten_singleton]
      have hne_cur : Pprev ++ nxt ≠ [] := List.append_ne_nil_of_left_ne_nil hpne _
      refine ⟨by rw [hsplit]; exact hne_cur, ?_, ?_, ?_⟩
      · have h1 : (Pprev ++ nxt).head hne_cur = Pprev.head hpne := List.head_append_of_ne_nil hpne
        simpa only [hsplit] using h1.trans hph
      · have h1 : (Pprev ++ nxt).getLast hne_cur = nxt.getLast (haug_ne _) :=
          List.getLast_append_of_ne_nil _ (haug_ne _)
        simpa only [hsplit] using h1
      · rw [hsplit, List.isChain_append]
        refine ⟨hpch, haug_chain _, fun a ha b hb => ?_⟩
        have ha_eq : a = (aug ⟨k, by omega⟩).getLast (haug_ne _) :=
          (Option.some.inj (ha.symm.trans (List.getLast?_eq_some_getLast hpne))).trans hpl
        have hb_eq : b = (aug ⟨k + 1, hk⟩).head (haug_ne _) :=
          Option.some.inj (hb.symm.trans (List.head?_eq_some_head (haug_ne _)))
        have hab_ne : a ≠ b := by
          intro heq
          exact haug_disj ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by intro h; simp [Fin.ext_iff] at h) a
            (ha_eq ▸ List.getLast_mem (haug_ne _))
            (heq ▸ hb_eq ▸ List.head_mem (haug_ne _))
        have hstep_eq : steps[k].2 = steps[k + 1].1 := List.isChain_iff_getElem.mp hchain k hk
        have haQ : steps[k].2 ∈ bt.Q a := ha_eq ▸ haug_last_in_Q ⟨k, by omega⟩
        have hbQ : steps[k + 1].1 ∈ bt.Q b := by
          rw [hb_eq, haug_head]; exact hblk_head ⟨k + 1, hk⟩
        exact bt.adj_of_inter a b hab_ne
          (Finset.not_disjoint_iff.mpr ⟨steps[k].2, haQ, hstep_eq ▸ hbQ⟩)
  obtain ⟨hPne, hPh, hPl, hPch⟩ := hflat_props (steps.length - 1) (by omega)
  have hLeq : L = ((List.finRange (steps.length - 1 + 1)).map
      (fun j => aug ⟨j.val, by omega⟩)).flatten := by
    dsimp only [L]
    congr 1
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
    simp
  have hL_chain : L.IsChain G.Adj := hLeq ▸ hPch
  have hL_close : G.Adj (L.getLast hL_ne) (L.head hL_ne) := by
    have h1 : L.head hL_ne = (aug ⟨0, hsteps_pos⟩).head (haug_ne _) := by
      simpa [hLeq] using hPh
    have h2 : L.getLast hL_ne = (aug ⟨steps.length - 1, by omega⟩).getLast (haug_ne _) := by
      simpa [hLeq] using hPl
    rw [h1, h2]
    have hne_end : (aug ⟨steps.length - 1, by omega⟩).getLast (haug_ne _) ≠
        (aug ⟨0, hsteps_pos⟩).head (haug_ne _) := by
      intro heq
      have hlen_gt1 : 1 < L.length := by omega
      have h0_eq : L[0]'(by omega) = L.head hL_ne := (List.head_eq_getElem_zero hL_ne).symm
      have hl_eq : L[L.length - 1]'(by omega) = L.getLast hL_ne := (List.getLast_eq_getElem hL_ne).symm
      have hidx := nodup_getElem_eq hL_nodup (by omega) (by omega)
        (hl_eq.trans (h2.trans (heq.trans (h1.symm.trans h0_eq.symm))))
      omega
    have hlast_s0 : steps[steps.length - 1].2 = s₀ := by
      rw [← List.getLast_eq_getElem hne]; exact hlast
    have hhead_s0 : steps[0].1 = s₀ := by
      have : steps[0] = steps.head hne := by cases steps with | nil => exact (hne rfl).elim | cons _ _ => rfl
      rw [this]; exact hhead
    have hQ1 : s₀ ∈ bt.Q ((aug ⟨steps.length - 1, by omega⟩).getLast (haug_ne _)) := by
      rw [← hlast_s0]; exact haug_last_in_Q ⟨steps.length - 1, by omega⟩
    have hQ2 : s₀ ∈ bt.Q ((aug ⟨0, hsteps_pos⟩).head (haug_ne _)) := by
      rw [← hhead_s0, haug_head]; exact hblk_head ⟨0, hsteps_pos⟩
    exact bt.adj_of_inter _ _ hne_end (Finset.not_disjoint_iff.mpr ⟨s₀, hQ1, hQ2⟩)
  exact isHamiltonian_of_cyclic_list L (by omega) hL_nodup hL_mem hL_chain hL_close

/-- Splice remaining vertices into an open list of tree-anchored blocks between fixed endpoints
`u ≠ v` (`s₁ ∈ Q u`, `s₂ ∈ Q v`, `u, v ∉ blocks`) to obtain `HasHamiltonianPathBetween G u v`. -/
theorem splice_blocks_into_hamPath {G : SimpleGraph V} (bt : BaseTree G)
    {u v : V} (huv : u ≠ v) {s₁ s₂ : Fin bt.n}
    (hu_s1 : s₁ ∈ bt.Q u) (hv_s2 : s₂ ∈ bt.Q v)
    (steps : List (Fin bt.n × Fin bt.n)) (hne : steps ≠ [])
    (hhead : (steps.head hne).1 = s₁) (hlast : (steps.getLast hne).2 = s₂)
    (hchain : steps.IsChain (fun x y => x.2 = y.1))
    (hvisit : ∀ w : Fin bt.n, w = s₁ ∨ ∃ i : Fin steps.length, steps[i].2 = w)
    (blocks : Fin steps.length → List V)
    (hblk_ne : ∀ i, blocks i ≠ [])
    (hblk_nodup : ∀ i, (blocks i).Nodup)
    (hblk_chain : ∀ i, (blocks i).IsChain G.Adj)
    (hblk_head : ∀ i, steps[i].1 ∈ bt.Q ((blocks i).head (hblk_ne i)))
    (hblk_last : ∀ i, steps[i].2 ∈ bt.Q ((blocks i).getLast (hblk_ne i)))
    (hblk_disj : ∀ i j : Fin steps.length, i ≠ j → ∀ x ∈ blocks i, x ∉ blocks j)
    (hu_not : ∀ i, u ∉ blocks i) (hv_not : ∀ i, v ∉ blocks i) :
    HasHamiltonianPathBetween G u v := by
  classical
  -- Slot function: `none` = right after `u` (at `s₁`), `some i` = right after `blocks i` (at `steps[i].2`).
  have hslot_ex : ∀ w : Fin bt.n, ∃ sl : Option (Fin steps.length),
      match sl with | none => w = s₁ | some i => steps[i].2 = w := fun w => by
    rcases hvisit w with rfl | ⟨i, hi⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some i, hi⟩
  choose slot hslot using hslot_ex
  let used : Finset V := insert u (insert v (Finset.univ.biUnion (fun i => (blocks i).toFinset)))
  let anchor : V → Fin bt.n := fun x => (bt.Q_nonempty x).choose
  have hanchor_mem : ∀ x : V, anchor x ∈ bt.Q x := fun x => (bt.Q_nonempty x).choose_spec
  let extra0 : List V :=
    (Finset.univ.filter (fun x : V => x ∉ used ∧ slot (anchor x) = none)).toList
  let extra (i : Fin steps.length) : List V :=
    (Finset.univ.filter (fun x : V => x ∉ used ∧ slot (anchor x) = some i)).toList
  let aug (i : Fin steps.length) : List V := blocks i ++ extra i
  have haug_ne : ∀ i, aug i ≠ [] := fun i => List.append_ne_nil_of_left_ne_nil (hblk_ne i) _
  have haug_head : ∀ i, (aug i).head (haug_ne i) = (blocks i).head (hblk_ne i) := fun i =>
    List.head_append_of_ne_nil (hblk_ne i)
  have hextra0_mem : ∀ x, x ∈ extra0 ↔ x ∉ used ∧ slot (anchor x) = none := fun x => by simp [extra0]
  have hextra_mem : ∀ i x, x ∈ extra i ↔ x ∉ used ∧ slot (anchor x) = some i := fun i x => by simp [extra]
  have hextra0_Q : ∀ x ∈ extra0, s₁ ∈ bt.Q x := fun x hx => by
    have hs := hslot (anchor x)
    rw [((hextra0_mem x).mp hx).2] at hs
    exact hs ▸ hanchor_mem x
  have hextra_Q : ∀ i x, x ∈ extra i → steps[i].2 ∈ bt.Q x := fun i x hx => by
    have hs := hslot (anchor x)
    rw [((hextra_mem i x).mp hx).2] at hs
    exact hs ▸ hanchor_mem x
  have haug_last_Q : ∀ i, steps[i].2 ∈ bt.Q ((aug i).getLast (haug_ne i)) := fun i => by
    by_cases he : extra i = []
    · simp only [aug, he, List.append_nil]; exact hblk_last i
    · rw [List.getLast_append_of_ne_nil _ he]
      exact hextra_Q i _ (List.getLast_mem he)
  have haug_nodup : ∀ i, (aug i).Nodup := fun i => by
    rw [List.nodup_append]
    refine ⟨hblk_nodup i, Finset.nodup_toList _, fun a ha b hb heq => ?_⟩
    subst heq
    exact ((hextra_mem i a).mp hb).1
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr ha⟩)))
  have haug_disj : ∀ i j : Fin steps.length, i ≠ j → ∀ x ∈ aug i, x ∉ aug j := by
    intro i j hij x hxi hxj
    rcases List.mem_append.mp hxi with h1 | h1 <;> rcases List.mem_append.mp hxj with h2 | h2
    · exact hblk_disj i j hij x h1 h2
    · exact ((hextra_mem j x).mp h2).1
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr h1⟩)))
    · exact ((hextra_mem i x).mp h1).1
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, List.mem_toFinset.mpr h2⟩)))
    · exact hij (Option.some.inj (((hextra_mem i x).mp h1).2.symm.trans ((hextra_mem j x).mp h2).2))
  have haug_chain : ∀ i, (aug i).IsChain G.Adj := fun i => by
    rw [List.isChain_append]
    refine ⟨hblk_chain i, ?_, ?_⟩
    · refine List.isChain_iff_getElem.mpr fun k hk => ?_
      have hne_k : (extra i)[k]'(by omega) ≠ (extra i)[k + 1] := by
        intro heq
        have hnd_e : (extra i).Nodup := Finset.nodup_toList _
        have := nodup_getElem_eq hnd_e (by omega) hk heq
        omega
      exact bt.adj_of_inter _ _ hne_k (Finset.not_disjoint_iff.mpr
        ⟨steps[i].2, hextra_Q i _ (List.getElem_mem _), hextra_Q i _ (List.getElem_mem _)⟩)
    · intro a ha b hb
      have ha_eq : a = (blocks i).getLast (hblk_ne i) :=
        Option.some.inj (ha.symm.trans (List.getLast?_eq_some_getLast (hblk_ne i)))
      have he_ne : extra i ≠ [] := fun h => by rw [h] at hb; simp at hb
      have hb_eq : b = (extra i).head he_ne :=
        Option.some.inj (hb.symm.trans (List.head?_eq_some_head he_ne))
      have hab_ne : a ≠ b := by
        intro heq; subst heq
        exact ((hextra_mem i a).mp (hb_eq ▸ List.head_mem he_ne)).1
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              List.mem_toFinset.mpr (ha_eq ▸ List.getLast_mem (hblk_ne i))⟩)))
      exact bt.adj_of_inter a b hab_ne (Finset.not_disjoint_iff.mpr
        ⟨steps[i].2, ha_eq ▸ hblk_last i, hextra_Q i b (hb_eq ▸ List.head_mem he_ne)⟩)
  -- Build middle list `M := (List.ofFn aug).flatten` and full list `L := (u :: extra0) ++ M ++ [v]`.
  let M : List V := (List.ofFn aug).flatten
  have hsteps_pos : 0 < steps.length := List.length_pos_of_ne_nil hne
  have hM_nodup : M.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases List.mem_ofFn.mp hl with ⟨i, rfl⟩; exact haug_nodup i
    · rw [List.pairwise_ofFn]; intro i j hij x hxi hxj
      exact haug_disj i j (ne_of_lt hij) x hxi hxj
  have hflat_props : ∀ (k : ℕ) (hk : k < steps.length),
      ∃ (hpne : ((List.finRange (k + 1)).map (fun j => aug ⟨j.val, by omega⟩)).flatten ≠ []),
        (((List.finRange (k + 1)).map (fun j => aug ⟨j.val, by omega⟩)).flatten).head hpne =
          (aug ⟨0, hsteps_pos⟩).head (haug_ne _) ∧
        (((List.finRange (k + 1)).map (fun j => aug ⟨j.val, by omega⟩)).flatten).getLast hpne =
          (aug ⟨k, hk⟩).getLast (haug_ne _) ∧
        (((List.finRange (k + 1)).map (fun j => aug ⟨j.val, by omega⟩)).flatten).IsChain G.Adj := by
    intro k
    induction k with
    | zero =>
      intro hk
      have heq : ((List.finRange 1).map (fun j => aug ⟨j.val, by omega⟩)).flatten = aug ⟨0, hk⟩ := by
        simp [List.finRange_succ]
      refine ⟨by rw [heq]; exact haug_ne _, ?_, ?_, ?_⟩
      · have h0 : (⟨0, hk⟩ : Fin steps.length) = ⟨0, hsteps_pos⟩ := rfl
        simpa only [heq, h0]
      · simpa only [heq]
      · rw [heq]; exact haug_chain _
    | succ k ih =>
      intro hk
      obtain ⟨hpne, hph, hpl, hpch⟩ := ih (by omega)
      let Pprev := ((List.finRange (k + 1)).map (fun j => aug ⟨j.val, by omega⟩)).flatten
      let nxt := aug ⟨k + 1, hk⟩
      have hsplit : ((List.finRange (k + 2)).map (fun j => aug ⟨j.val, by omega⟩)).flatten =
          Pprev ++ nxt := by
        have hfr : (List.finRange (k + 2)).map (fun j => aug ⟨j.val, by omega⟩) =
            ((List.finRange (k + 1)).map (fun j => aug ⟨j.val, by omega⟩)) ++ [nxt] := by
          refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
          by_cases hlt : i < k + 1
          · rw [List.getElem_append_left (by simp [hlt])]; simp [hlt]
          · have hi_eq : i = k + 1 := by simp at hi1; omega
            subst hi_eq
            rw [List.getElem_append_right (by simp)]
            simp [nxt]
        rw [hfr, List.flatten_append, List.flatten_singleton]
      have hne_cur : Pprev ++ nxt ≠ [] := List.append_ne_nil_of_left_ne_nil hpne _
      refine ⟨by rw [hsplit]; exact hne_cur, ?_, ?_, ?_⟩
      · have h1 : (Pprev ++ nxt).head hne_cur = Pprev.head hpne := List.head_append_of_ne_nil hpne
        simpa only [hsplit] using h1.trans hph
      · have h1 : (Pprev ++ nxt).getLast hne_cur = nxt.getLast (haug_ne _) :=
          List.getLast_append_of_ne_nil _ (haug_ne _)
        simpa only [hsplit] using h1
      · rw [hsplit, List.isChain_append]
        refine ⟨hpch, haug_chain _, fun a ha b hb => ?_⟩
        have ha_eq : a = (aug ⟨k, by omega⟩).getLast (haug_ne _) :=
          (Option.some.inj (ha.symm.trans (List.getLast?_eq_some_getLast hpne))).trans hpl
        have hb_eq : b = (aug ⟨k + 1, hk⟩).head (haug_ne _) :=
          Option.some.inj (hb.symm.trans (List.head?_eq_some_head (haug_ne _)))
        have hab_ne : a ≠ b := by
          intro heq
          exact haug_disj ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by intro h; simp [Fin.ext_iff] at h) a
            (ha_eq ▸ List.getLast_mem (haug_ne _)) (heq ▸ hb_eq ▸ List.head_mem (haug_ne _))
        have hstep_eq : steps[k].2 = steps[k + 1].1 := List.isChain_iff_getElem.mp hchain k hk
        exact bt.adj_of_inter a b hab_ne (Finset.not_disjoint_iff.mpr
          ⟨steps[k].2, ha_eq ▸ haug_last_Q ⟨k, by omega⟩,
            hstep_eq ▸ hb_eq ▸ (haug_head ⟨k + 1, hk⟩).symm ▸ hblk_head ⟨k + 1, hk⟩⟩)
  obtain ⟨hPne, hPh, hPl, hPch⟩ := hflat_props (steps.length - 1) (by omega)
  have hMeq : M = ((List.finRange (steps.length - 1 + 1)).map
      (fun j => aug ⟨j.val, by omega⟩)).flatten := by
    dsimp only [M]; congr 1
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => by simp
  have hMne : M ≠ [] := hMeq.symm ▸ hPne
  have hMhead : M.head hMne = (aug ⟨0, hsteps_pos⟩).head (haug_ne _) := by simpa [hMeq] using hPh
  have hMlast : M.getLast hMne = (aug ⟨steps.length - 1, by omega⟩).getLast (haug_ne _) := by
    simpa [hMeq] using hPl
  have hMchain : M.IsChain G.Adj := hMeq ▸ hPch
  have hu_notM : u ∉ M := by
    rw [List.mem_flatten]; rintro ⟨l, hl, hlu⟩
    rcases List.mem_ofFn.mp hl with ⟨i, rfl⟩
    rcases List.mem_append.mp hlu with h1 | h2
    · exact hu_not i h1
    · exact ((hextra_mem i u).mp h2).1 (Finset.mem_insert_self u _)
  have hv_notM : v ∉ M := by
    rw [List.mem_flatten]; rintro ⟨l, hl, hlv⟩
    rcases List.mem_ofFn.mp hl with ⟨i, rfl⟩
    rcases List.mem_append.mp hlv with h1 | h2
    · exact hv_not i h1
    · exact ((hextra_mem i v).mp h2).1 (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))
  have hextra0_disjM : ∀ x ∈ extra0, x ∉ M := by
    intro x hx hxM
    rw [List.mem_flatten] at hxM
    rcases hxM with ⟨l, hl, hxl⟩
    rcases List.mem_ofFn.mp hl with ⟨i, rfl⟩
    rcases List.mem_append.mp hxl with h1 | h2
    · exact ((hextra0_mem x).mp hx).1
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr h1⟩)))
    · have h1 := ((hextra0_mem x).mp hx).2
      have h2' := ((hextra_mem i x).mp h2).2
      rw [h1] at h2'; cases h2'
  let pref := u :: extra0
  have hpref_ne : pref ≠ [] := List.cons_ne_nil _ _
  have hpref_nodup : pref.Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun hu => ((hextra0_mem u).mp hu).1 (Finset.mem_insert_self u _), Finset.nodup_toList _⟩
  have hpref_Q : ∀ x ∈ pref, s₁ ∈ bt.Q x := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hu_s1
    · exact hextra0_Q x hx'
  have hpref_chain : pref.IsChain G.Adj := by
    refine List.isChain_iff_getElem.mpr fun k hk => ?_
    have hne_k : pref[k]'(by omega) ≠ pref[k + 1] := by
      intro heq
      have := nodup_getElem_eq hpref_nodup (by omega) hk heq
      omega
    exact bt.adj_of_inter _ _ hne_k (Finset.not_disjoint_iff.mpr
      ⟨s₁, hpref_Q _ (List.getElem_mem _), hpref_Q _ (List.getElem_mem _)⟩)
  let L : List V := (pref ++ M) ++ [v]
  have hLne : L ≠ [] := by simp [L]
  have hLhead : L.head hLne = u := by simp [L, pref]
  have hLlast : L.getLast hLne = v := by simp [L]
  have hLnodup : L.Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hpref_nodup, hM_nodup, fun a ha b hb heq => ?_⟩, List.nodup_singleton v,
      fun a ha b hb heq => ?_⟩
    · subst heq
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hu_notM hb
      · exact hextra0_disjM a ha' hb
    · rw [List.mem_singleton.mp hb] at heq
      rw [heq] at ha
      rcases List.mem_append.mp ha with h1 | h2
      · rcases List.mem_cons.mp h1 with h1' | h1'
        · exact huv h1'.symm
        · exact ((hextra0_mem v).mp h1').1 (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))
      · exact hv_notM h2
  have hLmem : ∀ x : V, x ∈ L := by
    intro x
    simp only [L, pref, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    by_cases hxu : x = u
    · exact Or.inl (Or.inl (Or.inl hxu))
    · by_cases hxv : x = v
      · exact Or.inr hxv
      · by_cases hxin : x ∈ Finset.univ.biUnion (fun i => (blocks i).toFinset)
        · rcases Finset.mem_biUnion.mp hxin with ⟨i, _, hxi⟩
          exact Or.inl (Or.inr (List.mem_flatten.mpr
            ⟨aug i, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_append_left _ (List.mem_toFinset.mp hxi)⟩))
        · have hxnot : x ∉ used := by simp [used, hxu, hxv, hxin]
          cases hsl : slot (anchor x) with
          | none => exact Or.inl (Or.inl (Or.inr ((hextra0_mem x).mpr ⟨hxnot, hsl⟩)))
          | some i =>
            exact Or.inl (Or.inr (List.mem_flatten.mpr
              ⟨aug i, List.mem_ofFn.mpr ⟨i, rfl⟩,
                List.mem_append_right _ ((hextra_mem i x).mpr ⟨hxnot, hsl⟩)⟩))
  have hLchain : L.IsChain G.Adj := by
    rw [List.isChain_append, List.isChain_append]
    refine ⟨⟨hpref_chain, hMchain, fun a ha b hb => ?_⟩, List.isChain_singleton v,
      fun a ha b hb => ?_⟩
    · have ha_eq : a = pref.getLast hpref_ne :=
        Option.some.inj (ha.symm.trans (List.getLast?_eq_some_getLast hpref_ne))
      have hb_eq : b = M.head hMne :=
        Option.some.inj (hb.symm.trans (List.head?_eq_some_head hMne))
      have hab_ne : a ≠ b := by
        intro heq; subst heq
        have hma : a ∈ pref := ha_eq ▸ List.getLast_mem hpref_ne
        have hmb : a ∈ M := hb_eq ▸ List.head_mem hMne
        rcases List.mem_cons.mp hma with rfl | hma'
        · exact hu_notM hmb
        · exact hextra0_disjM a hma' hmb
      have hhead_s1 : steps[0].1 = s₁ := by
        have : steps[0] = steps.head hne := by cases steps with | nil => exact (hne rfl).elim | cons _ _ => rfl
        rw [this]; exact hhead
      have haQ : s₁ ∈ bt.Q a := hpref_Q a (ha_eq ▸ List.getLast_mem hpref_ne)
      have hbQ : s₁ ∈ bt.Q b := by
        rw [hb_eq, hMhead, haug_head, ← hhead_s1]; exact hblk_head ⟨0, hsteps_pos⟩
      exact bt.adj_of_inter a b hab_ne (Finset.not_disjoint_iff.mpr ⟨s₁, haQ, hbQ⟩)
    · have ha_eq : a = M.getLast hMne := by
        have : (pref ++ M).getLast? = M.getLast? := List.getLast?_append_of_ne_nil pref hMne
        exact Option.some.inj (ha.symm.trans (this.trans (List.getLast?_eq_some_getLast hMne)))
      have hb_eq : b = v := Option.some.inj (hb.symm.trans rfl)
      have hab_ne : a ≠ b := by
        intro heq; rw [hb_eq] at heq; exact hv_notM (heq ▸ ha_eq ▸ List.getLast_mem hMne)
      have hlast_s2 : steps[steps.length - 1].2 = s₂ := by
        rw [← List.getLast_eq_getElem hne]; exact hlast
      have haQ : s₂ ∈ bt.Q a := by
        rw [ha_eq, hMlast, ← hlast_s2]; exact haug_last_Q ⟨steps.length - 1, by omega⟩
      exact bt.adj_of_inter a b hab_ne (Finset.not_disjoint_iff.mpr ⟨s₂, haQ, hb_eq ▸ hv_s2⟩)
  exact hasHamPathBetween_of_list L hLne hLhead hLlast hLnodup hLmem hLchain

/-- Orient a hyperedge `h ∈ (bt.hypergraphSystem Z).edges s(a, b)` into a 1- or 2-vertex
`G`-chain starting in `Q a` and ending in `Q b`. -/
theorem hyperedge_to_block {G : SimpleGraph V} [DecidableRel G.Adj] (bt : BaseTree G)
    (Z : Finset V) {a b : Fin bt.n} (hab : bt.T.Adj a b)
    {h : Finset {x : V // x ∈ bt.U \ Z}}
    (hh : h ∈ (bt.hypergraphSystem Z).edges s(a, b)) :
    ∃ (L : List V) (hne : L ≠ []),
      L.Nodup ∧ L.IsChain G.Adj ∧
      a ∈ bt.Q (L.head hne) ∧ b ∈ bt.Q (L.getLast hne) ∧
      ∀ x ∈ L, ∃ hx : x ∈ bt.U \ Z, ⟨x, hx⟩ ∈ h := by
  rcases (bt.hypergraphSystem Z).edges_valid s(a, b) (SimpleGraph.mem_edgeFinset.mpr hab) h hh with
    ⟨x, rfl, hx⟩ | ⟨x, y, hxy, rfl, t, u, htu, ht, hu⟩
  · refine ⟨[x.1], by simp, List.nodup_singleton _, List.isChain_singleton _,
      hx a (Sym2.mem_mk_left a b), hx b (Sym2.mem_mk_right a b), fun z hz => ?_⟩
    rw [List.mem_singleton.mp hz]; exact ⟨x.2, Finset.mem_singleton_self x⟩
  · obtain ⟨hadj, _, _, _, _, _⟩ := bt.hypergraphSystem_pair_adj Z hxy hh
    have hxy_val : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    rw [Sym2.eq_iff] at htu
    rcases htu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨[x.1, y.1], by simp, by simp [hxy_val], by simp [hadj], ht, hu, fun z hz => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨x.2, by simp⟩
      · exact ⟨y.2, by simp⟩
    · refine ⟨[y.1, x.1], by simp, by simp [hxy_val.symm], by simp [hadj.symm], hu, ht, fun z hz => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨y.2, by simp⟩
      · exact ⟨x.2, by simp⟩

/-- `l.countP p` equals the number of indices `i : Fin l.length` with `p l[i] = true`. -/
theorem list_countP_eq_card_fin_filter {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = (Finset.univ.filter (fun i : Fin l.length => p l[i] = true)).card := by
  have hl : (List.finRange l.length).map (fun i => l[i]) = l :=
    List.ext_getElem (by simp) (by simp)
  have h1 : l.countP p = ((List.finRange l.length).filter (fun i => p l[i])).length := by
    conv_lhs => rw [← hl]
    rw [List.countP_map, List.countP_eq_length_filter]
    rfl
  rw [h1]
  have hnd : ((List.finRange l.length).filter (fun i => p l[i])).Nodup :=
    (List.nodup_finRange l.length).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

/-- Predicate checking whether index `i` is the first occurrence in `steps` of its undirected edge. -/
def stepIsFirst {W : Type*} [DecidableEq W] (steps : List (W × W)) (i : Fin steps.length) : Bool :=
  decide (∀ j : Fin steps.length, j.val < i.val →
    s(steps[j].1, steps[j].2) ≠ s(steps[i].1, steps[i].2))

/-- If an undirected edge `e` appears at most twice in `steps`, then any two distinct visits `i ≠ j`
to `e` have opposite `stepIsFirst` values. -/
theorem stepIsFirst_ne_of_countP_le_two {W : Type*} [DecidableEq W]
    (steps : List (W × W)) {e : Sym2 W}
    (hcnt : steps.countP (fun x => decide (s(x.1, x.2) = e)) ≤ 2)
    {i j : Fin steps.length} (hij : i ≠ j)
    (hi : s(steps[i].1, steps[i].2) = e) (hj : s(steps[j].1, steps[j].2) = e) :
    stepIsFirst steps i ≠ stepIsFirst steps j := by
  suffices hlt : ∀ a b : Fin steps.length, a.val < b.val →
      s(steps[a].1, steps[a].2) = e → s(steps[b].1, steps[b].2) = e →
      stepIsFirst steps a = true ∧ stepIsFirst steps b = false by
    rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
    · obtain ⟨h1, h2⟩ := hlt i j h hi hj; rw [h1, h2]; decide
    · obtain ⟨h1, h2⟩ := hlt j i h hj hi; rw [h1, h2]; decide
  intro a b hab ha hb
  have hb_false : stepIsFirst steps b = false := by
    simp only [stepIsFirst, decide_eq_false_iff_not, not_forall, not_not]
    exact ⟨a, hab, ha.trans hb.symm⟩
  refine ⟨?_, hb_false⟩
  by_contra ha_not
  have ha_false : stepIsFirst steps a = false := by cases h : stepIsFirst steps a <;> simp_all
  simp only [stepIsFirst, decide_eq_false_iff_not, not_forall, not_not] at ha_false
  obtain ⟨k, hka, hke⟩ := ha_false
  have hk : s(steps[k].1, steps[k].2) = e := hke.trans ha
  have hsub : ({k, a, b} : Finset (Fin steps.length)) ⊆
      Finset.univ.filter (fun idx : Fin steps.length =>
        decide (s(steps[idx].1, steps[idx].2) = e) = true) := by
    intro idx hidx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    rcases hidx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({k, a, b} : Finset (Fin steps.length)).card = 3 := by
    have h1 : k ≠ a := fun h => by subst h; omega
    have h2 : k ≠ b := fun h => by subst h; omega
    have h3 : a ≠ b := fun h => by subst h; omega
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
  have hle := Finset.card_le_card hsub
  have hcnt_eq := list_countP_eq_card_fin_filter steps (fun x => decide (s(x.1, x.2) = e))
  rw [hcard3, ← hcnt_eq] at hle
  omega

/-- If an undirected edge `e` appears only once in `steps`, its unique visit has `stepIsFirst = true`. -/
theorem stepIsFirst_eq_true_of_countP_eq_one {W : Type*} [DecidableEq W]
    (steps : List (W × W)) {e : Sym2 W}
    (hcnt : steps.countP (fun x => decide (s(x.1, x.2) = e)) = 1)
    {i : Fin steps.length} (hi : s(steps[i].1, steps[i].2) = e) :
    stepIsFirst steps i = true := by
  simp only [stepIsFirst, decide_eq_true_eq]
  intro j hji heq
  have hj : s(steps[j].1, steps[j].2) = e := heq.trans hi
  have hsub : ({j, i} : Finset (Fin steps.length)) ⊆
      Finset.univ.filter (fun idx : Fin steps.length =>
        decide (s(steps[idx].1, steps[idx].2) = e) = true) := by
    intro idx hidx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    rcases hidx with rfl | rfl <;> assumption
  have hne : j ≠ i := fun h => by subst h; omega
  have hle := Finset.card_le_card hsub
  have hcnt_eq := list_countP_eq_card_fin_filter steps (fun x => decide (s(x.1, x.2) = e))
  rw [Finset.card_pair hne, ← hcnt_eq] at hle
  omega

/-- **Lemma `lem:sdr`**: If the base-tree hypergraph system `(A_e)_{e ∈ E(T)}` has a `q`-SDR
with `q(e) = 2` for black edges and `q(e) = 1` for gray edges, and `3 ≤ |V(G)|`, then `G` is
Hamiltonian. -/
theorem sdr_gives_isHamiltonian {G : SimpleGraph V} [DecidableRel G.Adj] (bt : BaseTree G)
    (hcard : 3 ≤ Fintype.card V)
    (hsdr : HasQSDR (bt.hypergraphSystem ∅) (fun e => if e ∈ bt.E_gray then 1 else 2)) :
    G.IsHamiltonian := by
  classical
  obtain ⟨M, hMsub, hMdisj, hMcross⟩ := hsdr
  let s₀ : Fin bt.n := ⟨0, by have := bt.card_ge_two; omega⟩
  obtain ⟨P, hP, steps, hne, hadj, hhead, hlast, hchain, hcnt, hvisit⟩ :=
    exists_tree_path_doubleBranch_walk bt.isTree (by simpa using bt.card_ge_two) s₀ s₀
  have hPnil : P = .nil := (bt.isTree.existsUnique_path s₀ s₀).unique hP SimpleGraph.Walk.IsPath.nil
  have hcnt2 : ∀ e ∈ bt.T.edgeFinset,
      steps.countP (fun x => decide (s(x.1, x.2) = e)) = 2 := by
    intro e he; have := hcnt e he; rwa [hPnil, SimpleGraph.Walk.edges_nil, if_neg (by simp)] at this
  have hvisit_all : ∀ w : Fin bt.n, ∃ i : Fin steps.length, steps[i].2 = w := by
    intro w
    rcases hvisit w with rfl | ⟨i, hi⟩
    · refine ⟨⟨steps.length - 1, by have := List.length_pos_of_ne_nil hne; omega⟩, ?_⟩
      change (steps[steps.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega)).2 = s₀
      rw [← List.getLast_eq_getElem hne]; exact hlast
    · exact ⟨i, hi⟩
  -- For each `e`, pick total functions `h1, h2 : Sym2 (Fin bt.n) → Finset _` (zero subtypes!).
  have hh1_ex : ∀ e : Sym2 (Fin bt.n), ∃ h : Finset {x : V // x ∈ bt.U \ ∅},
      e ∈ bt.T.edgeFinset → h ∈ M e := by
    intro e
    by_cases he : e ∈ bt.T.edgeFinset
    · obtain ⟨_, hcard_e⟩ := hMsub e he
      have hpos : 0 < (M e).card := by dsimp only at hcard_e; split_ifs at hcard_e <;> omega
      obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
      exact ⟨h, fun _ => hh⟩
    · exact ⟨∅, fun h => (he h).elim⟩
  obtain ⟨h1, hh1_mem⟩ := Classical.axiomOfChoice hh1_ex
  have hh2_ex : ∀ e : Sym2 (Fin bt.n), ∃ h : Finset {x : V // x ∈ bt.U \ ∅},
      e ∈ bt.T.edgeFinset → e ∉ bt.E_gray → h ∈ M e ∧ h ≠ h1 e := by
    intro e
    by_cases he : e ∈ bt.T.edgeFinset ∧ e ∉ bt.E_gray
    · obtain ⟨_, hcard_e⟩ := hMsub e he.1
      simp only [he.2, ↓reduceIte] at hcard_e
      have hgt1 : 1 < (M e).card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
      by_cases ha1 : a = h1 e
      · exact ⟨b, fun _ _ => ⟨hb, fun h => hab (ha1.trans h.symm)⟩⟩
      · exact ⟨a, fun _ _ => ⟨ha, ha1⟩⟩
    · exact ⟨∅, fun h1' h2' => (he ⟨h1', h2'⟩).elim⟩
  obtain ⟨h2, hh2_spec⟩ := Classical.axiomOfChoice hh2_ex
  -- Step 4: Choose blocks directly with pure-Prop `Or` provenance (zero subtypes/dite!).
  have hstep_ex : ∀ i : Fin steps.length,
      ∃ (L : List V) (hneL : L ≠ []),
        L.Nodup ∧ L.IsChain G.Adj ∧
        steps[i].1 ∈ bt.Q (L.head hneL) ∧ steps[i].2 ∈ bt.Q (L.getLast hneL) ∧
        ((∃ eg : {e // e ∈ bt.E_gray}, eg.1 = s(steps[i].1, steps[i].2) ∧
            stepIsFirst steps i = false ∧ L = [bt.grayOwner eg]) ∨
         (∃ hh ∈ M s(steps[i].1, steps[i].2),
            (stepIsFirst steps i = true → hh = h1 s(steps[i].1, steps[i].2)) ∧
            (stepIsFirst steps i = false → s(steps[i].1, steps[i].2) ∉ bt.E_gray ∧ hh = h2 s(steps[i].1, steps[i].2)) ∧
            ∀ x ∈ L, ∃ hx : x ∈ bt.U \ ∅, ⟨x, hx⟩ ∈ hh)) := by
    intro i
    have hab : bt.T.Adj steps[i].1 steps[i].2 := hadj steps[i] (List.getElem_mem _)
    have he : s(steps[i].1, steps[i].2) ∈ bt.T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
    by_cases hG : s(steps[i].1, steps[i].2) ∈ bt.E_gray ∧ stepIsFirst steps i = false
    · refine ⟨[bt.grayOwner ⟨_, hG.1⟩], by simp, List.nodup_singleton _, List.isChain_singleton _,
        (bt.grayOwner_Q_iff ⟨_, hG.1⟩ steps[i].1).mpr (Sym2.mem_mk_left _ _),
        (bt.grayOwner_Q_iff ⟨_, hG.1⟩ steps[i].2).mpr (Sym2.mem_mk_right _ _),
        Or.inl ⟨⟨_, hG.1⟩, rfl, hG.2, rfl⟩⟩
    · by_cases hf : stepIsFirst steps i = true
      · obtain ⟨L, hneL, hnod, hch, hhd, hlt, hmem⟩ :=
          hyperedge_to_block bt ∅ hab ((hMsub _ he).1 (hh1_mem _ he))
        exact ⟨L, hneL, hnod, hch, hhd, hlt, Or.inr ⟨h1 _, hh1_mem _ he,
          fun _ => rfl, fun h => (by rw [hf] at h; cases h), hmem⟩⟩
      · have hng : s(steps[i].1, steps[i].2) ∉ bt.E_gray := fun hg => hG ⟨hg, Bool.eq_false_iff.mpr hf⟩
        obtain ⟨L, hneL, hnod, hch, hhd, hlt, hmem⟩ :=
          hyperedge_to_block bt ∅ hab ((hMsub _ he).1 (hh2_spec _ he hng).1)
        exact ⟨L, hneL, hnod, hch, hhd, hlt, Or.inr ⟨h2 _, (hh2_spec _ he hng).1,
          fun h => (hf h).elim, fun _ => ⟨hng, rfl⟩, hmem⟩⟩
  choose blocks hblk_ne hblk_nodup hblk_chain hblk_head hblk_last hblk_prov using hstep_ex
  have hblk_disj : ∀ i j : Fin steps.length, i ≠ j → ∀ x ∈ blocks i, x ∉ blocks j := by
    intro i j hij x hxi hxj
    have hei : s(steps[i].1, steps[i].2) ∈ bt.T.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr (hadj steps[i] (List.getElem_mem _))
    have hej : s(steps[j].1, steps[j].2) ∈ bt.T.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr (hadj steps[j] (List.getElem_mem _))
    rcases hblk_prov i with ⟨egi, hegi, hfi, hbi⟩ | ⟨hhi, hhiM, hhi1, hhi2, hbi⟩ <;>
      rcases hblk_prov j with ⟨egj, hegj, hfj, hbj⟩ | ⟨hhj, hhjM, hhj1, hhj2, hbj⟩
    · rw [hbi, List.mem_singleton] at hxi; rw [hbj, List.mem_singleton] at hxj
      have heq_eg : egi = egj := bt.grayOwner_injective (hxi.symm.trans hxj)
      have he_eq : s(steps[i].1, steps[i].2) = s(steps[j].1, steps[j].2) :=
        hegi.symm.trans ((congrArg Subtype.val heq_eg).trans hegj)
      exact stepIsFirst_ne_of_countP_le_two steps (by rw [hcnt2 _ hei]) hij rfl he_eq.symm
        (hfi.trans hfj.symm)
    · rw [hbi, List.mem_singleton] at hxi
      obtain ⟨hxU, _⟩ := hbj x hxj
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxU).1).2 (hxi ▸ bt.grayOwner_mem_I egi)
    · rw [hbj, List.mem_singleton] at hxj
      obtain ⟨hxU, _⟩ := hbi x hxi
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxU).1).2 (hxj ▸ bt.grayOwner_mem_I egj)
    · obtain ⟨hxU, hmem_i⟩ := hbi x hxi
      obtain ⟨hxU', hmem_j⟩ := hbj x hxj
      by_cases heq : s(steps[i].1, steps[i].2) = s(steps[j].1, steps[j].2)
      · have hne_f := stepIsFirst_ne_of_countP_le_two steps (by rw [hcnt2 _ hei]) hij rfl heq.symm
        have hne_h : hhi ≠ hhj := by
          by_cases hfi : stepIsFirst steps i = true <;> by_cases hfj : stepIsFirst steps j = true
          · exact (hne_f (hfi.trans hfj.symm)).elim
          · have hfj' : stepIsFirst steps j = false := Bool.eq_false_iff.mpr hfj
            have h1i := hhi1 hfi
            obtain ⟨hng, h1j⟩ := hhj2 hfj'
            rw [h1i, h1j, heq]; exact (hh2_spec _ hej hng).2.symm
          · have hfi' : stepIsFirst steps i = false := Bool.eq_false_iff.mpr hfi
            obtain ⟨hng, h1i⟩ := hhi2 hfi'
            have h1j := hhj1 hfj
            rw [h1i, h1j, ← heq]; exact (hh2_spec _ hei hng).2
          · exact (hne_f ((Bool.eq_false_iff.mpr hfi).trans (Bool.eq_false_iff.mpr hfj).symm)).elim
        exact Finset.disjoint_left.mp (hMdisj _ hei hhiM (heq ▸ hhjM) hne_h) hmem_i hmem_j
      · exact Finset.disjoint_left.mp (hMcross _ hei _ hej heq hhi hhiM hhj hhjM) hmem_i hmem_j
  exact splice_blocks_into_hamCycle bt hcard steps hne hhead hlast hchain hvisit_all
    blocks hblk_ne hblk_nodup hblk_chain hblk_head hblk_last hblk_disj

/-- In any tree `T`, given an edge `a - b` and any target vertex `w`, there exists `x ∈ {a, b}`
such that the unique path from `x` to `w` traverses `s(a, b)`. -/
theorem tree_exists_endpoint_path_uses_edge {W : Type*} [DecidableEq W] {T : SimpleGraph W}
    (hT : T.IsTree) {a b : W} (hab : T.Adj a b) (w : W) :
    ∃ x : W, (x = a ∨ x = b) ∧
      ∀ (P : T.Walk x w), P.IsPath → s(a, b) ∈ P.edges := by
  obtain ⟨Pa, hPa, _⟩ := hT.existsUnique_path a w
  by_cases hmem : s(a, b) ∈ Pa.edges
  · refine ⟨a, Or.inl rfl, fun P hP => ?_⟩
    have := (hT.existsUnique_path a w).unique hP hPa
    rwa [this]
  · have hb_not : b ∉ Pa.support := by
      intro hb
      have htake : (Pa.takeUntil b hb).IsPath := hPa.takeUntil hb
      have hedge : (SimpleGraph.Walk.cons hab .nil : T.Walk a b).IsPath := by
        rw [SimpleGraph.Walk.isPath_def]; simp [T.ne_of_adj hab]
      have heq := (hT.existsUnique_path a b).unique htake hedge
      have hsub := SimpleGraph.Walk.edges_takeUntil_subset Pa hb
      apply hmem
      apply hsub
      rw [heq]; simp
    have hPb : (SimpleGraph.Walk.cons hab.symm Pa).IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      exact List.nodup_cons.mpr ⟨hb_not, hPa.support_nodup⟩
    refine ⟨b, Or.inr rfl, fun P hP => ?_⟩
    have := (hT.existsUnique_path b w).unique hP hPb
    rw [this, SimpleGraph.Walk.edges_cons, Sym2.eq_swap]
    exact List.mem_cons_self

/-- In any tree `T`, given two edges `a₁ - b₁` and `a₂ - b₂` with `s(a₁, b₁) ≠ s(a₂, b₂)`,
there exist `x₁ ∈ {a₁, b₁}` and `x₂ ∈ {a₂, b₂}` such that the unique path from `x₁` to `x₂`
traverses BOTH `s(a₁, b₁)` and `s(a₂, b₂)`. -/
theorem tree_exists_endpoints_path_uses_two_edges {W : Type*} [DecidableEq W] {T : SimpleGraph W}
    (hT : T.IsTree) {a₁ b₁ a₂ b₂ : W} (h₁ : T.Adj a₁ b₁) (h₂ : T.Adj a₂ b₂)
    (hne : s(a₁, b₁) ≠ s(a₂, b₂)) :
    ∃ x₁ x₂ : W, (x₁ = a₁ ∨ x₁ = b₁) ∧ (x₂ = a₂ ∨ x₂ = b₂) ∧
      ∀ (P : T.Walk x₁ x₂), P.IsPath → s(a₁, b₁) ∈ P.edges ∧ s(a₂, b₂) ∈ P.edges := by
  obtain ⟨x₁, hx₁, huse₁⟩ := tree_exists_endpoint_path_uses_edge hT h₁ a₂
  obtain ⟨P₁, hP₁, _⟩ := hT.existsUnique_path x₁ a₂
  have he1_in : s(a₁, b₁) ∈ P₁.edges := huse₁ P₁ hP₁
  by_cases he2_in : s(a₂, b₂) ∈ P₁.edges
  · refine ⟨x₁, a₂, hx₁, Or.inl rfl, fun P hP => ?_⟩
    have := (hT.existsUnique_path x₁ a₂).unique hP hP₁
    rw [this]; exact ⟨he1_in, he2_in⟩
  · have hb2_not : b₂ ∉ P₁.support := by
      intro hb2
      have hdrop : (P₁.dropUntil b₂ hb2).IsPath := hP₁.dropUntil hb2
      have hedge : (SimpleGraph.Walk.cons h₂.symm .nil : T.Walk b₂ a₂).IsPath := by
        rw [SimpleGraph.Walk.isPath_def]; simp [T.ne_of_adj h₂.symm]
      have heq := (hT.existsUnique_path b₂ a₂).unique hdrop hedge
      have hsub := SimpleGraph.Walk.edges_dropUntil_subset P₁ hb2
      apply he2_in
      apply hsub
      rw [heq]; simp [Sym2.eq_swap]
    have hP₂ : (P₁.concat h₂).IsPath := hP₁.concat hb2_not h₂
    refine ⟨x₁, b₂, hx₁, Or.inr rfl, fun P hP => ?_⟩
    have := (hT.existsUnique_path x₁ b₂).unique hP hP₂
    rw [this, SimpleGraph.Walk.edges_concat, List.concat_eq_append]
    exact ⟨List.mem_append_left _ he1_in, List.mem_append_right _ (List.mem_singleton_self _)⟩

/-- **First-principles proof of Huang's Lemma 3.3 (`sdr_avoid_gives_hamPathBetween`)**:
For any `u ≠ v` in `V`, let `Z = ({u, v} : Finset V) \ bt.I`. If `(bt.hypergraphSystem Z)` has
a `q`-SDR (`q = 2` on black edges, `q = 1` on gray edges), then `G` has a Hamilton path from `u`
to `v`. -/
theorem sdr_avoid_gives_hamPathBetween {G : SimpleGraph V} [DecidableRel G.Adj] (bt : BaseTree G)
    {u v : V} (huv : u ≠ v)
    (hsdr : HasQSDR (bt.hypergraphSystem (({u, v} : Finset V) \ bt.I))
      (fun e => if e ∈ bt.E_gray then 1 else 2)) :
    HasHamiltonianPathBetween G u v := by
  classical
  let Z : Finset V := ({u, v} : Finset V) \ bt.I
  obtain ⟨M, hMsub, hMdisj, hMcross⟩ := hsdr
  -- Step 1: Choose `s₁ ∈ bt.Q u` and `s₂ ∈ bt.Q v` so that any gray edge owned by `u` or `v`
  -- lies on the unique `(s₁, s₂)`-path in `bt.T`!
  have hpick_ends : ∃ s₁ s₂ : Fin bt.n, s₁ ∈ bt.Q u ∧ s₂ ∈ bt.Q v ∧
      ∀ (P : bt.T.Walk s₁ s₂), P.IsPath →
        ∀ (e : {e // e ∈ bt.E_gray}), bt.grayOwner e = u ∨ bt.grayOwner e = v → e.1 ∈ P.edges := by
    by_cases huG : ∃ e₁ : {e // e ∈ bt.E_gray}, bt.grayOwner e₁ = u
    · obtain ⟨⟨e₁, he₁G⟩, hu_own⟩ := huG
      have he₁_edge : e₁ ∈ bt.T.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he₁G).1
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        have h1_adj : bt.T.Adj a₁ b₁ := he₁_edge
        have ha1_u : a₁ ∈ bt.Q u := hu_own ▸ (bt.grayOwner_Q_iff ⟨s(a₁, b₁), he₁G⟩ a₁).mpr (Sym2.mem_mk_left a₁ b₁)
        have hb1_u : b₁ ∈ bt.Q u := hu_own ▸ (bt.grayOwner_Q_iff ⟨s(a₁, b₁), he₁G⟩ b₁).mpr (Sym2.mem_mk_right a₁ b₁)
        by_cases hvG : ∃ e₂ : {e // e ∈ bt.E_gray}, bt.grayOwner e₂ = v
        · obtain ⟨⟨e₂, he₂G⟩, hv_own⟩ := hvG
          have he₂_edge : e₂ ∈ bt.T.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he₂G).1
          induction e₂ using Sym2.ind with
          | _ a₂ b₂ =>
            have h2_adj : bt.T.Adj a₂ b₂ := he₂_edge
            have ha2_v : a₂ ∈ bt.Q v := hv_own ▸ (bt.grayOwner_Q_iff ⟨s(a₂, b₂), he₂G⟩ a₂).mpr (Sym2.mem_mk_left a₂ b₂)
            have hb2_v : b₂ ∈ bt.Q v := hv_own ▸ (bt.grayOwner_Q_iff ⟨s(a₂, b₂), he₂G⟩ b₂).mpr (Sym2.mem_mk_right a₂ b₂)
            have he12_ne : s(a₁, b₁) ≠ s(a₂, b₂) := fun h => by
              have hsub : (⟨s(a₁, b₁), he₁G⟩ : {e // e ∈ bt.E_gray}) = ⟨s(a₂, b₂), he₂G⟩ := Subtype.ext h
              exact huv (hu_own.symm.trans ((congrArg bt.grayOwner hsub).trans hv_own))
            obtain ⟨s₁, s₂, hs₁, hs₂, hpath⟩ :=
              tree_exists_endpoints_path_uses_two_edges bt.isTree h1_adj h2_adj he12_ne
            refine ⟨s₁, s₂, hs₁.elim (fun h => h ▸ ha1_u) (fun h => h ▸ hb1_u),
              hs₂.elim (fun h => h ▸ ha2_v) (fun h => h ▸ hb2_v), fun P hP e he_uv => ?_⟩
            rcases he_uv with h | h
            · have : e = ⟨s(a₁, b₁), he₁G⟩ := bt.grayOwner_injective (h.trans hu_own.symm)
              rw [this]; exact (hpath P hP).1
            · have : e = ⟨s(a₂, b₂), he₂G⟩ := bt.grayOwner_injective (h.trans hv_own.symm)
              rw [this]; exact (hpath P hP).2
        · obtain ⟨s₂, hs₂⟩ := bt.Q_nonempty v
          obtain ⟨s₁, hs₁, hpath⟩ := tree_exists_endpoint_path_uses_edge bt.isTree h1_adj s₂
          refine ⟨s₁, s₂, hs₁.elim (fun h => h ▸ ha1_u) (fun h => h ▸ hb1_u), hs₂,
            fun P hP e he_uv => ?_⟩
          rcases he_uv with h | h
          · have : e = ⟨s(a₁, b₁), he₁G⟩ := bt.grayOwner_injective (h.trans hu_own.symm)
            rw [this]; exact hpath P hP
          · exact (hvG ⟨e, h⟩).elim
    · by_cases hvG : ∃ e₂ : {e // e ∈ bt.E_gray}, bt.grayOwner e₂ = v
      · obtain ⟨⟨e₂, he₂G⟩, hv_own⟩ := hvG
        have he₂_edge : e₂ ∈ bt.T.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he₂G).1
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have h2_adj : bt.T.Adj a₂ b₂ := he₂_edge
          have ha2_v : a₂ ∈ bt.Q v := hv_own ▸ (bt.grayOwner_Q_iff ⟨s(a₂, b₂), he₂G⟩ a₂).mpr (Sym2.mem_mk_left a₂ b₂)
          have hb2_v : b₂ ∈ bt.Q v := hv_own ▸ (bt.grayOwner_Q_iff ⟨s(a₂, b₂), he₂G⟩ b₂).mpr (Sym2.mem_mk_right a₂ b₂)
          obtain ⟨s₁, hs₁⟩ := bt.Q_nonempty u
          obtain ⟨s₂, hs₂, hpath⟩ := tree_exists_endpoint_path_uses_edge bt.isTree h2_adj s₁
          refine ⟨s₁, s₂, hs₁, hs₂.elim (fun h => h ▸ ha2_v) (fun h => h ▸ hb2_v),
            fun P hP e he_uv => ?_⟩
          rcases he_uv with h | h
          · exact (huG ⟨e, h⟩).elim
          · have : e = ⟨s(a₂, b₂), he₂G⟩ := bt.grayOwner_injective (h.trans hv_own.symm)
            rw [this]
            have hrev := hpath P.reverse hP.reverse
            rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hrev
      · obtain ⟨s₁, hs₁⟩ := bt.Q_nonempty u
        obtain ⟨s₂, hs₂⟩ := bt.Q_nonempty v
        refine ⟨s₁, s₂, hs₁, hs₂, fun _ _ e he_uv => ?_⟩
        rcases he_uv with h | h
        · exact (huG ⟨e, h⟩).elim
        · exact (hvG ⟨e, h⟩).elim
  obtain ⟨s₁, s₂, hu_s1, hv_s2, hgray_on_P⟩ := hpick_ends
  -- Step 2: Run the unified tree walk from `s₁` to `s₂`.
  obtain ⟨P, hP, steps, hne, hadj, hhead, hlast, hchain, hcnt, hvisit⟩ :=
    exists_tree_path_doubleBranch_walk bt.isTree (by simpa using bt.card_ge_two) s₁ s₂
  -- Every edge appears at most twice in `steps`, and edges on `P` appear once (so `stepIsFirst = true`).
  have hcnt_le2 : ∀ e ∈ bt.T.edgeFinset,
      steps.countP (fun x => decide (s(x.1, x.2) = e)) ≤ 2 := by
    intro e he; have := hcnt e he; split_ifs at this <;> omega
  have hnot_on_P_of_false : ∀ i : Fin steps.length, stepIsFirst steps i = false →
      s(steps[i].1, steps[i].2) ∉ P.edges := by
    intro i hfalse hin
    have he : s(steps[i].1, steps[i].2) ∈ bt.T.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr (hadj steps[i] (List.getElem_mem _))
    have h1 := hcnt _ he
    rw [if_pos hin] at h1
    have htrue := stepIsFirst_eq_true_of_countP_eq_one steps h1 rfl
    rw [htrue] at hfalse; cases hfalse
  -- Step 3: Pick total functions `h1, h2 : Sym2 (Fin bt.n) → Finset _` (zero subtypes!).
  have hh1_ex : ∀ e : Sym2 (Fin bt.n), ∃ h : Finset {x : V // x ∈ bt.U \ Z},
      e ∈ bt.T.edgeFinset → h ∈ M e := by
    intro e
    by_cases he : e ∈ bt.T.edgeFinset
    · obtain ⟨_, hcard_e⟩ := hMsub e he
      have hpos : 0 < (M e).card := by dsimp only at hcard_e; split_ifs at hcard_e <;> omega
      obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
      exact ⟨h, fun _ => hh⟩
    · exact ⟨∅, fun h => (he h).elim⟩
  obtain ⟨h1, hh1_mem⟩ := Classical.axiomOfChoice hh1_ex
  have hh2_ex : ∀ e : Sym2 (Fin bt.n), ∃ h : Finset {x : V // x ∈ bt.U \ Z},
      e ∈ bt.T.edgeFinset → e ∉ bt.E_gray → h ∈ M e ∧ h ≠ h1 e := by
    intro e
    by_cases he : e ∈ bt.T.edgeFinset ∧ e ∉ bt.E_gray
    · obtain ⟨_, hcard_e⟩ := hMsub e he.1
      simp only [he.2, ↓reduceIte] at hcard_e
      have hgt1 : 1 < (M e).card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
      by_cases ha1 : a = h1 e
      · exact ⟨b, fun _ _ => ⟨hb, fun h => hab (ha1.trans h.symm)⟩⟩
      · exact ⟨a, fun _ _ => ⟨ha, ha1⟩⟩
    · exact ⟨∅, fun h1' h2' => (he ⟨h1', h2'⟩).elim⟩
  obtain ⟨h2, hh2_spec⟩ := Classical.axiomOfChoice hh2_ex
  -- Step 4: Choose blocks directly with pure-Prop `Or` provenance (zero subtypes/dite!).
  have hstep_ex : ∀ i : Fin steps.length,
      ∃ (L : List V) (hneL : L ≠ []),
        L.Nodup ∧ L.IsChain G.Adj ∧
        steps[i].1 ∈ bt.Q (L.head hneL) ∧ steps[i].2 ∈ bt.Q (L.getLast hneL) ∧
        ((∃ eg : {e // e ∈ bt.E_gray}, eg.1 = s(steps[i].1, steps[i].2) ∧
            stepIsFirst steps i = false ∧ L = [bt.grayOwner eg]) ∨
         (∃ hh ∈ M s(steps[i].1, steps[i].2),
            (stepIsFirst steps i = true → hh = h1 s(steps[i].1, steps[i].2)) ∧
            (stepIsFirst steps i = false → s(steps[i].1, steps[i].2) ∉ bt.E_gray ∧ hh = h2 s(steps[i].1, steps[i].2)) ∧
            ∀ x ∈ L, ∃ hx : x ∈ bt.U \ Z, ⟨x, hx⟩ ∈ hh)) := by
    intro i
    have hab : bt.T.Adj steps[i].1 steps[i].2 := hadj steps[i] (List.getElem_mem _)
    have he : s(steps[i].1, steps[i].2) ∈ bt.T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
    by_cases hG : s(steps[i].1, steps[i].2) ∈ bt.E_gray ∧ stepIsFirst steps i = false
    · refine ⟨[bt.grayOwner ⟨_, hG.1⟩], by simp, List.nodup_singleton _, List.isChain_singleton _,
        (bt.grayOwner_Q_iff ⟨_, hG.1⟩ steps[i].1).mpr (Sym2.mem_mk_left _ _),
        (bt.grayOwner_Q_iff ⟨_, hG.1⟩ steps[i].2).mpr (Sym2.mem_mk_right _ _),
        Or.inl ⟨⟨_, hG.1⟩, rfl, hG.2, rfl⟩⟩
    · by_cases hf : stepIsFirst steps i = true
      · obtain ⟨L, hneL, hnod, hch, hhd, hlt, hmem⟩ :=
          hyperedge_to_block bt Z hab ((hMsub _ he).1 (hh1_mem _ he))
        exact ⟨L, hneL, hnod, hch, hhd, hlt, Or.inr ⟨h1 _, hh1_mem _ he,
          fun _ => rfl, fun h => (by rw [hf] at h; cases h), hmem⟩⟩
      · have hng : s(steps[i].1, steps[i].2) ∉ bt.E_gray := fun hg => hG ⟨hg, Bool.eq_false_iff.mpr hf⟩
        obtain ⟨L, hneL, hnod, hch, hhd, hlt, hmem⟩ :=
          hyperedge_to_block bt Z hab ((hMsub _ he).1 (hh2_spec _ he hng).1)
        exact ⟨L, hneL, hnod, hch, hhd, hlt, Or.inr ⟨h2 _, (hh2_spec _ he hng).1,
          fun h => (hf h).elim, fun _ => ⟨hng, rfl⟩, hmem⟩⟩
  choose blocks hblk_ne hblk_nodup hblk_chain hblk_head hblk_last hblk_prov using hstep_ex
  have hblk_disj : ∀ i j : Fin steps.length, i ≠ j → ∀ x ∈ blocks i, x ∉ blocks j := by
    intro i j hij x hxi hxj
    have hei : s(steps[i].1, steps[i].2) ∈ bt.T.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr (hadj steps[i] (List.getElem_mem _))
    have hej : s(steps[j].1, steps[j].2) ∈ bt.T.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr (hadj steps[j] (List.getElem_mem _))
    rcases hblk_prov i with ⟨egi, hegi, hfi, hbi⟩ | ⟨hhi, hhiM, hhi1, hhi2, hbi⟩ <;>
      rcases hblk_prov j with ⟨egj, hegj, hfj, hbj⟩ | ⟨hhj, hhjM, hhj1, hhj2, hbj⟩
    · rw [hbi, List.mem_singleton] at hxi; rw [hbj, List.mem_singleton] at hxj
      have heq_eg : egi = egj := bt.grayOwner_injective (hxi.symm.trans hxj)
      have he_eq : s(steps[i].1, steps[i].2) = s(steps[j].1, steps[j].2) :=
        hegi.symm.trans ((congrArg Subtype.val heq_eg).trans hegj)
      exact stepIsFirst_ne_of_countP_le_two steps (hcnt_le2 _ hei) hij rfl he_eq.symm
        (hfi.trans hfj.symm)
    · rw [hbi, List.mem_singleton] at hxi
      obtain ⟨hxU, _⟩ := hbj x hxj
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxU).1).2 (hxi ▸ bt.grayOwner_mem_I egi)
    · rw [hbj, List.mem_singleton] at hxj
      obtain ⟨hxU, _⟩ := hbi x hxi
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxU).1).2 (hxj ▸ bt.grayOwner_mem_I egj)
    · obtain ⟨hxU, hmem_i⟩ := hbi x hxi
      obtain ⟨hxU', hmem_j⟩ := hbj x hxj
      by_cases heq : s(steps[i].1, steps[i].2) = s(steps[j].1, steps[j].2)
      · have hne_f := stepIsFirst_ne_of_countP_le_two steps (hcnt_le2 _ hei) hij rfl heq.symm
        have hne_h : hhi ≠ hhj := by
          by_cases hfi : stepIsFirst steps i = true <;> by_cases hfj : stepIsFirst steps j = true
          · exact (hne_f (hfi.trans hfj.symm)).elim
          · have hfj' : stepIsFirst steps j = false := Bool.eq_false_iff.mpr hfj
            have h1i := hhi1 hfi
            obtain ⟨hng, h1j⟩ := hhj2 hfj'
            rw [h1i, h1j, heq]; exact (hh2_spec _ hej hng).2.symm
          · have hfi' : stepIsFirst steps i = false := Bool.eq_false_iff.mpr hfi
            obtain ⟨hng, h1i⟩ := hhi2 hfi'
            have h1j := hhj1 hfj
            rw [h1i, h1j, ← heq]; exact (hh2_spec _ hei hng).2
          · exact (hne_f ((Bool.eq_false_iff.mpr hfi).trans (Bool.eq_false_iff.mpr hfj).symm)).elim
        exact Finset.disjoint_left.mp (hMdisj _ hei hhiM (heq ▸ hhjM) hne_h) hmem_i hmem_j
      · exact Finset.disjoint_left.mp (hMcross _ hei _ hej heq hhi hhiM hhj hhjM) hmem_i hmem_j
  -- Neither `u` nor `v` lies in any `blocks i`!
  have huv_not : ∀ w ∈ ({u, v} : Finset V), ∀ i : Fin steps.length, w ∉ blocks i := by
    intro w hw i hwi
    rcases hblk_prov i with ⟨eg, heg, hf, hbi⟩ | ⟨_, _, _, _, hbi⟩
    · rw [hbi, List.mem_singleton] at hwi
      have hnotP := hnot_on_P_of_false i hf
      have hw_uv : bt.grayOwner eg = u ∨ bt.grayOwner eg = v := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        exact hw.elim (fun h => Or.inl (hwi.symm.trans h)) (fun h => Or.inr (hwi.symm.trans h))
      exact hnotP (heg ▸ hgray_on_P P hP eg hw_uv)
    · obtain ⟨hwUZ, _⟩ := hbi w hwi
      have hwU := (Finset.mem_sdiff.mp hwUZ).1
      have hwZ := (Finset.mem_sdiff.mp hwUZ).2
      have hwI : w ∉ bt.I := (Finset.mem_sdiff.mp hwU).2
      exact hwZ (Finset.mem_sdiff.mpr ⟨hw, hwI⟩)
  exact splice_blocks_into_hamPath bt huv hu_s1 hv_s2 steps hne hhead hlast hchain hvisit
    blocks hblk_ne hblk_nodup hblk_chain hblk_head hblk_last hblk_disj
    (huv_not u (by simp)) (huv_not v (by simp))

end SplicingAndSDR

/-! ## Section 4: Bridging Atomic `HuangTheorem1_1` to `HuangHallFailure` and Theorem `thm:leafage` -/

section TheoremLeafage

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- From `¬G.IsHamiltonian` (`3 ≤ |V|`) and atomic `HuangTheorem1_1`, construct an unconditional
`HuangHallFailure G bt.T bt.E_gray false` on any base tree `bt : BaseTree G`. -/
theorem nonham_gives_huangHallFailure {G : SimpleGraph V} [DecidableRel G.Adj] (bt : BaseTree G)
    (hcard : 3 ≤ Fintype.card V) (hHuang : HuangTheorem1_1) (hnh : ¬G.IsHamiltonian) :
    Nonempty (HuangHallFailure G bt.T bt.E_gray false) := by
  classical
  let q : Sym2 (Fin bt.n) → ℕ := fun e => if e ∈ bt.E_gray then 1 else 2
  have hq : ∀ e ∈ bt.T.edgeFinset, 1 ≤ q e := fun e _ => by dsimp only [q]; split_ifs <;> omega
  have hnosdr : ¬HasQSDR (bt.hypergraphSystem ∅) q := fun hsdr =>
    hnh (sdr_gives_isHamiltonian bt hcard hsdr)
  have hfail : ∃ F₀ : Finset (Sym2 (Fin bt.n)), F₀ ⊆ bt.T.edgeFinset ∧
      ¬HasMatchingOfSize ((bt.hypergraphSystem ∅).unionEdges F₀) (∑ e ∈ F₀, q e) := by
    by_contra hall; push Not at hall
    exact hnosdr (hHuang.apply bt.isTree (bt.hypergraphSystem ∅) q hq hall)
  obtain ⟨F₀, hF₀_sub, hno⟩ := hfail
  have hF₀_ne : F₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hno
    refine ⟨∅, Finset.empty_subset _, by simp [hemp], by simp⟩
  obtain ⟨C₀, hC₀_lt, hC₀_cov⟩ := hall_failure_vertex_cover bt.isTree (bt.hypergraphSystem ∅) hF₀_sub hno
  let C : Finset V := C₀.image Subtype.val
  have hCU : C ⊆ bt.U := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    exact (Finset.mem_sdiff.mp a.2).1
  have hC_card : C.card = C₀.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hC_hit_F0 : ∀ e ∈ F₀, ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C := by
    intro e heF₀ h hh
    have hnd := hC₀_cov h (Finset.mem_biUnion.mpr ⟨e, heF₀, hh⟩)
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨a, haC₀, hah⟩
    exact ⟨a, hah, Finset.mem_image_of_mem Subtype.val haC₀⟩
  let B : Finset (Sym2 (Fin bt.n)) :=
    bt.E_black.filter (fun e => ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C)
  let N : Finset (Sym2 (Fin bt.n)) :=
    bt.E_gray.filter (fun e => ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C)
  let F_gray : Finset (Sym2 (Fin bt.n)) :=
    N.filter (fun g => ∃ b ∈ B, ∃ w : Fin bt.n, w ∈ g ∧ w ∈ b)
  let D : Finset (Sym2 (Fin bt.n)) := N \ F_gray
  have hB_sub_blk : B ⊆ bt.E_black := Finset.filter_subset _ _
  have hN_sub_gray : N ⊆ bt.E_gray := Finset.filter_subset _ _
  have hFg_sub_N : F_gray ⊆ N := Finset.filter_subset _ _
  have hD_sub_N : D ⊆ N := Finset.sdiff_subset
  have hD_sub_gray : D ⊆ bt.E_gray := hD_sub_N.trans hN_sub_gray
  have hF₀_sub_BN : F₀ ⊆ B ∪ N := by
    intro e heF₀
    by_cases hg : e ∈ bt.E_gray
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg, hC_hit_F0 e heF₀⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hF₀_sub heF₀, hg⟩, hC_hit_F0 e heF₀⟩)
  have hBN_disj : Disjoint B N := by
    rw [Finset.disjoint_left]
    intro e heB heN
    exact (Finset.mem_sdiff.mp (hB_sub_blk heB)).2 (hN_sub_gray heN)
  have hq_sum_le : ∑ e ∈ F₀, q e ≤ 2 * B.card + F_gray.card + D.card := by
    have hle : ∑ e ∈ F₀, q e ≤ ∑ e ∈ B ∪ N, q e :=
      Finset.sum_le_sum_of_subset hF₀_sub_BN
    rw [Finset.sum_union hBN_disj] at hle
    have hBsum : ∑ e ∈ B, q e = 2 * B.card := by
      have : ∀ e ∈ B, q e = 2 := fun e he => by
        dsimp only [q]; rw [if_neg (Finset.mem_sdiff.mp (hB_sub_blk he)).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    have hNsum : ∑ e ∈ N, q e = N.card := by
      have : ∀ e ∈ N, q e = 1 := fun e he => by
        dsimp only [q]; rw [if_pos (hN_sub_gray he)]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    have hNsplit : D.card + F_gray.card = N.card := Finset.card_sdiff_add_card_eq_card hFg_sub_N
    omega
  have hB_def : ∀ e ∈ bt.E_black, e ∈ B ↔
      ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C := fun e he => by
    simp [B, he]
  have hD_hit : ∀ e ∈ D, ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C := fun e he =>
    (Finset.mem_filter.mp (hD_sub_N he)).2
  have hD_disj_B : ∀ d ∈ D, ∀ b ∈ B, ∀ w : Fin bt.n, w ∈ d → w ∉ b := by
    intro d hd b hb w hwd hwb
    have hnotFg := (Finset.mem_sdiff.mp hd).2
    exact hnotFg (Finset.mem_filter.mpr ⟨hD_sub_N hd, b, hb, w, hwd, hwb⟩)
  obtain ⟨hS_card, hS_comp⟩ :=
    hall_separating_set_components bt hCU hB_sub_blk hB_def hD_sub_gray hD_hit hD_disj_B
  let D_owners : Finset V := (D.attach).image (fun d => bt.grayOwner ⟨d.1, hD_sub_gray d.2⟩)
  let S : Finset V := C ∪ D_owners
  have hS_card' : S.card = C.card + D.card := hS_card
  have hS_comp' : activeCompCount bt.T B + D.card ≤ compAfterDelete G S := hS_comp
  have hFg_emp : B = ∅ → F_gray = ∅ := by
    intro hBe; ext g; simp [F_gray, hBe]
  have hne_BD : B.Nonempty ∨ D.Nonempty := by
    by_cases hB : B.Nonempty
    · exact Or.inl hB
    · right
      have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      have hFe : F_gray = ∅ := hFg_emp hBe
      have hD_eq : D = N := by simp [D, hFe]
      obtain ⟨e, heF₀⟩ := hF₀_ne
      have heBN := hF₀_sub_BN heF₀
      rw [hBe, Finset.empty_union, ← hD_eq] at heBN
      exact ⟨e, heBN⟩
  have hsep_S : IsSeparatingSet G S := by
    unfold IsSeparatingSet
    by_cases hB : B.Nonempty
    · have h11 := theorem1_1_core_tree_discharging bt.isTree (by simpa using bt.card_ge_two)
        bt.validGrayMatching (hB_sub_blk.trans Finset.sdiff_subset) hB
        (hFg_sub_N.trans hN_sub_gray) (fun g hg => (Finset.mem_filter.mp hg).2)
      dsimp only at h11
      have : 2 ≤ activeCompCount bt.T B := h11.1
      omega
    · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      have hD_ne : D.Nonempty := hne_BD.resolve_left hB
      have hD_pos : 1 ≤ D.card := hD_ne.card_pos
      have hact1 : activeCompCount bt.T B = 1 := by
        rw [hBe]; exact activeCompCount_empty bt.isTree (by simpa using bt.card_ge_two)
      omega
  refine ⟨⟨B, F_gray, D, S, hB_sub_blk.trans Finset.sdiff_subset, hFg_sub_N.trans hN_sub_gray,
    fun g hg => (Finset.mem_filter.mp hg).2, hne_BD, hFg_emp, hsep_S, ?_, ?_⟩⟩
  · by_cases hB : B.Nonempty
    · simp only [hB, ↓reduceIte]; exact hS_comp'
    · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      have hact1 : activeCompCount bt.T B = 1 := by
        rw [hBe]; exact activeCompCount_empty bt.isTree (by simpa using bt.card_ge_two)
      simp only [hB, ↓reduceIte]; omega
  · simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-- From `¬IsHamiltonConnected G` and atomic `HuangTheorem1_1`, construct an unconditional
`HuangHallFailure G bt.T bt.E_gray true` on any base tree `bt : BaseTree G`. -/
theorem nonhamconn_gives_huangHallFailure {G : SimpleGraph V} [DecidableRel G.Adj] (bt : BaseTree G)
    (hHuang : HuangTheorem1_1) (hnhc : ¬IsHamiltonConnected G) :
    Nonempty (HuangHallFailure G bt.T bt.E_gray true) := by
  classical
  unfold IsHamiltonConnected at hnhc
  push Not at hnhc
  obtain ⟨u, v, huv, hnop⟩ := hnhc
  let Z : Finset V := ({u, v} : Finset V) \ bt.I
  have hZU : Z ⊆ bt.U := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
  have hZ_card : Z.card ≤ 2 := (Finset.card_le_card Finset.sdiff_subset).trans Finset.card_le_two
  let q : Sym2 (Fin bt.n) → ℕ := fun e => if e ∈ bt.E_gray then 1 else 2
  have hq : ∀ e ∈ bt.T.edgeFinset, 1 ≤ q e := fun e _ => by dsimp only [q]; split_ifs <;> omega
  have hnosdr : ¬HasQSDR (bt.hypergraphSystem Z) q := fun hsdr =>
    hnop (sdr_avoid_gives_hamPathBetween bt huv hsdr)
  have hfail : ∃ F₀ : Finset (Sym2 (Fin bt.n)), F₀ ⊆ bt.T.edgeFinset ∧
      ¬HasMatchingOfSize ((bt.hypergraphSystem Z).unionEdges F₀) (∑ e ∈ F₀, q e) := by
    by_contra hall; push Not at hall
    exact hnosdr (hHuang.apply bt.isTree (bt.hypergraphSystem Z) q hq hall)
  obtain ⟨F₀, hF₀_sub, hno⟩ := hfail
  have hF₀_ne : F₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hno
    refine ⟨∅, Finset.empty_subset _, by simp [hemp], by simp⟩
  obtain ⟨C₀, hC₀_lt, hC₀_cov⟩ := hall_failure_vertex_cover bt.isTree (bt.hypergraphSystem Z) hF₀_sub hno
  let C : Finset V := C₀.image Subtype.val ∪ Z
  have hCU : C ⊆ bt.U := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
      exact (Finset.mem_sdiff.mp a.2).1
    · exact hZU h2
  have hC_card : C.card ≤ C₀.card + 2 := by
    calc C.card ≤ (C₀.image Subtype.val).card + Z.card := Finset.card_union_le _ _
      _ ≤ C₀.card + 2 := by
        have h1 : (C₀.image Subtype.val).card = C₀.card :=
          Finset.card_image_of_injective _ Subtype.val_injective
        omega
  -- Crucially: `C = C₀ ∪ Z` hits EVERY hyperedge of `(bt.hypergraphSystem ∅).edges e` for `e ∈ F₀`!
  have hC_hit_F0 : ∀ e ∈ F₀, ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C := by
    intro e heF₀ h hh
    by_cases hhitZ : ∃ x ∈ h, x.1 ∈ Z
    · obtain ⟨x, hxh, hxZ⟩ := hhitZ
      exact ⟨x, hxh, Finset.mem_union_right _ hxZ⟩
    · push Not at hhitZ
      rcases (bt.hypergraphSystem ∅).edges_valid e (hF₀_sub heF₀) h hh with
        ⟨x, rfl, hxQ⟩ | ⟨x, y, hxy, rfl, t, s, hts, ht, hs⟩
      · have hxUZ : x.1 ∈ bt.U \ Z :=
          Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp x.2).1, hhitZ x (Finset.mem_singleton_self x)⟩
        have hhZ : ({⟨x.1, hxUZ⟩} : Finset {z : V // z ∈ bt.U \ Z}) ∈
            (bt.hypergraphSystem Z).edges e := bt.mem_hypergraphSystem_loop Z e ⟨x.1, hxUZ⟩ hxQ
        have hnd := hC₀_cov _ (Finset.mem_biUnion.mpr ⟨e, heF₀, hhZ⟩)
        rw [Finset.not_disjoint_iff] at hnd
        rcases hnd with ⟨a, haC₀, ha_in⟩
        rw [Finset.mem_singleton] at ha_in
        exact ⟨x, Finset.mem_singleton_self x,
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, haC₀, congrArg Subtype.val ha_in⟩)⟩
      · obtain ⟨hadj, _, _, _, _, _⟩ := bt.hypergraphSystem_pair_adj ∅ hxy hh
        have hxUZ : x.1 ∈ bt.U \ Z :=
          Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp x.2).1, hhitZ x (by simp)⟩
        have hyUZ : y.1 ∈ bt.U \ Z :=
          Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp y.2).1, hhitZ y (by simp)⟩
        have hhZ : ({⟨x.1, hxUZ⟩, ⟨y.1, hyUZ⟩} : Finset {z : V // z ∈ bt.U \ Z}) ∈
            (bt.hypergraphSystem Z).edges e := by
          rw [hts]
          exact bt.mem_hypergraphSystem_pair Z hadj ht hs
        have hnd := hC₀_cov _ (Finset.mem_biUnion.mpr ⟨e, heF₀, hhZ⟩)
        rw [Finset.not_disjoint_iff] at hnd
        rcases hnd with ⟨a, haC₀, ha_in⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
        rcases ha_in with hax | hay
        · exact ⟨x, by simp, Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨a, haC₀, congrArg Subtype.val hax⟩)⟩
        · exact ⟨y, by simp, Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨a, haC₀, congrArg Subtype.val hay⟩)⟩
  let B : Finset (Sym2 (Fin bt.n)) :=
    bt.E_black.filter (fun e => ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C)
  let N : Finset (Sym2 (Fin bt.n)) :=
    bt.E_gray.filter (fun e => ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C)
  let F_gray : Finset (Sym2 (Fin bt.n)) :=
    N.filter (fun g => ∃ b ∈ B, ∃ w : Fin bt.n, w ∈ g ∧ w ∈ b)
  let D : Finset (Sym2 (Fin bt.n)) := N \ F_gray
  have hB_sub_blk : B ⊆ bt.E_black := Finset.filter_subset _ _
  have hN_sub_gray : N ⊆ bt.E_gray := Finset.filter_subset _ _
  have hFg_sub_N : F_gray ⊆ N := Finset.filter_subset _ _
  have hD_sub_N : D ⊆ N := Finset.sdiff_subset
  have hD_sub_gray : D ⊆ bt.E_gray := hD_sub_N.trans hN_sub_gray
  have hF₀_sub_BN : F₀ ⊆ B ∪ N := by
    intro e heF₀
    by_cases hg : e ∈ bt.E_gray
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg, hC_hit_F0 e heF₀⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hF₀_sub heF₀, hg⟩, hC_hit_F0 e heF₀⟩)
  have hBN_disj : Disjoint B N := by
    rw [Finset.disjoint_left]
    intro e heB heN
    exact (Finset.mem_sdiff.mp (hB_sub_blk heB)).2 (hN_sub_gray heN)
  have hq_sum_le : ∑ e ∈ F₀, q e ≤ 2 * B.card + F_gray.card + D.card := by
    have hle : ∑ e ∈ F₀, q e ≤ ∑ e ∈ B ∪ N, q e := Finset.sum_le_sum_of_subset hF₀_sub_BN
    rw [Finset.sum_union hBN_disj] at hle
    have hBsum : ∑ e ∈ B, q e = 2 * B.card := by
      have : ∀ e ∈ B, q e = 2 := fun e he => by
        dsimp only [q]; rw [if_neg (Finset.mem_sdiff.mp (hB_sub_blk he)).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    have hNsum : ∑ e ∈ N, q e = N.card := by
      have : ∀ e ∈ N, q e = 1 := fun e he => by
        dsimp only [q]; rw [if_pos (hN_sub_gray he)]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    have hNsplit : D.card + F_gray.card = N.card := Finset.card_sdiff_add_card_eq_card hFg_sub_N
    omega
  have hB_def : ∀ e ∈ bt.E_black, e ∈ B ↔
      ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C := fun e he => by simp [B, he]
  have hD_hit : ∀ e ∈ D, ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C := fun e he =>
    (Finset.mem_filter.mp (hD_sub_N he)).2
  have hD_disj_B : ∀ d ∈ D, ∀ b ∈ B, ∀ w : Fin bt.n, w ∈ d → w ∉ b := by
    intro d hd b hb w hwd hwb
    exact (Finset.mem_sdiff.mp hd).2 (Finset.mem_filter.mpr ⟨hD_sub_N hd, b, hb, w, hwd, hwb⟩)
  obtain ⟨hS_card, hS_comp⟩ :=
    hall_separating_set_components bt hCU hB_sub_blk hB_def hD_sub_gray hD_hit hD_disj_B
  let D_owners : Finset V := (D.attach).image (fun d => bt.grayOwner ⟨d.1, hD_sub_gray d.2⟩)
  let S : Finset V := C ∪ D_owners
  have hS_card' : S.card = C.card + D.card := hS_card
  have hS_comp' : activeCompCount bt.T B + D.card ≤ compAfterDelete G S := hS_comp
  have hFg_emp : B = ∅ → F_gray = ∅ := by intro hBe; ext g; simp [F_gray, hBe]
  have hne_BD : B.Nonempty ∨ D.Nonempty := by
    by_cases hB : B.Nonempty
    · exact Or.inl hB
    · right
      have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      have hD_eq : D = N := by simp [D, hFg_emp hBe]
      obtain ⟨e, heF₀⟩ := hF₀_ne
      have heBN := hF₀_sub_BN heF₀
      rw [hBe, Finset.empty_union, ← hD_eq] at heBN
      exact ⟨e, heBN⟩
  have hsep_S : IsSeparatingSet G S := by
    unfold IsSeparatingSet
    by_cases hB : B.Nonempty
    · have h11 := theorem1_1_core_tree_discharging bt.isTree (by simpa using bt.card_ge_two)
        bt.validGrayMatching (hB_sub_blk.trans Finset.sdiff_subset) hB
        (hFg_sub_N.trans hN_sub_gray) (fun g hg => (Finset.mem_filter.mp hg).2)
      dsimp only at h11
      have : 2 ≤ activeCompCount bt.T B := h11.1
      omega
    · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      have hD_ne : D.Nonempty := hne_BD.resolve_left hB
      have hD_pos : 1 ≤ D.card := hD_ne.card_pos
      have hact1 : activeCompCount bt.T B = 1 := by
        rw [hBe]; exact activeCompCount_empty bt.isTree (by simpa using bt.card_ge_two)
      omega
  refine ⟨⟨B, F_gray, D, S, hB_sub_blk.trans Finset.sdiff_subset, hFg_sub_N.trans hN_sub_gray,
    fun g hg => (Finset.mem_filter.mp hg).2, hne_BD, hFg_emp, hsep_S, ?_, ?_⟩⟩
  · by_cases hB : B.Nonempty
    · simp only [hB, ↓reduceIte]; exact hS_comp'
    · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      have hact1 : activeCompCount bt.T B = 1 := by
        rw [hBe]; exact activeCompCount_empty bt.isTree (by simpa using bt.card_ge_two)
      simp only [hB, ↓reduceIte]; omega
  · simp only [↓reduceIte]; omega

/-- **Main Theorem `thm:leafage` (Complete End-to-End Chordal Leafage Hamiltonicity &
Hamilton-Connectedness)**, parameterized ONLY by the atomic external citation `HuangTheorem1_1`
(`arXiv:2608.10193v2`, Theorem 1.1) with ZERO unformalized chordal/tree/SDR/Hall/discharging glue:

Let `G` be a finite graph on `n ≥ 3` vertices admitting a tree representation `rep : TreeRep G T₀`
whose host tree `T₀` has `L = leafCount T₀` leaves and `b = branchCount T₀` branch vertices. Then:
- **(i)** If `G` is `4`-tough and (`L ≤ 6` or `b ≤ 4`), then `G` is Hamiltonian.
- **(ii)** If `L ≥ 7` and `G` is `t`-tough with `t > 5 - 7 / L`, then `G` is Hamiltonian.
- **(iii)** If `G` is `4`-tough and (`L ≤ 4` or `b ≤ 2`), then `G` is Hamilton-connected.
- **(iv)** If `L ≥ 5` and `G` is `t`-tough with `t > 5 - 5 / L`, then `G` is Hamilton-connected. -/
theorem paper_leafage {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T₀ : SimpleGraph W} [DecidableRel T₀.Adj]
    (hHuang : HuangTheorem1_1)
    (rep : TreeRep G T₀) (hcard : 3 ≤ Fintype.card V) :
    ((IsTough G 4 → (leafCount T₀ ≤ 6 ∨ branchCount T₀ ≤ 4) → G.IsHamiltonian) ∧
     (∀ t : ℚ, 7 ≤ leafCount T₀ → 5 - (7 : ℚ) / (leafCount T₀ : ℚ) < t → IsTough G t →
       G.IsHamiltonian) ∧
     (IsTough G 4 → (leafCount T₀ ≤ 4 ∨ branchCount T₀ ≤ 2) → IsHamiltonConnected G) ∧
     (∀ t : ℚ, 5 ≤ leafCount T₀ → 5 - (5 : ℚ) / (leafCount T₀ : ℚ) < t → IsTough G t →
       IsHamiltonConnected G)) := by
  by_cases hcomp : ∀ x y : V, x ≠ y → G.Adj x y
  · exact ⟨fun _ _ => isHamiltonian_of_complete hcard hcomp,
      fun _ _ _ _ => isHamiltonian_of_complete hcard hcomp,
      fun _ _ => isHamiltonConnected_of_complete hcomp,
      fun _ _ _ _ => isHamiltonConnected_of_complete hcomp⟩
  · have hnc : ∃ x y : V, x ≠ y ∧ ¬G.Adj x y := by push Not at hcomp; exact hcomp
    obtain ⟨bt, hleaf_le, hbranch_le⟩ := exists_baseTree rep hnc
    have hcard_bt : 2 ≤ Fintype.card (Fin bt.n) := by simpa using bt.card_ge_two
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ht4 hbd
      have hbd' : leafCount bt.T ≤ 6 ∨ branchCount bt.T ≤ 4 :=
        hbd.imp (fun h => hleaf_le.trans h) (fun h => hbranch_le.trans h)
      exact theorem1_2_ham_4tough_leafage_le_6 bt.isTree hcard_bt bt.validGrayMatching
        (nonham_gives_huangHallFailure bt hcard hHuang) ht4 hbd'
    · intro t hL7 ht htough
      exact theorem1_2_ham_general_leafage bt.isTree hcard_bt bt.validGrayMatching
        (nonham_gives_huangHallFailure bt hcard hHuang) hL7 hleaf_le ht htough
    · intro ht4 hbd
      have hbd' : leafCount bt.T ≤ 4 ∨ branchCount bt.T ≤ 2 :=
        hbd.imp (fun h => hleaf_le.trans h) (fun h => hbranch_le.trans h)
      exact theorem1_2_hamconn_4tough_leafage_le_4 bt.isTree hcard_bt bt.validGrayMatching
        (nonhamconn_gives_huangHallFailure bt hHuang) ht4 hbd'
    · intro t hL5 ht htough
      exact theorem1_2_hamconn_general_leafage bt.isTree hcard_bt bt.validGrayMatching
        (nonhamconn_gives_huangHallFailure bt hHuang) hL5 hleaf_le ht htough

end TheoremLeafage

end ChvatalToughness
