/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChvatalToughness.ChordalBaseTree
public import ChvatalToughness.PaperDraft1

/-!
# Exact Paper-Class Bridge Corollaries for `ChvatalToughness`

Restricts stronger abstract-domain theorems in `ChvatalToughness` to the exact graph classes
stated in the companion paper, keeping the stronger theorems intact alongside the bridges.
-/

@[expose] public section

namespace ChvatalToughness

/-- A base tree of a finite chordal, non-complete graph `G`: bundles an abstract `BaseTree G`
with chordality (`HasPerfectEliminationOrdering G`) and non-completeness
(`∃ x y : V, x ≠ y ∧ ¬G.Adj x y`), matching the exact hypothesis of Lemma `lem:hall` in the
companion paper. -/
structure ChordalBaseTree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  bt : BaseTree G
  chordal : HasPerfectEliminationOrdering G
  not_complete : ∃ x y : V, x ≠ y ∧ ¬G.Adj x y

/-- **Lemma `lem:hall` (exact chordal, non-complete bridge corollary)**: restricts the stronger
abstract-`BaseTree` theorem `paper_lem_hall` to finite chordal, non-complete graphs carrying a
base tree (`ChordalBaseTree G`). -/
theorem paper_lem_hall_chordal_lib {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (cbt : ChordalBaseTree G) :
    (∀ {F₀ : Finset (Sym2 (Fin cbt.bt.n))}, F₀ ⊆ cbt.bt.T.edgeFinset →
      ∀ {q : Sym2 (Fin cbt.bt.n) → ℕ}, (∀ e ∈ F₀, 1 ≤ q e) →
      ¬HasMatchingOfSize ((cbt.bt.hypergraphSystem ∅).unionEdges F₀) (∑ e ∈ F₀, q e) →
      ∃ C : Finset V, C ⊆ cbt.bt.U ∧ C.card ≤ (∑ e ∈ F₀, q e) - 1 ∧
        ∀ h ∈ (cbt.bt.hypergraphSystem ∅).unionEdges F₀, ∃ x ∈ h, x.1 ∈ C) ∧
    (∀ {C : Finset V}, C ⊆ cbt.bt.U →
      ∀ {B D : Finset (Sym2 (Fin cbt.bt.n))}
      (_ : B ⊆ cbt.bt.E_black)
      (_ : ∀ e ∈ cbt.bt.E_black, e ∈ B ↔
        ∀ h ∈ (cbt.bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C)
      (hD_sub : D ⊆ cbt.bt.E_gray)
      (_ : ∀ e ∈ D, ∀ h ∈ (cbt.bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C)
      (_ : ∀ d ∈ D, ∀ b ∈ B, ∀ w : Fin cbt.bt.n, w ∈ d → w ∉ b),
      let D_owners : Finset V := (D.attach).image (fun d => cbt.bt.grayOwner ⟨d.1, hD_sub d.2⟩)
      let S : Finset V := C ∪ D_owners
      S.card = C.card + D.card ∧
      activeCompCount cbt.bt.T B + D.card ≤ compAfterDelete G S) :=
  paper_lem_hall cbt.bt

end ChvatalToughness
