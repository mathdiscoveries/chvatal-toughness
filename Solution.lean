/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChvatalToughness
public import ChvatalToughness.PaperBridges

/-!
# Palomar Solution: Toughness and Hamilton Cycles in Chordal Graphs of Bounded Leafage, in Two-Port Graphs, and in Graphs of Order at Most 11

Re-exports the proved theorems of `ChvatalToughness` matching `Challenge.lean`.
Generated and checked by AI systems.
-/

@[expose] public section

namespace ChvatalToughness

/-- **Lemma `lem:hall` (exact chordal, non-complete bridge corollary)**, proved from the stronger
abstract-`BaseTree` theorem `paper_lem_hall` via `paper_lem_hall_chordal_lib`. -/
theorem paper_lem_hall_chordal {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (cbt : ChordalBaseTree G) :
    (∀ {F₀ : Finset (Sym2 (Fin cbt.bt.n))}, F₀ ⊆ cbt.bt.T.edgeFinset → ∀ {q : Sym2 (Fin cbt.bt.n) → ℕ}, (∀ e ∈ F₀, 1 ≤ q e) →
      ¬HasMatchingOfSize ((cbt.bt.hypergraphSystem ∅).unionEdges F₀) (∑ e ∈ F₀, q e) →
      ∃ C : Finset V, C ⊆ cbt.bt.U ∧ C.card ≤ (∑ e ∈ F₀, q e) - 1 ∧ ∀ h ∈ (cbt.bt.hypergraphSystem ∅).unionEdges F₀, ∃ x ∈ h, x.1 ∈ C) ∧
    (∀ {C : Finset V}, C ⊆ cbt.bt.U → ∀ {B D : Finset (Sym2 (Fin cbt.bt.n))} (_ : B ⊆ cbt.bt.E_black)
      (_ : ∀ e ∈ cbt.bt.E_black, e ∈ B ↔ ∀ h ∈ (cbt.bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C) (hD_sub : D ⊆ cbt.bt.E_gray)
      (_ : ∀ e ∈ D, ∀ h ∈ (cbt.bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C) (_ : ∀ d ∈ D, ∀ b ∈ B, ∀ w : Fin cbt.bt.n, w ∈ d → w ∉ b),
      let D_owners : Finset V := (D.attach).image (fun d => cbt.bt.grayOwner ⟨d.1, hD_sub d.2⟩); let S : Finset V := C ∪ D_owners
      S.card = C.card + D.card ∧ activeCompCount cbt.bt.T B + D.card ≤ compAfterDelete G S) :=
  paper_lem_hall_chordal_lib cbt

end ChvatalToughness
