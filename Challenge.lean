/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic
@[expose] public section
open Finset
namespace ChvatalToughness
section
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def numComponents (G : SimpleGraph V) : ℕ :=
  Nat.card G.ConnectedComponent
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def compAfterDelete (G : SimpleGraph V) (S : Finset V) : ℕ :=
  numComponents (G.induce (S : Set V)ᶜ)
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
def IsSeparatingSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  2 ≤ compAfterDelete G S
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
def IsTough (G : SimpleGraph V) (t : ℚ) : Prop :=
  ∀ S : Finset V, IsSeparatingSet G S → t * (compAfterDelete G S : ℚ) ≤ (S.card : ℚ)
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
def IsIndepFinset (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
def HasHamiltonianPathBetween (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ p : G.Walk u v, p.IsHamiltonian
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
def IsHamiltonConnected (G : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v → HasHamiltonianPathBetween G u v
end
section
variable {V : Type*} [DecidableEq V]
theorem crosses_symm (U : Finset V) (u v : V) :
    (decide (u ∈ U) != decide (v ∈ U)) = (decide (v ∈ U) != decide (u ∈ U)) := by sorry
def crosses (U : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => decide (u ∈ U) != decide (v ∈ U), crosses_symm U⟩
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
def cutWeight (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → ℚ) (U : Finset V) : ℚ :=
  ∑ e ∈ G.edgeFinset.filter (fun e => crosses U e = true), f e
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
def fracDeg (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → ℚ) (v : V) : ℚ :=
  ∑ e ∈ G.incidenceFinset v, f e
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
def totalWeight (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → ℚ) : ℚ :=
  ∑ e ∈ G.edgeFinset, f e
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
def IsUnboundedSEP (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → ℚ) : Prop :=
  (∀ e ∈ G.edgeFinset, 0 ≤ f e) ∧
  (∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → 2 ≤ cutWeight G f U)
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
def IsBoundedSEP (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → ℚ) : Prop :=
  IsUnboundedSEP G f ∧ ∀ e ∈ G.edgeFinset, f e ≤ 1
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
def IsSEPPolytope (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → ℚ) : Prop :=
  IsBoundedSEP G f ∧ ∀ v : V, fracDeg G f v = 2
end
def edgeListAdjBool (edges : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  (u != v) && edges.any (fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u))
theorem edgeListAdjBool_symm (edges : List (ℕ × ℕ)) (u v : ℕ) :
    edgeListAdjBool edges u v = edgeListAdjBool edges v u := by sorry
theorem edgeListAdjBool_irrefl (edges : List (ℕ × ℕ)) (u : ℕ) :
    edgeListAdjBool edges u u = false := by sorry
def graphOfEdgeList (n : ℕ) (edges : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj u v := edgeListAdjBool edges u.val v.val = true
  symm := ⟨fun u v h => Eq.mp (congrArg (· = true) (edgeListAdjBool_symm edges u.val v.val)) h⟩
  loopless := ⟨fun u h => Bool.noConfusion ((edgeListAdjBool_irrefl edges u.val).symm.trans h)⟩
instance instDecidableRelGraphOfEdgeList (n : ℕ) (edges : List (ℕ × ℕ)) :
    DecidableRel (graphOfEdgeList n edges).Adj := fun u v =>
  inferInstanceAs (Decidable (edgeListAdjBool edges u.val v.val = true))
section
variable {W : Type*} [Fintype W] [DecidableEq W]
def leafCount (T : SimpleGraph W) [DecidableRel T.Adj] : ℕ :=
  (Finset.univ.filter (fun v : W => T.degree v = 1)).card
end
section
variable {W : Type*} [Fintype W] [DecidableEq W]
def branchCount (T : SimpleGraph W) [DecidableRel T.Adj] : ℕ :=
  (Finset.univ.filter (fun v : W => 3 ≤ T.degree v)).card
end
section
variable {W : Type*} [Fintype W] [DecidableEq W]
def edgeSubsetDeg (B : Finset (Sym2 W)) (v : W) : ℕ :=
  (B.filter (fun e => v ∈ e)).card
end
section
variable {W : Type*} [Fintype W] [DecidableEq W]
noncomputable def activeCompCount (T : SimpleGraph W) [DecidableRel T.Adj]
    (B : Finset (Sym2 W)) : ℕ :=
  Nat.card {c : (T.deleteEdges (B : Set (Sym2 W))).ConnectedComponent |
    ∃ v : W, v ∈ c ∧ T.degree v ≤ 2}
end
section
variable {W : Type*} [Fintype W] [DecidableEq W]
noncomputable def inactiveCompCount (T : SimpleGraph W) [DecidableRel T.Adj]
    (B : Finset (Sym2 W)) : ℕ :=
  Nat.card {c : (T.deleteEdges (B : Set (Sym2 W))).ConnectedComponent |
    ∀ v : W, v ∈ c → 3 ≤ T.degree v}
end
section
variable {W : Type*} [Fintype W] [DecidableEq W]
def IsEdgeMatching (M : Finset (Sym2 W)) : Prop :=
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : W, v ∈ e₁ → v ∈ e₂ → e₁ = e₂
end
section
variable {W : Type*} [Fintype W] [DecidableEq W]
structure ValidGrayMatching (T : SimpleGraph W) [DecidableRel T.Adj]
    (E_gray : Finset (Sym2 W)) : Prop where
  subset_edges : E_gray ⊆ T.edgeFinset
  is_matching : IsEdgeMatching E_gray
  endpoints_deg_two : ∀ e ∈ E_gray, ∀ v : W, v ∈ e → T.degree v = 2
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def omegaPrime (H : SimpleGraph V) (u v : V) (S₀ : Finset V) : ℕ :=
  Nat.card {c : (H.induce (S₀ : Set V)ᶜ).ConnectedComponent |
    ∀ x : ↑(S₀ : Set V)ᶜ, x ∈ c → x.1 ≠ u ∧ x.1 ≠ v}
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
def BBVInteriorCutCond (H : SimpleGraph V) (u v : V) : Prop :=
  ∀ S₀ : Finset V, 1 ≤ omegaPrime H u v S₀ → 2 * omegaPrime H u v S₀ ≤ S₀.card
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
def bbvGadgetMEdges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 4), (1, 2), (1, 4), (1, 5), (1, 6),
   (2, 4), (2, 5), (3, 4), (3, 6), (4, 6)]
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
def bbvGadgetM : SimpleGraph (Fin 7) :=
  graphOfEdgeList 7 bbvGadgetMEdges
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
instance instDecidableRelBBVGadgetM : DecidableRel bbvGadgetM.Adj :=
  instDecidableRelGraphOfEdgeList 7 bbvGadgetMEdges
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
def bbvGadgetLEdges : List (ℕ × ℕ) :=
  [(0, 3), (0, 4), (1, 2), (1, 5), (2, 3), (2, 5), (2, 7),
   (3, 4), (3, 7), (4, 5), (4, 6), (5, 6)]
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
def bbvGadgetL : SimpleGraph (Fin 8) :=
  graphOfEdgeList 8 bbvGadgetLEdges
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
instance instDecidableRelBBVGadgetL : DecidableRel bbvGadgetL.Adj :=
  instDecidableRelGraphOfEdgeList 8 bbvGadgetLEdges
end
def petersenEdges : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
   (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
   (0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]
def petersenGraph : SimpleGraph (Fin 10) :=
  graphOfEdgeList 10 petersenEdges
instance instDecidableRelPetersen : DecidableRel petersenGraph.Adj :=
  instDecidableRelGraphOfEdgeList 10 petersenEdges
abbrev GenBBVVert (ℓ c m : ℕ) (wSize : Fin m → ℕ) : Type :=
  Fin ℓ ⊕ Fin c ⊕ (Σ i : Fin m, Fin (wSize i))
abbrev LocalGadgetVert (w : ℕ) : Type := Bool ⊕ Fin w
def localToGen {ℓ c m : ℕ} {wSize : Fin m → ℕ}
    (portU portV : Fin m → Fin c) (i : Fin m) :
    LocalGadgetVert (wSize i) → GenBBVVert ℓ c m wSize
  | .inl false => .inr (.inl (portU i))
  | .inl true => .inr (.inl (portV i))
  | .inr w => .inr (.inr ⟨i, w⟩)
def localGadgetAdj {ℓ c m : ℕ} {wSize : Fin m → ℕ}
    (G : SimpleGraph (GenBBVVert ℓ c m wSize))
    (portU portV : Fin m → Fin c) (i : Fin m) :
    LocalGadgetVert (wSize i) → LocalGadgetVert (wSize i) → Prop
  | .inl _, .inl _ => False
  | x, y => G.Adj (localToGen portU portV i x) (localToGen portU portV i y)
theorem localGadgetGraph_symm {ℓ c m : ℕ} {wSize : Fin m → ℕ}
    (G : SimpleGraph (GenBBVVert ℓ c m wSize))
    (portU portV : Fin m → Fin c) (i : Fin m) :
    Symmetric (localGadgetAdj G portU portV i) := by sorry
theorem localGadgetGraph_loopless {ℓ c m : ℕ} {wSize : Fin m → ℕ}
    (G : SimpleGraph (GenBBVVert ℓ c m wSize))
    (portU portV : Fin m → Fin c) (i : Fin m) :
    Std.Irrefl (localGadgetAdj G portU portV i) := by sorry
def localGadgetGraph {ℓ c m : ℕ} {wSize : Fin m → ℕ}
    (G : SimpleGraph (GenBBVVert ℓ c m wSize))
    (portU portV : Fin m → Fin c) (i : Fin m) :
    SimpleGraph (LocalGadgetVert (wSize i)) where
  Adj := localGadgetAdj G portU portV i
  symm := ⟨localGadgetGraph_symm G portU portV i⟩
  loopless := localGadgetGraph_loopless G portU portV i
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
abbrev BBVLVert (ℓ m : ℕ) : Type := Fin ℓ ⊕ (Fin m × Fin 8)
def bbvLAdj (ℓ m : ℕ) : BBVLVert ℓ m → BBVLVert ℓ m → Prop
  | .inl k₁, .inl k₂ => k₁ ≠ k₂
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr (i, u), .inr (j, v) =>
      if i = j then
        bbvGadgetL.Adj u v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
      else
        (u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1)
theorem bbvLGraph_symm (ℓ m : ℕ) : Symmetric (bbvLAdj ℓ m) := by sorry
theorem bbvLGraph_loopless (ℓ m : ℕ) : Std.Irrefl (bbvLAdj ℓ m) := by sorry
def bbvLGraph (ℓ m : ℕ) : SimpleGraph (BBVLVert ℓ m) where
  Adj := bbvLAdj ℓ m
  symm := ⟨bbvLGraph_symm ℓ m⟩
  loopless := bbvLGraph_loopless ℓ m
instance instDecidableRelBBVLGraph (ℓ m : ℕ) : DecidableRel (bbvLGraph ℓ m).Adj := fun x y =>
  Sum.casesOn x
    (fun k₁ => Sum.casesOn y (fun k₂ => inferInstanceAs (Decidable (k₁ ≠ k₂))) (fun _ => isTrue trivial))
    (fun p₁ => Sum.casesOn y (fun _ => isTrue trivial)
      (fun p₂ => Prod.casesOn p₁ fun i u => Prod.casesOn p₂ fun j v =>
        inferInstanceAs (Decidable (if i = j then bbvGadgetL.Adj u v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
          else (u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1)))))
abbrev ChordalBBVVert (ℓ m : ℕ) : Type := Fin ℓ ⊕ (Fin m × Fin 7)
def chordalBBVAdj (ℓ m : ℕ) : ChordalBBVVert ℓ m → ChordalBBVVert ℓ m → Prop
  | .inl k₁, .inl k₂ => k₁ ≠ k₂
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr (i, u), .inr (j, v) =>
      if i = j then
        bbvGadgetM.Adj u v
      else
        (u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1)
theorem ChordalBBV_symm (ℓ m : ℕ) : Symmetric (chordalBBVAdj ℓ m) := by sorry
theorem ChordalBBV_loopless (ℓ m : ℕ) : Std.Irrefl (chordalBBVAdj ℓ m) := by sorry
def ChordalBBV (ℓ m : ℕ) : SimpleGraph (ChordalBBVVert ℓ m) where
  Adj := chordalBBVAdj ℓ m
  symm := ⟨ChordalBBV_symm ℓ m⟩
  loopless := ChordalBBV_loopless ℓ m
instance instDecidableRelChordalBBV (ℓ m : ℕ) : DecidableRel (ChordalBBV ℓ m).Adj := fun x y =>
  Sum.casesOn x
    (fun k₁ => Sum.casesOn y (fun k₂ => inferInstanceAs (Decidable (k₁ ≠ k₂))) (fun _ => isTrue trivial))
    (fun p₁ => Sum.casesOn y (fun _ => isTrue trivial)
      (fun p₂ => Prod.casesOn p₁ fun i u => Prod.casesOn p₂ fun j v =>
        inferInstanceAs (Decidable (if i = j then bbvGadgetM.Adj u v else (u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1)))))
abbrev ChvatalSplitVert (ℓ : ℕ) : Type :=
  Fin ℓ ⊕ Fin (2 * ℓ + 1) ⊕ Fin (2 * ℓ + 1)
def chvatalSplitAdj (ℓ : ℕ) : ChvatalSplitVert ℓ → ChvatalSplitVert ℓ → Prop
  | .inl a₁, .inl a₂ => a₁ ≠ a₂
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr (.inl r₁), .inr (.inl r₂) => r₁ ≠ r₂
  | .inr (.inl r₁), .inr (.inr r₂) => r₁ = r₂
  | .inr (.inr r₁), .inr (.inl r₂) => r₁ = r₂
  | .inr (.inr _), .inr (.inr _) => False
theorem ChvatalSplit_symm (ℓ : ℕ) : Symmetric (chvatalSplitAdj ℓ) := by sorry
theorem ChvatalSplit_loopless (ℓ : ℕ) : Std.Irrefl (chvatalSplitAdj ℓ) := by sorry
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
section
variable {W : Type*} [Fintype W] [DecidableEq W]
def leafIncidence (T : SimpleGraph W) [DecidableRel T.Adj] (B : Finset (Sym2 W)) : ℕ :=
  ∑ v ∈ Finset.univ.filter (fun v : W => T.degree v = 1), edgeSubsetDeg B v
end
def HasPerfectEliminationOrdering {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ rank : V → ℕ, Function.Injective rank ∧
    ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → rank u < rank v → rank u < rank w → G.Adj v w
structure TreeRep {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (T : SimpleGraph W) where
  isTree : T.IsTree
  sub : V → Finset W
  sub_nonempty : ∀ x : V, (sub x).Nonempty
  sub_conn : ∀ x : V, (T.induce (sub x : Set W)).Connected
  adj_iff : ∀ x y : V, x ≠ y → (G.Adj x y ↔ ¬Disjoint (sub x) (sub y))
def TreeRep.bag {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {T : SimpleGraph W} (rep : TreeRep G T) (z : W) : Finset V :=
  Finset.univ.filter (fun x : V => z ∈ rep.sub x)
structure TreeHypergraphSystem {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (U : Type*) [Fintype U] [DecidableEq U] where
  sub : U → Finset W
  sub_nonempty : ∀ x : U, (sub x).Nonempty
  sub_conn : ∀ x : U, (T.induce (sub x : Set W)).Connected
  edges : Sym2 W → Finset (Finset U)
  edges_valid : ∀ e ∈ T.edgeFinset, ∀ h ∈ edges e,
    (∃ x : U, h = {x} ∧ ∀ w : W, w ∈ e → w ∈ sub x) ∨
    (∃ x y : U, x ≠ y ∧ h = {x, y} ∧
      ∃ t u : W, e = s(t, u) ∧ t ∈ sub x ∧ u ∈ sub y)
  loop_complete : ∀ e ∈ T.edgeFinset, ∀ x : U,
    (∀ w : W, w ∈ e → w ∈ sub x) → ({x} : Finset U) ∈ edges e
def TreeHypergraphSystem.unionEdges {W U : Type*} [Fintype W] [DecidableEq W]
    [Fintype U] [DecidableEq U] {T : SimpleGraph W} [DecidableRel T.Adj]
    (sys : TreeHypergraphSystem T U) (X : Finset (Sym2 W)) : Finset (Finset U) :=
  X.biUnion sys.edges
def HasMatchingOfSize {U : Type*} [DecidableEq U] (H : Finset (Finset U)) (k : ℕ) : Prop :=
  ∃ M : Finset (Finset U), M ⊆ H ∧ k ≤ M.card ∧ (M : Set (Finset U)).PairwiseDisjoint id
def HasQSDR {W U : Type*} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    {T : SimpleGraph W} [DecidableRel T.Adj]
    (sys : TreeHypergraphSystem T U) (q : Sym2 W → ℕ) : Prop :=
  ∃ M : Sym2 W → Finset (Finset U),
    (∀ e ∈ T.edgeFinset, M e ⊆ sys.edges e ∧ (M e).card = q e) ∧
    (∀ e ∈ T.edgeFinset, (M e : Set (Finset U)).PairwiseDisjoint id) ∧
    (∀ e₁ ∈ T.edgeFinset, ∀ e₂ ∈ T.edgeFinset, e₁ ≠ e₂ →
      ∀ h₁ ∈ M e₁, ∀ h₂ ∈ M e₂, Disjoint h₁ h₂)
def HuangTheorem1_1 : Prop :=
  ∀ (m k : ℕ) (T : SimpleGraph (Fin m)) [DecidableRel T.Adj],
    T.IsTree →
    ∀ (sys : TreeHypergraphSystem T (Fin k)) (q : Sym2 (Fin m) → ℕ),
      (∀ e ∈ T.edgeFinset, 1 ≤ q e) →
      (∀ X : Finset (Sym2 (Fin m)), X ⊆ T.edgeFinset →
        HasMatchingOfSize (sys.unionEdges X) (∑ e ∈ X, q e)) →
      HasQSDR sys q
structure BaseTree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  n : ℕ
  T : SimpleGraph (Fin n)
  [decT : DecidableRel T.Adj]
  isTree : T.IsTree
  card_ge_two : 2 ≤ n
  I : Finset V
  I_indep : IsIndepFinset G I
  Q : V → Finset (Fin n)
  Q_nonempty : ∀ x : V, (Q x).Nonempty
  Q_conn : ∀ x : V, (T.induce (Q x : Set (Fin n))).Connected
  I_disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Q i) (Q j)
  I_card_le_two : ∀ i ∈ I, (Q i).card ≤ 2
  I_card_two_deg : ∀ i ∈ I, (Q i).card = 2 → ∀ w ∈ Q i, T.degree w = 2
  deg_le_two_in_I : ∀ w : Fin n, T.degree w ≤ 2 → ∃ i ∈ I, w ∈ Q i
  adj_of_inter : ∀ x y : V, x ≠ y → ¬Disjoint (Q x) (Q y) → G.Adj x y
  adj_bridge : ∀ x y : V, G.Adj x y →
    ¬Disjoint (Q x) (Q y) ∨
      ∃ t u : Fin n, T.Adj t u ∧ t ∈ Q x ∧ u ∈ Q y ∧ x ∉ I ∧ y ∉ I
instance instBaseTreeDecT {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (bt : BaseTree G) : DecidableRel bt.T.Adj := bt.decT
def BaseTree.E_gray {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (bt : BaseTree G) : Finset (Sym2 (Fin bt.n)) :=
  bt.T.edgeFinset.filter (fun e => ∃ i ∈ bt.I, ∀ w : Fin bt.n, w ∈ bt.Q i ↔ w ∈ e)
def BaseTree.E_black {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (bt : BaseTree G) : Finset (Sym2 (Fin bt.n)) :=
  bt.T.edgeFinset \ bt.E_gray
def BaseTree.U {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (bt : BaseTree G) : Finset V :=
  Finset.univ \ bt.I
theorem BaseTree.existsUnique_grayOwner {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (bt : BaseTree G) {e : Sym2 (Fin bt.n)} (he : e ∈ bt.E_gray) :
    ∃! i : V, i ∈ bt.I ∧ ∀ w : Fin bt.n, w ∈ bt.Q i ↔ w ∈ e := by
  have he' := Finset.mem_filter.mp he
  rcases he'.2 with ⟨i, hiI, hiQ⟩
  refine ⟨i, ⟨hiI, hiQ⟩, ?_⟩
  rintro j ⟨hjI, hjQ⟩
  by_contra hji
  have he_edge : e ∈ bt.T.edgeSet := SimpleGraph.mem_edgeFinset.mp he'.1
  induction e using Sym2.ind with
  | _ a b =>
    have ha_i : a ∈ bt.Q i := (hiQ a).mpr (Sym2.mem_mk_left a b)
    have ha_j : a ∈ bt.Q j := (hjQ a).mpr (Sym2.mem_mk_left a b)
    exact Finset.disjoint_left.mp (bt.I_disj j hjI i hiI hji) ha_j ha_i
noncomputable def BaseTree.grayOwner {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (bt : BaseTree G) (e : {e // e ∈ bt.E_gray}) : V :=
  (bt.existsUnique_grayOwner e.2).exists.choose
def BaseTree.hypergraphSystem {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (bt : BaseTree G) (Z : Finset V) :
    TreeHypergraphSystem bt.T {x : V // x ∈ bt.U \ Z} where
  sub := fun x => bt.Q x.1
  sub_nonempty := fun x => bt.Q_nonempty x.1
  sub_conn := fun x => bt.Q_conn x.1
  edges := fun e =>
    (Finset.univ.filter (fun x : {x : V // x ∈ bt.U \ Z} => ∀ w : Fin bt.n, w ∈ e → w ∈ bt.Q x.1)).image
      (fun x => {x}) ∪
    ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : {x : V // x ∈ bt.U \ Z} × {x : V // x ∈ bt.U \ Z} =>
        p.1 ≠ p.2 ∧ G.Adj p.1.1 p.2.1 ∧
        ∃ t u : Fin bt.n, e = s(t, u) ∧ t ∈ bt.Q p.1.1 ∧ u ∈ bt.Q p.2.1)).image
      (fun p => {p.1, p.2})
  edges_valid := fun e _ h hh =>
    Or.elim (Finset.mem_union.mp hh)
      (fun h1 => Exists.elim (Finset.mem_image.mp h1) (fun x hx =>
        Or.inl ⟨x, hx.2.symm, (Finset.mem_filter.mp hx.1).2⟩))
      (fun h2 => Exists.elim (Finset.mem_image.mp h2) (fun p hp =>
        Exists.elim (Finset.mem_filter.mp hp.1).2.2.2 (fun t ht =>
          Exists.elim ht (fun u hu =>
            Or.inr ⟨p.1, p.2, (Finset.mem_filter.mp hp.1).2.1, hp.2.symm, t, u, hu.1, hu.2.1, hu.2.2⟩))))
  loop_complete := fun e _ x hx =>
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
section
variable {V : Type*} [Fintype V] [DecidableEq V]
def HasHamiltonianPath (G : SimpleGraph V) : Prop :=
  ∃ u v : V, HasHamiltonianPathBetween G u v
end
theorem sharpBranchOf_lt (L : ℕ) (hL : 3 ≤ L) (k : Fin L) : min (L - 3) (k.val - 1) < L - 2 := by sorry
def sharpBranchOf (L : ℕ) (hL : 3 ≤ L) (k : Fin L) : Fin (L - 2) :=
  ⟨min (L - 3) (k.val - 1), sharpBranchOf_lt L hL k⟩
def sharpTreeAdj (L : ℕ) (hL : 3 ≤ L) :
    (Fin (L - 2) ⊕ (Fin L × Fin 3)) → (Fin (L - 2) ⊕ (Fin L × Fin 3)) → Prop
  | .inl i, .inl j => (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)
  | .inl i, .inr (k, p) => p = 0 ∧ i = sharpBranchOf L hL k
  | .inr (k, p), .inl i => p = 0 ∧ i = sharpBranchOf L hL k
  | .inr (k₁, p₁), .inr (k₂, p₂) =>
      k₁ = k₂ ∧ ((p₁ = 0 ∧ p₂ = 1) ∨ (p₁ = 1 ∧ p₂ = 0) ∨ (p₁ = 1 ∧ p₂ = 2) ∨ (p₁ = 2 ∧ p₂ = 1))
theorem sharpTree_symm (L : ℕ) (hL : 3 ≤ L) : Symmetric (sharpTreeAdj L hL) := by sorry
theorem sharpTree_loopless (L : ℕ) (hL : 3 ≤ L) : Std.Irrefl (sharpTreeAdj L hL) := by sorry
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
abbrev HybridVert (ℓ a b : ℕ) := Fin ℓ ⊕ (Fin a × Fin 7) ⊕ (Fin b × Fin 2)
theorem neZero7 : NeZero 7 := ⟨Nat.succ_ne_zero 6⟩
theorem neZero2 : NeZero 2 := ⟨Nat.succ_ne_zero 1⟩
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
theorem HybridGraph_symm (ℓ a b : ℕ) : Symmetric (@hybridAdj ℓ a b) := by sorry
theorem HybridGraph_loopless (ℓ a b : ℕ) : Std.Irrefl (@hybridAdj ℓ a b) := by sorry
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
theorem HybridHostTree_symm (a b : ℕ) : Symmetric (@hybridTreeAdj a b) := by sorry
theorem HybridHostTree_loopless (a b : ℕ) : Std.Irrefl (@hybridTreeAdj a b) := by sorry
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
section
variable {V : Type*} [Fintype V] [DecidableEq V]
def IsKConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  k + 1 ≤ Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce (S : Set V)ᶜ).Connected
end
def path3Graph : SimpleGraph (Fin 3) := graphOfEdgeList 3 [(0, 1), (1, 2)]
instance instDecidableRelPath3Graph : DecidableRel path3Graph.Adj := instDecidableRelGraphOfEdgeList 3 [(0, 1), (1, 2)]
def path4Graph : SimpleGraph (Fin 4) := graphOfEdgeList 4 [(0, 1), (1, 2), (2, 3)]
instance instDecidableRelPath4Graph : DecidableRel path4Graph.Adj := instDecidableRelGraphOfEdgeList 4 [(0, 1), (1, 2), (2, 3)]
def k23Graph : SimpleGraph (Fin 5) :=
  graphOfEdgeList 5 [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
instance instDecidableRelK23Graph : DecidableRel k23Graph.Adj := instDecidableRelGraphOfEdgeList 5 [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
def w6Graph : SimpleGraph (Fin 6) :=
  graphOfEdgeList 6 [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (4, 5)]
instance instDecidableRelW6Graph : DecidableRel w6Graph.Adj :=
  instDecidableRelGraphOfEdgeList 6 [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (4, 5)]
abbrev Sp1Vert (m : ℕ) : Type := Fin 3 ⊕ Fin (4 + m)
def sp1Adj (m : ℕ) : Sp1Vert m → Sp1Vert m → Prop
  | .inr u, .inr v => u ≠ v
  | .inl j, .inr v => v.val = 0 ∨ v.val = j.val + 1
  | .inr v, .inl j => v.val = 0 ∨ v.val = j.val + 1
  | .inl _, .inl _ => False
theorem sp1Family_symm (m : ℕ) : Symmetric (sp1Adj m) := by sorry
theorem sp1Family_loopless (m : ℕ) : Std.Irrefl (sp1Adj m) := by sorry
def sp1Family (m : ℕ) : SimpleGraph (Sp1Vert m) where
  Adj := sp1Adj m
  symm := ⟨sp1Family_symm m⟩
  loopless := sp1Family_loopless m
instance instDecidableRelSp1Family (m : ℕ) : DecidableRel (sp1Family m).Adj := fun u v =>
  Sum.casesOn u
    (fun j => Sum.casesOn v (fun _ => isFalse id) (fun w => inferInstanceAs (Decidable (w.val = 0 ∨ w.val = j.val + 1))))
    (fun w => Sum.casesOn v (fun j => inferInstanceAs (Decidable (w.val = 0 ∨ w.val = j.val + 1))) (fun z => inferInstanceAs (Decidable (w ≠ z))))
section
variable {W : Type*} [Fintype W] [DecidableEq W]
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
  sorry
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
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
  sorry
end
section
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem paper_trace {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T₀ : SimpleGraph W} [DecidableRel T₀.Adj]
    (hHuang : HuangTheorem1_1)
    (rep : TreeRep G T₀) (hcard : 1 ≤ Fintype.card V) :
    (IsTough G 4 → leafCount T₀ ≤ 11 → HasHamiltonianPath G) ∧
    (∀ t : ℚ, 12 ≤ leafCount T₀ → 5 - (7 : ℚ) / ((leafCount T₀ : ℚ) - 5) < t → IsTough G t →
      HasHamiltonianPath G) := by
  sorry
end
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
  sorry
theorem paper_chordalBBV {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) :
    Fintype.card (ChordalBBVVert ℓ m) = ℓ + 7 * m ∧
    HasPerfectEliminationOrdering (ChordalBBV ℓ m) ∧
    (∀ f : Sym2 (ChordalBBVVert ℓ m) → ℚ, IsUnboundedSEP (ChordalBBV ℓ m) f →
      29 * (m : ℚ) / 4 ≤ totalWeight (ChordalBBV ℓ m) f) ∧
    (2 * ℓ + 1 ≤ m → ¬(ChordalBBV ℓ m).IsHamiltonian ∧
      ((∃ f : Sym2 (ChordalBBVVert ℓ m) → ℚ, IsSEPPolytope (ChordalBBV ℓ m) f) ↔ m ≤ 4 * ℓ)) := by
  sorry
theorem paper_chordal_not_fractional (ε : ℚ) (hε : 0 < ε) :
    ∃ ℓ m : ℕ, 2 ≤ ℓ ∧ m = 4 * ℓ + 1 ∧
      HasPerfectEliminationOrdering (ChordalBBV ℓ m) ∧
      IsTough (ChordalBBV ℓ m) (13 / 8 - ε) ∧
      ¬∃ f : Sym2 (ChordalBBVVert ℓ m) → ℚ, IsSEPPolytope (ChordalBBV ℓ m) f := by
  sorry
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
  sorry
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
  sorry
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
  sorry
theorem exists_reduced_treeRep {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {T : SimpleGraph W} [DecidableRel T.Adj]
    (rep : TreeRep G T) :
    ∃ (n : ℕ) (T' : SimpleGraph (Fin n)) (_ : DecidableRel T'.Adj) (rep' : TreeRep G T'),
      leafCount T' ≤ leafCount T ∧
      branchCount T' ≤ branchCount T ∧
      (∀ y z : Fin n, T'.Adj y z → ¬(rep'.bag z ⊆ rep'.bag y)) ∧
      (2 ≤ n → ∀ z : Fin n, T'.degree z = 1 → ∃ x : V, rep'.sub x = {z}) := by
  sorry
theorem hall_separating_set_components {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (bt : BaseTree G)
    {C : Finset V} (hCU : C ⊆ bt.U)
    {B D : Finset (Sym2 (Fin bt.n))}
    (hB_sub : B ⊆ bt.E_black)
    (hB_def : ∀ e ∈ bt.E_black, e ∈ B ↔
      ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C)
    (hD_sub : D ⊆ bt.E_gray)
    (hD_hit : ∀ e ∈ D, ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C)
    (hD_disj_B : ∀ d ∈ D, ∀ b ∈ B, ∀ w : Fin bt.n, w ∈ d → w ∉ b) :
    let D_owners : Finset V := (D.attach).image (fun d => bt.grayOwner ⟨d.1, hD_sub d.2⟩)
    let S : Finset V := C ∪ D_owners
    S.card = C.card + D.card ∧
    activeCompCount bt.T B + D.card ≤ compAfterDelete G S := by
  sorry
theorem hall_failure_vertex_cover {W U : Type*} [Fintype W] [DecidableEq W]
    [Fintype U] [DecidableEq U] {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (sys : TreeHypergraphSystem T U)
    {F₀ : Finset (Sym2 W)} (hF₀ : F₀ ⊆ T.edgeFinset) {k : ℕ}
    (hno : ¬HasMatchingOfSize (sys.unionEdges F₀) k) :
    ∃ C : Finset U, C.card < k ∧ ∀ h ∈ sys.unionEdges F₀, ¬Disjoint C h := by
  sorry
section
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem sdr_gives_isHamiltonian {G : SimpleGraph V} [DecidableRel G.Adj] (bt : BaseTree G)
    (hcard : 3 ≤ Fintype.card V)
    (hsdr : HasQSDR (bt.hypergraphSystem ∅) (fun e => if e ∈ bt.E_gray then 1 else 2)) :
    G.IsHamiltonian := by
  sorry
end
theorem paper_hybrid {ℓ a b : ℕ} (hℓ : 1 ≤ ℓ) (hab : a + b = 2 * ℓ + 1) :
    Fintype.card (HybridVert ℓ a b) = ℓ + 7 * a + 2 * b ∧
    HasPerfectEliminationOrdering (HybridGraph ℓ a b) ∧
    ¬(HybridGraph ℓ a b).IsHamiltonian ∧
    (∃ rep : TreeRep (HybridGraph ℓ a b) (HybridHostTree a b),
      leafCount (HybridHostTree a b) = 2 * a + b) ∧
    (∀ (W : Type) [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
      TreeRep (HybridGraph ℓ a b) T → 2 * a + b ≤ leafCount T) := by
  sorry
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
  sorry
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
  sorry
theorem paper_gadget {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (hlo : 3 ≤ Fintype.card V) (hno : ¬HasHamiltonianPathBetween H u v) :
    (Fintype.card V ≤ 5 →
      ∃ S₀ : Finset V, 1 ≤ omegaPrime H u v S₀ ∧ S₀.card ≤ omegaPrime H u v S₀) ∧
    (Fintype.card V ≤ 7 →
      ∃ S₀ : Finset V, 1 ≤ omegaPrime H u v S₀ ∧ S₀.card + 1 ≤ 2 * omegaPrime H u v S₀) := by
  sorry
theorem paper_gadgetL : ¬HasHamiltonianPathBetween bbvGadgetL 0 1 ∧
    BBVInteriorCutCond bbvGadgetL 0 1 := by
  sorry
theorem paper_bbvL_sep {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 2 * ℓ + 1 ≤ m) :
    Fintype.card (BBVLVert ℓ m) = ℓ + 8 * m ∧ ¬(bbvLGraph ℓ m).IsHamiltonian ∧
    ∃ f : Sym2 (BBVLVert ℓ m) → ℚ, IsSEPPolytope (bbvLGraph ℓ m) f := by
  sorry
theorem paper_petersen : ¬petersenGraph.IsHamiltonian ∧ IsTough petersenGraph (4 / 3) ∧
    (∀ t : ℚ, IsTough petersenGraph t → t ≤ 4 / 3) ∧
    ∃ f : Sym2 (Fin 10) → ℚ, IsSEPPolytope petersenGraph f := by
  sorry
theorem paper_lem_hall {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (bt : BaseTree G) :
    (∀ {F₀ : Finset (Sym2 (Fin bt.n))}, F₀ ⊆ bt.T.edgeFinset →
      ∀ {q : Sym2 (Fin bt.n) → ℕ}, (∀ e ∈ F₀, 1 ≤ q e) →
      ¬HasMatchingOfSize ((bt.hypergraphSystem ∅).unionEdges F₀) (∑ e ∈ F₀, q e) →
      ∃ C : Finset V, C ⊆ bt.U ∧ C.card ≤ (∑ e ∈ F₀, q e) - 1 ∧
        ∀ h ∈ (bt.hypergraphSystem ∅).unionEdges F₀, ∃ x ∈ h, x.1 ∈ C) ∧
    (∀ {C : Finset V}, C ⊆ bt.U →
      ∀ {B D : Finset (Sym2 (Fin bt.n))}
      (hB_sub : B ⊆ bt.E_black)
      (_ : ∀ e ∈ bt.E_black, e ∈ B ↔
        ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C)
      (hD_sub : D ⊆ bt.E_gray)
      (_ : ∀ e ∈ D, ∀ h ∈ (bt.hypergraphSystem ∅).edges e, ∃ x ∈ h, x.1 ∈ C)
      (_ : ∀ d ∈ D, ∀ b ∈ B, ∀ w : Fin bt.n, w ∈ d → w ∉ b),
      let D_owners : Finset V := (D.attach).image (fun d => bt.grayOwner ⟨d.1, hD_sub d.2⟩)
      let S : Finset V := C ∪ D_owners
      S.card = C.card + D.card ∧
      activeCompCount bt.T B + D.card ≤ compAfterDelete G S) := by
  sorry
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
      (∀ t : ℚ, IsTough (HybridGraph 2 4 1) t → t ≤ 3 / 2)) := by
  sorry
end ChvatalToughness
