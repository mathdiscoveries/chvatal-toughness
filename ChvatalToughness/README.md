# `ChvatalToughness` library

This Lean 4 + Mathlib library holds the proofs behind `Challenge.lean` and `Solution.lean`
one directory up. See `../README.md` for the build commands, the scope of the compared
theorems and the review status.

## Modules

| Module | Contents |
|---|---|
| `Basic.lean` | Toughness, separating sets, Hamiltonicity and the subtour-elimination polytope over Mathlib `SimpleGraph`. |
| `LeafageHamiltonicity.lean` | The core-tree discharging inequalities on finite trees, the leafage bounds they give under a Hall-failure hypothesis, and a sharpness tree. |
| `BBVRigidity.lean` | The Chvátal–Erdős envelope, the gadget barrier on at most seven vertices, and the minimum orders 25, 42 and 59 of generalized BBV two-port graphs. |
| `SEPPhaseTransition.lean` | The chordal BBV graphs `G(M; ℓ, m)` and their subtour-polytope phase transition. |
| `SplitAndExtremals.lean` | Chvátal's split graphs `G_ℓ`, their subtour optimum, and the Petersen and Herschel witnesses. |
| `ChordalBaseTree.lean` | Tree representations, base trees, the Hall-to-cut reduction and the cited hypothesis `HuangTheorem1_1`. |
| `ChordalLeafage.lean` | The leafage theorem for chordal graphs. |
| `ChordalTraceable.lean` | The traceability theorem for chordal graphs. |
| `ChordalExamples.lean` | The sharp discharging trees and the hybrid chordal family `H(ℓ, a, b)`. |
| `SmallOrderCensus.lean` | Menger's theorem, the Chvátal–Erdős theorem and the small-order census for orders 3 to 11. |
| `PaperDraft1.lean` | Statements numbered as in the companion paper, proved from the modules above. |

## Audit modules

- `Verify.lean` runs `#print axioms` on `402` explicitly listed declarations of the library
  (covering 18 of the 19 compared theorems; additional public definitions/structures and the
  chordal bridge `paper_lem_hall_chordal` / `paper_lem_hall_chordal_lib` in `PaperBridges.lean`
  are not enumerated in this 402-query list); `axioms.out` holds its output.
- `Sanity.lean` checks the definitions on small cases and gives hypothesis-satisfiability witnesses.
- `VerifyDraft1.lean`, `VerifyDraft2.lean` and `VerifyMaxLean.lean` are historical axiom-audit
  files from earlier drafts of the companion paper (`axioms-draft1.out` records an earlier 165-declaration
  Draft 1 revision snapshot predating the 176-query `VerifyDraft1.lean` file; the current authoritative
  402-query audit is `Verify.lean` / `VerifyDraft2.lean` recorded in `axioms.out` and `receipt.json`).
