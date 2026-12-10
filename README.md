# Toughness and Hamilton Cycles in Chordal Graphs of Bounded Leafage, in Two-Port Graphs, and in Graphs of Order at Most 11

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/chvatal-toughness
- **Repository:** https://github.com/mathdiscoveries/chvatal-toughness
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

`lake build` compiles the default Lake targets (`Challenge`, `Solution`, and the Lean proof library). The audit modules build individually:

```bash
lake build ChvatalToughness.Verify   # #print axioms for 402 explicitly listed declarations
lake build ChvatalToughness.Sanity   # definition calibrations and non-vacuity witnesses
```

Independent `Challenge`/`Solution` equivalence checking runs via the external Palomar Comparator after submission against `comparator.json`, which lists **19** compared theorems (the 18 numbered theorems, propositions, and lemmas of the companion paper plus the chordal bridge corollary `paper_lem_hall_chordal` alongside the stronger abstract-`BaseTree` lemma `paper_lem_hall`). `Solution.lean` and the audited `ChvatalToughness` library contain zero `sorry`, zero `native_decide`, and standard axioms only, while `Challenge.lean` holds the 19 intentional Palomar Comparator `sorry` placeholders. `Verify.lean` and `VerifyDraft2.lean` explicitly print axioms for 402 listed declarations (covering 18 of the 19 compared theorems; `paper_lem_hall_chordal` is compiled in `Solution.lean`, mapped in `ChvatalToughness/fidelity.json`, and checked mechanically by Palomar Comparator after submission).

## Scope

- `paper_leafage` and `paper_trace` take one cited published theorem as an explicit hypothesis: `HuangTheorem1_1` (X. Huang, arXiv:2608.10193v2, Theorem 1.1), stated as a `Prop` in `ChvatalToughness/ChordalBaseTree.lean`. No other compared theorem uses it.
- `paper_small_order_census_maxlean` proves part of the paper's small-order theorem: the bounds for orders 3 to 9, every witness, and a structural reduction at orders 10 and 11. The values at orders 10 and 11 and the uniqueness of the Petersen graph rest on an external computation and are not claimed in Lean.

## Prior Work and Antecedents

- **V. Chvátal**, *"Tough graphs and Hamiltonian circuits"* (`https://doi.org/10.1016/0012-365X(73)90138-6`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Toughness, the conjecture, and the split graphs Sp_l.
- **X. Huang**, *"A Necessary and Sufficient Hall Condition for Hypergraphs"* (`https://arxiv.org/abs/2608.10193`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Theorem 1.1 (Hall theorem for tree-structured systems) and Lemma 3.3 are used in the proofs of the theorems on bounded leafage and on Hamilton paths; for the base tree and for the cover; 5-tough.
- **T. Kaiser, D. Král', and L. Stacho**, *"Tough spiders"* (`https://doi.org/10.1002/jgt.20244`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). 3/2-tough spider graphs are Hamiltonian; definition of spider graphs.
- **V. Chvátal and P. Erdős** (1972), *"A note on Hamiltonian circuits"* (`https://doi.org/10.1016/0012-365X(72)90079-9`) — Classical alpha(G) <= kappa(G) Hamiltonicity criterion used as background for the Chvatal-Erdos toughness envelope in BBVRigidity.lean.
- **D. Bauer, H. J. Broersma, and H. J. Veldman** (2000), *"Not every 2-tough graph is Hamiltonian"* (`https://doi.org/10.1016/S0166-218X(99)00141-9`) — Consulted via zbMATH review Zbl 0934.05083 and secondary citations (full text paywalled). Supplies the two-port graph construction G(J; l, m) and 7-vertex gadgets independently formalized from first principles in BBVRigidity.lean and SEPPhaseTransition.lean.
- **A. Kabela and T. Kaiser** (2017), *"10-tough chordal graphs are Hamiltonian"* (`https://arxiv.org/abs/1508.02568`) — Read in full (arXiv:1508.02568v3). Establishes 10-tough chordal Hamiltonicity and introduces the tree-representation / base-tree framework built on here.
- **Z. Wang** (2026), *"Toughness Bounds for Fractional Hamiltonicity and Resistance Positivity"* (`https://arxiv.org/abs/2609.03412`) — Read in full (v1). Background source for fractional Hamiltonicity, the subtour program, and toughness bounds for fractional Hamiltonicity.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
