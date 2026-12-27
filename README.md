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
lake build ChvatalToughness.Sanity   # definition calibrations and hypothesis-satisfiability witnesses
```

Independent `Challenge`/`Solution` equivalence checking runs via the external Palomar Comparator after submission against `comparator.json`, which lists **19** compared theorems (the 18 numbered theorems, propositions, and lemmas of the companion paper, including the chordal Hall bridge `paper_lem_hall_chordal` [`C11`], plus the stronger abstract-`BaseTree` Lean generalization `paper_lem_hall` [`C19`]). `Solution.lean` and the audited `ChvatalToughness` library contain zero `sorry`, zero `native_decide`, and standard axioms only, while `Challenge.lean` holds the 19 intentional Palomar Comparator `sorry` placeholders. `Verify.lean` and `VerifyDraft2.lean` explicitly print axioms for 402 listed declarations (covering 18 of the 19 compared theorems; `paper_lem_hall_chordal` is compiled in `Solution.lean`, mapped in `ChvatalToughness/fidelity.json`, and checked mechanically by Palomar Comparator after submission).

## Scope

- `paper_leafage` and `paper_trace` take one cited unrefereed preprint theorem as an explicit hypothesis: `HuangTheorem1_1` (X. Huang, arXiv:2608.10193v2, Theorem 1.1), stated as a `Prop` in `ChvatalToughness/ChordalBaseTree.lean`. No other compared theorem uses it.
- `paper_small_order_census_maxlean` proves part of the paper's small-order theorem: the bounds for orders 3 to 9, every witness, and a structural reduction at orders 10 and 11. The values at orders 10 and 11 and the uniqueness of the Petersen graph rest on an external computation and are not claimed in Lean.

## Prior Work and Antecedents

- **V. Chvátal**, *"Tough graphs and Hamiltonian circuits"* (`https://doi.org/10.1016/0012-365X(73)90138-6`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Toughness, the conjecture, and the split graphs Sp_l.
- **X. Huang**, *"A Necessary and Sufficient Hall Condition for Hypergraphs"* (`https://arxiv.org/abs/2608.10193`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Theorem 1.1 (Hall theorem for tree-structured systems) and Lemma 3.3 are used in the proofs of the theorems on bounded leafage and on Hamilton paths; for the base tree and for the cover; 5-tough.
- **T. Kaiser, D. Král', and L. Stacho**, *"Tough spiders"* (`https://doi.org/10.1002/jgt.20244`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). 3/2-tough spider graphs are Hamiltonian; definition of spider graphs.
- **V. Chvátal and P. Erdős** (1972), *"A note on Hamiltonian circuits"* (`https://doi.org/10.1016/0012-365X(72)90079-9`) — Classical alpha(G) <= kappa(G) Hamiltonicity criterion used as background for the Chvatal-Erdos toughness envelope in BBVRigidity.lean.
- **D. Bauer, H. J. Broersma, and H. J. Veldman** (2000), *"Not every 2-tough graph is Hamiltonian"* (`https://doi.org/10.1016/S0166-218X(99)00141-9`) — Consulted via zbMATH review Zbl 0934.05083 and secondary citations (full text paywalled). Establishes the benchmark of non-Hamiltonian graphs with toughness arbitrarily close to 9/4 (and chordal non-Hamiltonian graphs approaching 7/4) via the two-port graph construction G(J; l, m) and gadgets L and M, which supply the named attainment witnesses G(L; 1, 3), G(L; 2, 5), G(L; 3, 7) and chordal examples independently formalized from first principles in BBVRigidity.lean and SEPPhaseTransition.lean; distinct from this submission's minimum-order lower bounds (25, 42, 59) for the generalized two-port class IsGenBBVGraph.
- **A. Kabela and T. Kaiser** (2017), *"10-tough chordal graphs are Hamiltonian"* (`https://arxiv.org/abs/1508.02568`) — Read in full (arXiv:1508.02568v3). Establishes 10-tough chordal Hamiltonicity and introduces the tree-representation / base-tree framework built on here.
- **Z. Wang** (2026), *"Toughness Bounds for Fractional Hamiltonicity and Resistance Positivity"* (`https://arxiv.org/abs/2609.03412`) — Read in full (v1). Background source for fractional Hamiltonicity, the subtour program, and toughness bounds for fractional Hamiltonicity.
- **D. R. Fulkerson and O. A. Gross** (1965), *"Incidence matrices and interval graphs"* (`https://doi.org/10.2140/pjm.1965.15.835`, *Pacific J. Math.* 15, 835–855) — Secondary citation (full text unread). Characterization of chordal graphs via perfect elimination orderings.
- **F. Gavril** (1974), *"The intersection graphs of subtrees in trees are exactly the chordal graphs"* (`https://doi.org/10.1016/0095-8956(74)90094-X`, *J. Combin. Theory Ser. B* 16, 47–56) — Secondary citation (full text unread). Subtree-intersection characterization of chordal graphs.
- **J. M. Keil** (1985), *"Finding Hamiltonian circuits in interval graphs"* (`https://doi.org/10.1016/0020-0190(85)90050-X`, *Inform. Process. Lett.* 20, 201–206) — Secondary citation (full text unread). 1-tough interval graphs are Hamiltonian.
- **D. Kratsch, J. Lehel, and H. Müller** (1996), *"Toughness, hamiltonicity and split graphs"* (`https://doi.org/10.1016/0012-365X(95)00190-8`, *Discrete Math.* 150, 231–245, `Zbl 0855.05079`) — zbMATH review consulted (full text unread). 3/2-tough split graphs are Hamiltonian.
- **E. R. Scheinerman and D. H. Ullman** (1997), *Fractional Graph Theory* (Wiley, New York) — Secondary citation via Wang (2026) (full text unread). Fractional Hamilton cycles and fractional toughness.
- **G. Chen, M. S. Jacobson, A. E. Kézdy, and J. Lehel** (1998), *"Tough enough chordal graphs are Hamiltonian"* (*Networks* 31, 29–38) — Secondary citation (full text unread). 18-tough chordal graphs are Hamiltonian.
- **I.-J. Lin, T. A. McKee, and D. B. West** (1998), *"The leafage of a chordal graph"* (`https://doi.org/10.7151/dmgt.1061`, *Discuss. Math. Graph Theory* 18, 23–48) — Abstract consulted (full text unread). Definition of leafage.
- **T. Böhme, J. Harant, and M. Tkáč** (1999), *"More than one tough chordal planar graphs are Hamiltonian"* (*J. Graph Theory* 32, 405–410, `Zbl 0939.05056`) — zbMATH review consulted (full text unread). >1-tough chordal planar graphs are Hamiltonian.
- **F. Göring** (2000), *"Short proof of Menger's theorem"* (*Discrete Math.* 219, 295–296) — Secondary reference (full text unread). Inductive proof strategy for Menger's vertex theorem independently formalized in `SmallOrderCensus.lean`.
- **H. Broersma, J. Fiala, P. A. Golovach, T. Kaiser, D. Paulusma, and A. Proskurowski** (2013), *"Linear-time algorithms for scattering number and Hamilton-connectivity of interval graphs"* (`https://arxiv.org/abs/1301.5953`) — Abstract, Section 1, and Theorem 3 statement read (proofs unread). Scattering-number characterization of Hamilton-connected interval graphs.
- **B. D. McKay and A. Piperno** (2014), *"Practical graph isomorphism, II"* (`https://doi.org/10.1016/j.jsc.2013.09.003`, *J. Symbolic Comput.* 60, 94–112) — Secondary reference (full text unread). Reference for `nauty`/`geng` used in the externally reported small-order census.
- **T. Kemp** (2020), *"Tough nonhamiltonian graphs"* (`https://doi.org/10.5281/zenodo.3974274`, Zenodo record 3974274) — Repository README and file listing read (code and thesis unread). Background code archive enumerating tough non-Hamiltonian graphs.
- **L. Zhang** (2025), *"Is there a chordal graph whose toughness is exactly 3/2 and which is non-Hamiltonian?"* (`https://mathoverflow.net/questions/504792`, MathOverflow question 504792) — Question read directly; answered by `H(2, 4, 1)`.
- **Songling Shan**, *"Non-Hamiltonian 3/2-Tough Plane Triangulations"* (`https://arxiv.org/abs/2609.05414`, arXiv:2609.05414 (2026)) — Background, not formalized in Lean. Abstract read. 3/2-tough non-Hamiltonian plane triangulations whose vertices of degree 3 are far apart. Not chordal, and no minimum order.
- **Hailey Jay Garcia**, *"Classification of strictly resistance nonnegative graphs"* (`https://arxiv.org/abs/2609.23394`, arXiv:2609.23394 (2026)) — Background, not formalized in Lean. Abstract read. Every 1-tough resistance nonnegative graph is resistance positive. No leafage and no Hamiltonicity bound.
- **Songling Shan**, *"Chvátal's Toughness Conjecture for Dense Almost Regular Graphs"* (`https://arxiv.org/abs/2611.12519`, arXiv:2611.12519 (2026)) — Background, not formalized in Lean. Abstract read. Large dense almost regular 4-tough graphs are Hamiltonian. Another graph class.
- **Lilian Markenzon and Christina F. E. M. Waga**, *"Toughness and Hamiltonicity of strictly chordal graphs"* (`https://doi.org/10.1111/itor.12319`, International Transactions in Operational Research 26 (2019), no. 2, 725-731 (online 2016)) — Background, not formalized in Lean. Abstract read. Every 1-tough strictly chordal graph on at least three vertices is Hamiltonian. A subclass of chordal graphs other than those of bounded leafage.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
