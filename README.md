# Toughness and Hamilton Cycles in Chordal Graphs of Bounded Leafage, in Two-Port Graphs, and in Graphs of Order at Most 11 (Lean 4)

Pure-kernel Lean 4.35 + Mathlib formalization of the companion preprint by **Tyler B. Hughes**:

- **Result page, preprint PDF, verification archive & interactive proof blueprint:** https://mathdiscoveries.org/results/chvatal-toughness

## Scope and Coverage

- **7 of 8 main results** and **17 of 18 total paper claims** are proved in pure-kernel Lean 4 (`285` axiom-audited public declarations in `ChvatalToughness/VerifyDraft2.lean` across `12` closure modules, `0 sorry`, `0 native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only), with **42 compared theorems** in `Challenge.lean` / `Solution.lean` (`comparator.json`).
- **Explicit external hypothesis on Theorems 2 and 3 (`paper_leafage`, `paper_trace`):** parameterized solely by the atomic propositional hypothesis `HuangTheorem1_1` quoting Theorem 1.1 of Huang (arXiv:2608.10193v2); all chordal, reduced tree-representation, base-tree, discharging, Hall-to-cut, and toughness glue is proved inside Lean.
- **Partial Lean coverage on Theorem 8 (`paper_small_order_census_maxlean`):** proves exact maximum non-Hamiltonian toughness `tau^NH(n)` for `3 <= n <= 9`, constructs exact witnesses for all `3 <= n <= 11` (including the Petersen graph at `4/3` and an infinite `tau = 1` family for all `n >= 7`), and proves the 3-connected / minimum-degree `>= 3` structural reduction for `n = 10, 11`. The exhaustive `n = 10` (11.7M graphs) and `n = 11` (577M graphs) upper bounds remain external `nauty`/`geng` certificates documented in the companion preprint.

## Build and Verify

```sh
lake build ChvatalToughness Challenge Solution
```

## Prior Work and Antecedents

- **V. Chvátal**, *"Tough graphs and Hamiltonian circuits"* (`https://doi.org/10.1016/0012-365X(73)90138-6`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Toughness, the conjecture, and the split graphs Sp_l (Sec. 1).
- **X. Huang**, *"A Necessary and Sufficient Hall Condition for Hypergraphs"* (`https://arxiv.org/abs/2608.10193`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Theorem 1.1 (Hall theorem for tree-structured systems) and Lemma 3.3 are used in the proofs of the...

## Provenance and Review Status

AI research agents built and directed by **Tyler B. Hughes** generated and checked this work. **No human mathematician has yet refereed the proof.**

## License

Apache-2.0 (see [LICENSE](LICENSE)).
