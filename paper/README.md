# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/cert/census.py` | Census of non-Hamiltonian graphs by toughness, orders 3 to 11. | Sections 4, 7 | not run for this page |
| `paper/cert/nonham.c` | See the comment at its top; it also names files that are not here | Sections 4, 7 | not run for this page; used by `cert/census.py` |
| `paper/compute.py` | Hermetic exact verification and number generation for the chvatal-toughness paper. | Sections 1, 3, 4, 7 | 6 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| For n = 3, ..., 11 the largest toughness of a non-Hamiltonian graph of order n is 1/2, 1/2, 2/3, 2/3, 1, 1, 1, 4/3, 1. The Petersen graph is the only non-Hamiltonian graph of order between 3 and 11 with toughness greater than 1 | The full claim relies on a certificate. Partial Lean result: `ChvatalToughness.paper_small_order_census_maxlean`. Partial pure-kernel Lean 4 (paper_small_order_census_maxlean proves exact tau^NH(n) for 3 <= n <= 9, all witnesses for 3 <= n <= 11, the uniform tau = 1 family for all n >= 7, and the 3-connected / min-degree >= 3 structural reduction for n = 10, 11) combined with exhaustive geng generation (nauty 2.8.9, cert/census.py) for the irreducible external-compute-scale n = 10 (11.7M) and n = 11 (577M) upper bounds | `paper/cert/census.py`, not run for this page; `cert/census.out` is what it printed in an earlier run (census of non-Hamiltonian graphs, n <= 11) |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
They need Python 3 and no other package.
The programs in C need a C compiler.

These files belong to the edition 2026-12-28-v9 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `29a9fe217d1efd5da2dbef51833550994521cab1529a24ab917436cf6f5494f5`; of this copy: `34c27997536ca8009a31c375bf8cebf85b6cd6db1b2e03904eb994d1a2c799f1`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `9890ea678fd46540f075bf17e0968f5faa76bfaef955c05b8e07313f995d4a69`; of this copy: `2e92f432220d3bf7c6767345f5369b74b56b7fbde81c034c8fee0f1e190144f7`.
