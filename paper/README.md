# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/cert/census.py` | Census of non-Hamiltonian graphs by toughness, orders 3 to 11. | Sections 4, 7 | not run for this page |
| `paper/cert/nonham.c` | See the comment at its top; it also names files that are not here | Sections 4, 7 | not run for this page; used by `cert/census.py` |
| `paper/compute.py` | Hermetic exact verification and number generation for `chvatal-toughness` (Draft 4). | Sections 1, 3, 4, 7 | 6 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| For n = 3, ..., 11 the largest toughness of a non-Hamiltonian graph of order n is 1/2, 1/2, 2/3, 2/3, 1, 1, 1, 4/3, 1. The Petersen graph is the only non-Hamiltonian graph of order between 3 and 11 with toughness greater than 1 | by the program, not in Lean | `paper/cert/census.py`, not run for this page; `cert/census.out` is what it printed in an earlier run |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
They need Python 3 and no other package.
The programs in C need a C compiler.

These files belong to the edition 2026-12-26-v8 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `29a9fe217d1efd5da2dbef51833550994521cab1529a24ab917436cf6f5494f5`; of this copy: `34c27997536ca8009a31c375bf8cebf85b6cd6db1b2e03904eb994d1a2c799f1`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `76c73ebd731f7757a164105477d08984da8833b1e2d2d8172544307db62d6754`; of this copy: `8c2abd2836d908236383de9d6a0f26be52b5cdcd2903b242170b5b6c3ded9d8f`.
