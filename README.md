# Products of Cubes Uniquely Maximize the Isotropic Constant Among Convex Bodies Determined by Sup Norms of Sufficiently Large Coordinate Blocks

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/SCVVS.RKKZW  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25696097  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25696096

## Abstract

We prove the sharp symmetric slicing bound for convex bodies defined by arbitrary convex, coordinatewise downward closed constraints on the maximum absolute coordinates of disjoint blocks. Each block must have at least an absolute constant number of coordinates. Their sizes may differ, and their number is unrestricted. The isotropic constant is at most $1/\sqrt{12}$, with equality precisely for products of cubes in the blocks. A quantitative gain follows from noisy observations of the block radii. For arbitrary numbers of sufficiently large blocks we also prove that the expected logarithmic deficit of the intersection of opposite translates by a random midpoint is at most twice the original deficit. Both the gap here and twice the entropy excess of the normalized sum over its cube value are bounded below by a weighted sum of variances of the permitted radii (each normalized to mean one) with a double logarithmic factor of sharp order. For a fixed number of sufficiently large equal blocks, after normalizing the constraint set so that the product of radii is maximized at the all-ones vector, we estimate separately the entropy of the normalized sum and the expected log-determinant of the conditional covariance of the difference up to an additive error depending only on the number of blocks, using the covariance of the block radii. Neither the single-coordinate unconditional case nor the general symmetric cube conjecture is settled.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_block_maxima_cube_slicing/tree/main/lean

All 7 compared statements are proved unconditionally in Lean 4 from Lean's three standard axioms alone, verified with `lake comparator` and `nanoda 0.4.32` (see [`lean/README.md`](lean/README.md) for the exact scope and build instructions).

## Contents

- `paper/block_maxima_cube_slicing_v1.pdf`: the paper (v1, 17 pages).
- `paper/block_maxima_cube_slicing_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization of the paper's theorems ([proof overview](lean/README.md)).
- `NOTICE` and `licenses/`: third-party sources and license notices for adapted Lean modules.
- `LICENSE`: repository license terms (All rights reserved for the new proof and documentation; third-party files retain their original licenses).
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`) and new Lean proof files (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. Third-party adapted files retain their original licenses; see [`NOTICE`](NOTICE), [`lean/THIRD_PARTY.md`](lean/THIRD_PARTY.md), and `licenses/`.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 19:50:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981884** (`2026-12-27 20:10:22 UTC`)
- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](timestamps/v1-lean/SHA256SUMS.txt) (220 files in `lean/`) | RFC 3161 (DigiCert): `2026-12-28 05:59:38 UTC` (verified) | Bitcoin (OpenTimestamps): submitted (calendar confirmation pending)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
