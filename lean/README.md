<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked the proofs. Comparator checked the Lean statements.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed. The seven targets cover the five numbered results, the isotropic bound and the sharpness example.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean checked the seven proofs. | Passed |
| nanoda | An independent proof checker verified the exported proofs. | Passed |
| Comparator | The seven theorems match the Lean statements in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_block_maxima_cube_slicing/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Products of Cubes Uniquely Maximize the Isotropic Constant Among Convex Bodies Determined by Sup Norms of Sufficiently Large Coordinate Blocks

The paper is by Dave Goel. The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_block_maxima_cube_slicing). The [reading guide](WHAT_TO_READ.md) explains the proof and the [claim map](CLAIM_MAP.tsv) gives the corresponding declarations.

The radius of a nonempty block is its largest absolute coordinate. At a point in the body, fix the other blocks. The greatest possible radius of the remaining block is its permitted radius. The size thresholds in Theorems 2.1 and 5.1 are absolute and existential. The thresholds in Sections 3 and 4 can depend on the fixed parameters in each statement. The case of single-coordinate blocks and the general symmetric cube conjecture remain open.

Throughout, the number of blocks is positive and the radius constraints form a compact convex down-set of nonnegative radii with nonempty interior. In Lemma 3.1, Theorem 4.1 and Corollary 4.2 the blocks have equal size, and the product of the radii is maximized at the all-ones vector. In the other two theorems the block sizes can differ.

## Quantities in the comparisons

Use natural logarithms. Let X and Y be independent uniform points in the n-dimensional body K. Write Σ for the covariance of X, s for their midpoint and T(s) for the set of t with both s + t and s − t in K. Write C(s) for the covariance of a uniform point in T(s). The expectations below use the law of s.

| Name | Definition in this paper |
| --- | --- |
| Deficit G(K) | 2 log volume(K) − n log 12 − log det Σ |
| Entropy gain | 2 h(s) − n − log det(3Σ), where h is differential entropy |
| Covariance gain | n − log det Σ + E[log det C(s)] |
| Combined gain | 2 G(K) − E[G(T(s))], the sum of the entropy and covariance gains |

In block i of size mᵢ let vᵢ be the variance of the permitted radius divided by the square of its mean. Above their respective absolute block-size thresholds, Theorems 2.1 and 5.1 give weighted bounds. Theorem 2.1 bounds G(K) below by a positive absolute constant times the sum of mᵢ log(mᵢ) vᵢ. Theorem 5.1 bounds each of the entropy and combined gains below by a positive absolute constant times the sum of mᵢ log(log(mᵢ)) vᵢ.

In Theorem 4.1, d is the common size and Γ is the covariance matrix of the vector of block radii. The entropy and covariance gains each differ from log det(I + d log(d) Γ) by a bounded amount depending only on block count. For the fixed polytope of Corollary 4.2, D is the dimension of the face where the radii sum to the block count. The leading terms for the deficit, entropy gain, covariance gain and combined gain are respectively D log d, D log log d, D log log d and 2D log log d, with additive errors bounded in terms of the polytope.

## Results

| Result | Proof status |
| --- | --- |
| Theorem 2.1 | **Proved.** Above an absolute size threshold, the logarithmic deficit has a uniform weighted lower bound and vanishes exactly on products of cubes. |
| Lemma 3.1 | **Proved.** At fixed positive block count under this normalization, each positive tolerance gives a common exceptional set for all sufficiently large equal sizes. An observation is exceptional when some actual or permitted radius differs from one by more than L times the largest directional standard deviation of the radius vector. L depends only on the block count and tolerance. The exceptional second moment of each mean-centered permitted width is at most the tolerance times the largest permitted-width variance. |
| Theorem 4.1 | **Proved.** For each fixed positive block count and all sufficiently large equal sizes, both additive bounds hold uniformly under the stated normalization. Each gain is positive off boxes and zero on boxes. |
| Corollary 4.2 | **Proved.** The four estimates hold for sufficiently large equal sizes for each fixed normalized polytope, including a zero-dimensional exposed face. |
| Theorem 5.1 | **Proved.** For any positive number of sufficiently large blocks of possibly unequal sizes, both gains satisfy the lower bound. They are strictly positive off boxes and vanish on boxes. |
| Sharpness after Theorem 5.1 | **Proved.** For two equal blocks of size d, cap each radius at 1 + δ and their sum at 2, with fixed 0 < δ < 1/8. For sufficiently large d, both normalized width variances have order 1/d. The entropy and combined gains differ from log log d and twice log log d by bounded amounts. The threshold and constants may depend on δ. |

For any positive number of blocks above the absolute size threshold, the isotropic constant is at most 1/√12, with equality precisely for products of cubes. The seven results in the claim map require no cited input, numerical check or additional proof hypothesis. Intermediate lemmas in `Reductions.lean` explain how estimates imply the final conclusions.

## How to verify

Install Lean through Elan and run `lake build` from this directory. The project pins Lean 4.37.1 and Mathlib 4.37.1. To build the solution, inspect the axiom reports and run Lake Comparator, use

```sh
./scripts/check.sh
```

A successful run prints the seven axiom reports and ends with `Your solution is okay!` from Lake Comparator.

`RegistryChallenge.lean` independently states the seven targets. Its seven open proof bodies are intentional. `RegistrySolution.lean` imports the actual proofs, which have no open proof bodies. The axiom report checks for dependencies beyond Lean’s three standard axioms.

## Credits and terms

See [third-party sources](THIRD_PARTY.md) and the repository license. The adapted Prékopa–Leindler sources retain their Apache-2.0 terms.

Copyright (C) Dave Goel 2026–now. All rights reserved. See NOTICE for the separate terms of the adapted files.
