# Guide to the proof
Version 1

The [claim map](CLAIM_MAP.tsv) lists the five numbered results in version 1, the isotropic form of the nonnegative deficit bound and the example proving sharpness. Each proof uses only Lean’s three standard axioms.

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

## Objects and examples

For sharpness, take two equal blocks and a fixed excess δ between zero and 1/8. The following estimates apply for sufficiently large sizes, with constants and threshold allowed to depend on δ. Bound both radii by 1 + δ and their sum by 2. `Truncation.lean` represents the region as the convex hull of five points and shows that the exposed face has dimension one. `SharpMoments.lean` bounds the variance from below by comparing a high-density point on the face to the all-ones point and uses the mean square difference between the permitted and actual radii. `SharpOrder.lean` proves that the two means tend to one, both raw and normalized variances have order 1/d and the entropy and combined gains differ from log log d and twice log log d by bounded amounts. Thus the sum of d times each of the two normalized variances stays between positive constants.

Start with `Definitions.lean` for the body, permitted radii, uniform law, real covariance matrix, midpoint density and intersection gap. This file also records the original quantifier order. In Sections 2 and 5 the permitted radii are divided by their own means. Sections 3 and 4 assume that the product is maximized at the all-ones point. The uniformity in the block count in Sections 2 and 5 is stronger than the fixed-count statements of Sections 3 and 4.

`MidpointLaw.lean` proves almost sure positivity of the slice volume and of the slice covariance determinant. The theorems `integrable_midDensity_mul_log_det_cov_slice` and `integrable_midDensity_mul_gap_of_compact` there prove integrability for compact bodies of positive volume. Values on null slices do not change the integrals. Permitted widths are positive almost surely on the body. `Gamma.lean` proves positivity of the maximal directional variance in positive dimension.

`Boxes.lean` proves equality on every product of cubes and characterizes the vanishing of the weighted variance for positive sizes and positive weights. The normalized radius simplex gives positive weighted variance with at least two blocks, positive block sizes and positive weights. `RadialLaw.lean`, `Independent.lean` and `ConditionalCube.lean` compute the radial density, the conditional maximum law, and the full uniform covariance matrix. `MidpointLaw.lean` proves the midpoint pushforward, integrability, and decomposition of the gap.

## Proofs

The statement below each library comment gives the precise hypotheses. Short descriptions of intermediate steps may omit some of those hypotheses. The comparison file and claim map identify the seven final results.

`Reductions.lean` records conditional deductions used to organize the proof. For instance, `BlockMax.direct` takes the weighted-tail, variance and observation estimates as premises. The final target `BlockMax.sharp_cube` uses their proofs. The argument for polytopes works directly with the determinant and does not require the alternative spectral hypotheses in `BlockMax.polytope`. The claim map lists all seven comparison targets.

In Section 2, `Variance.lean` proves the variance estimate for power-exponential densities with strictly positive powers, finite second moment and energy for measurable tests smooth on the open positive orthant. `Bayes.lean` identifies the conditional density after completed batches for positive block sizes. `SmoothExp.lean` proves smoothness of the projection of a bounded measurable test at positive scales. `Projected.lean` and `RealBatch.lean` bound the conditional variance and show retention for the normalized permitted width in the scheduled batches. `TailProof.lean` supplies the weighted tail estimate. `Translate.lean` extends interval comparisons to Borel sets. `WeightedShift.lean` applies this result to the lower tail. This avoids differentiating a survival function at atoms. `DTC.lean` proves the information budget by comparing the distribution on the body with the uniform distribution on an enclosing box. The proof tracks the conditional probability that the point lies in the body. Each observation decreases the remaining budget by at least twice the expected conditional variance of the exceedance forecast given the past. `BlockMax.sharp_cube` combines these bounds. `Isotropic.lean` converts the logarithmic deficit to the isotropic constant with equality exactly on boxes.

For Lemma 3.1, `Leverage.lean` gives the two elementary bounds, and `RelativeProof.lean` uses translation for the lower tail and `Survival.lean` for the upper tail. It invokes `Common.lean` with the fourth-moment bound.

In Section 4, `Normalizer.lean` bounds the normalization error uniformly over all admissible product-normalized constraints at fixed block count. `EntropyUpper.lean` proves the entropy upper estimate with a continuous Gaussian mixture of triangular reference densities. `EntropyLower.lean` proves the lower estimate by testing the original midpoint against a predictor of the sum of radii. `Spanner.lean`, `PriorDensity.lean` and `KernelMass.lean` bound the mass of a translated Gaussian test using a basis of maximum determinant in a level set. `FaceDensity.lean` and `FaceEntropy.lean` compute the conditional density and bound its entropy from below when the two maximizing indices differ in every block. `BlockEstimator.lean` estimates the average of the two permitted widths and `AverageError.lean` applies the estimate to the actual experiment. `EntropyComplete.lean` combines both bounds with the strict entropy sign from Theorem 5.1.

`ShiftEstimate.lean` estimates half the difference of the permitted widths from the half-difference coordinates. The midpoint determines the signed coefficients. `PairBlock.lean` and `PairAverage.lean` resample the two blocks and average the errors. `ShiftProof.lean` gives the lower estimate for the mean log determinant in `BlockMax.ShiftEstimate.pivot_lower`. It combines the observation bound in `SliceLower.lean` with the information estimate in `JointLower.lean`.

`LeaveOne.lean` estimates a radius using all but one coordinate in a block. `IntervalResidual.lean` computes the second moment on each interval and `UpperPenalty.lean` controls its contribution to the upper bound. `UpperMatrix.lean` and `UpperAverage.lean` apply the determinant tangent and the quadratic bound to the covariance matrix of the midpoint slice. `PivotComplete.lean` proves the two-sided pivot approximation and completes Corollary 4.2.

`PivotGain.lean` bounds the surplus over the mean log lengths from below by a squared relative prediction error clipped at one. The predictor is a conditional root mean square. `CentralWidth.lean` retains at least half the mass at bounded signal and controls the discarded variance. `FaceAffinity.lean` and `ProductAffinity.lean` compare conditional densities with the same face labels. `FaceComparison.lean` varies one draw while fixing the second, and `WidthSeparation.lean` integrates the prediction errors. `LabelAverage.lean` counts the free positions. `SmallComplete.lean` proves the strict covariance sign and combines all parts of Theorem 4.1.

`FaceOuter.lean` gives the volume estimate. `PolyEstimate.lean` proves the gap asymptotics and reduces the other conclusions of Corollary 4.2 to the general midpoint estimates. The proof chooses a basis of feasible directions adapted to the exposed face. In those coordinates, `FaceLower.lean` and `FaceWeight.lean` bound a high-density rectangle from inside and squared displacements from outside. `FaceCov.lean` controls the covariance in the basis and its dual. `AdaptedDet.lean` applies these bounds to the determinant directly.

In Section 5, `Symbols.lean` defines the symbol experiment, with an explicit cubic power of a truncated quadratic. `SmoothChannel.lean` proves that this bump is twice continuously differentiable. `Channel.lean` proves that it is positive precisely between one and two. `TailProof.lean` discharges the logarithmic cost. `ActualPivots.lean` proves the covariance lower bound by applying the deterministic pivot inequality in each midpoint slice. `ChainProof.lean` proves the information budget from the joint midpoint law and the finite channel. `Observation.lean` deduces the gain for each coordinate from a lower bound on prediction error. `SignalLoss.lean` and `SymbolScale.lean` control the losses outside the central interval and in the affine approximation. `PrefixLaw.lean` decomposes prediction loss into integrals over the two radius vectors, signed cube faces and finite symbol patterns. `Fisher.lean` estimates the derivatives of the symbol probabilities for ordinary and exceptional positions. `ChannelEnergy.lean` bounds the derivative of the forecast with the faces held fixed. `PredictionRisk.lean` applies the prior variance estimate. `Residual.lean` averages over the faces and proves the required prediction bound and `BlockMax.midpoint_gain`.

## What the checks cover

Lean 4.37.1 checks the proof terms against their types. The axiom reports cover all seven results. Lake Comparator checks the seven solution declarations against the separate declarations in `RegistryChallenge.lean`. A comparison against Lean statements leaves the reader to check the correspondence with the paper.

The bundled nanoda 0.4.31 and the standalone nanoda 0.4.32 each checked the same export of the seven solution theorems and their dependencies. These are two versions of one independent checker. The seven open proof bodies in the challenge file are comparison targets. They do not enter the solution.
