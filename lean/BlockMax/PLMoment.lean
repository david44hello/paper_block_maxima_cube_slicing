-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import BlockMax.Support.CubeLocal.Brunn.PDEFoundation.FunctionalInequalities.PrekopaLeindler.Induction

/-!
# Midpoint Prékopa–Leindler and exponential moments on a compact convex set

The functions need only be continuous on the set of integration. We extend the
three densities by zero before applying Prékopa–Leindler in the ambient space.
-/

@[expose] public section

noncomputable section

namespace BlockMax.PLMoment

open MeasureTheory
open scoped ENNReal

variable {k : ℕ} {K : Set (Fin k → ℝ)} {p g A : (Fin k → ℝ) → ℝ}

private theorem half_le_iff (a b c : ℝ≥0∞) :
    a ^ (1 / 2 : ℝ) * b ^ (1 - 1 / 2 : ℝ) ≤ c ↔ a * b ≤ c ^ 2 := by
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    ← ENNReal.mul_rpow_of_nonneg a b (show (0 : ℝ) ≤ 1 / 2 by norm_num),
    ← ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num),
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_two]

private theorem ofReal_mul_le_sq_iff {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ENNReal.ofReal a * ENNReal.ofReal b ≤ (ENNReal.ofReal c) ^ 2 ↔ a * b ≤ c ^ 2 := by
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_pow hc, ENNReal.ofReal_le_ofReal_iff (sq_nonneg c)]

private theorem half_mem (hconv : Convex ℝ K) {x y : Fin k → ℝ} (hx : x ∈ K) (hy : y ∈ K) :
    (1 / 2 : ℝ) • (x + y) ∈ K := by
  rw [smul_add]
  exact hconv hx hy (by norm_num) (by norm_num) (by norm_num)

/-- Midpoint Prékopa–Leindler for nonnegative continuous functions on compact convex `K`.
The hypothesis bounds the product at the endpoints by the square at their midpoint. -/
theorem prekopaLeindler_midpoint (hconv : Convex ℝ K) (hK : IsCompact K)
    {f g h : (Fin k → ℝ) → ℝ} (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hh : ContinuousOn h K) (hf₀ : ∀ x ∈ K, 0 ≤ f x) (hg₀ : ∀ x ∈ K, 0 ≤ g x)
    (hh₀ : ∀ x ∈ K, 0 ≤ h x)
    (hmid : ∀ x ∈ K, ∀ y ∈ K, f x * g y ≤ h ((1 / 2 : ℝ) • (x + y)) ^ 2) :
    (∫ x in K, f x) * (∫ x in K, g x) ≤ (∫ x in K, h x) ^ 2 := by
  let F (v : (Fin k → ℝ) → ℝ) := K.indicator (fun x => ENNReal.ofReal (v x))
  have meas {v : (Fin k → ℝ) → ℝ} (hv : ContinuousOn v K) : Measurable (F v) := by
    classical
    unfold F
    rw [← Set.piecewise_eq_indicator]
    exact (ENNReal.continuous_ofReal.comp_continuousOn hv).measurable_piecewise
      continuousOn_const hK.measurableSet
  have mass {v : (Fin k → ℝ) → ℝ} (hv : ContinuousOn v K) (hv₀ : ∀ x ∈ K, 0 ≤ v x) :
      (∫⁻ x, F v x) = ENNReal.ofReal (∫ x in K, v x) := by
    unfold F
    rw [lintegral_indicator hK.measurableSet]
    exact (ofReal_integral_eq_lintegral_ofReal (hv.integrableOn_compact hK)
      (ae_restrict_of_forall_mem hK.measurableSet hv₀)).symm
  have bound := PDE.PrekopaLeindlerProof.ennreal_vec k (l := 1 / 2)
    (by norm_num) (by norm_num) (meas hf) (meas hg) (meas hh) (by
      intro x y
      rw [half_le_iff, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← smul_add]
      by_cases hx : x ∈ K
      · by_cases hy : y ∈ K
        · have hz := half_mem hconv hx hy
          simp only [F, Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hz]
          exact (ofReal_mul_le_sq_iff (hf₀ x hx) (hh₀ _ hz)).2 (hmid x hx y hy)
        · simp [F, hy]
      · simp [F, hx])
  rw [half_le_iff, mass hf hf₀, mass hg hg₀, mass hh hh₀] at bound
  exact (ofReal_mul_le_sq_iff (setIntegral_nonneg hK.measurableSet hf₀)
    (setIntegral_nonneg hK.measurableSet hh₀)).1 bound

/-- Integration against a nonnegative density continuous on measurable `K`, for any real `f`. -/
theorem integral_withDensity (hK : MeasurableSet K) (hp : ContinuousOn p K)
    (hp₀ : ∀ x ∈ K, 0 ≤ p x) (f : (Fin k → ℝ) → ℝ) :
    (∫ x, f x ∂(volume.restrict K).withDensity (fun x => ENNReal.ofReal (p x))) =
      ∫ x in K, p x * f x := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ (hp.aemeasurable hK).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun hK
  intro x hx
  simp only [ENNReal.toReal_ofReal (hp₀ x hx), smul_eq_mul]

/-- Continuous functions on compact `K` are integrable for a continuous nonnegative density. -/
theorem integrable_withDensity (hK : IsCompact K) (hp : ContinuousOn p K)
    (hp₀ : ∀ x ∈ K, 0 ≤ p x) {f : (Fin k → ℝ) → ℝ} (hf : ContinuousOn f K) :
    Integrable f ((volume.restrict K).withDensity (fun x => ENNReal.ofReal (p x))) := by
  rw [integrable_withDensity_iff_integrable_smul₀' (hp.aemeasurable hK.measurableSet).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine ((hp.mul hf).integrableOn_compact hK).congr ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  simp only [Pi.mul_apply, ENNReal.toReal_ofReal (hp₀ x hx), smul_eq_mul]

/-- A continuous nonnegative density of unit integral on compact `K` defines a probability. -/
theorem isProbabilityMeasure_withDensity (hK : IsCompact K) (hp : ContinuousOn p K)
    (hp₀ : ∀ x ∈ K, 0 ≤ p x) (hmass : (∫ x in K, p x) = 1) :
    IsProbabilityMeasure ((volume.restrict K).withDensity (fun x => ENNReal.ofReal (p x))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hp.integrableOn_compact hK)
      (ae_restrict_of_forall_mem hK.measurableSet hp₀), hmass, ENNReal.ofReal_one]

/-- A positive continuous density on compact convex `K` satisfying the logarithmic
midpoint bound controls the two opposite exponential moments. Unit mass is unnecessary. -/
theorem exp_moment_mul_le (hconv : Convex ℝ K) (hK : IsCompact K)
    (hp : ContinuousOn p K) (hg : ContinuousOn g K) (hA : ContinuousOn A K)
    (hp₀ : ∀ x ∈ K, 0 < p x) {u δ : ℝ}
    (hmid : ∀ x ∈ K, ∀ y ∈ K,
      let z := (1 / 2 : ℝ) • (x + y)
      Real.log (p x) + Real.log (p y) + u * (g x - g y) ≤
        2 * Real.log (p z) + u ^ 2 * (A z + δ)) :
    let μ := (volume.restrict K).withDensity (fun x => ENNReal.ofReal (p x))
    (∫ x, Real.exp (u * g x) ∂μ) * (∫ x, Real.exp (-u * g x) ∂μ) ≤
      (∫ x, Real.exp (u ^ 2 * (A x + δ) / 2) ∂μ) ^ 2 := by
  have hnn : ∀ x ∈ K, 0 ≤ p x := fun x hx => (hp₀ x hx).le
  simp only [integral_withDensity hK.measurableSet hp hnn]
  refine prekopaLeindler_midpoint hconv hK
    (hp.mul (continuousOn_const.mul hg).rexp)
    (hp.mul (continuousOn_const.mul hg).rexp)
    (hp.mul ((continuousOn_const.mul (hA.add continuousOn_const)).div_const 2).rexp)
    (fun x hx => mul_nonneg (hnn x hx) (Real.exp_pos _).le)
    (fun x hx => mul_nonneg (hnn x hx) (Real.exp_pos _).le)
    (fun x hx => mul_nonneg (hnn x hx) (Real.exp_pos _).le) ?_
  intro x hx y hy
  let z := (1 / 2 : ℝ) • (x + y)
  have hz : z ∈ K := half_mem hconv hx hy
  calc
    p x * Real.exp (u * g x) * (p y * Real.exp (-u * g y)) =
        Real.exp (Real.log (p x) + Real.log (p y) + u * (g x - g y)) := by
      rw [show Real.log (p x) + Real.log (p y) + u * (g x - g y) =
        (Real.log (p x) + u * g x) + (Real.log (p y) + -u * g y) by ring,
        Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (hp₀ x hx), Real.exp_log (hp₀ y hy)]
    _ ≤ Real.exp (2 * Real.log (p z) + u ^ 2 * (A z + δ)) :=
      Real.exp_le_exp.mpr (hmid x hx y hy)
    _ = (p z * Real.exp (u ^ 2 * (A z + δ) / 2)) ^ 2 := by
      rw [show 2 * Real.log (p z) + u ^ 2 * (A z + δ) =
        2 * (Real.log (p z) + u ^ 2 * (A z + δ) / 2) by ring,
        two_mul, Real.exp_add, Real.exp_add, Real.exp_log (hp₀ z hz), ← sq]

variable {mass : ℝ}

/-- Integration against `p / mass` on measurable `K` for continuous nonnegative `p`
and a positive normalizing constant. -/
theorem integral_normalized (hK : MeasurableSet K) (hp : ContinuousOn p K)
    (hp₀ : ∀ x ∈ K, 0 ≤ p x) (hm : 0 < mass) (f : (Fin k → ℝ) → ℝ) :
    (∫ x, f x ∂(volume.restrict K).withDensity (fun x => ENNReal.ofReal (p x / mass))) =
      (∫ x in K, p x * f x) / mass := by
  rw [integral_withDensity hK (hp.div_const mass) (fun x hx => div_nonneg (hp₀ x hx) hm.le),
    ← integral_div]
  simp only [div_mul_eq_mul_div]

/-- Normalizing a continuous nonnegative density of positive mass on compact `K`
gives a probability measure. -/
theorem isProbabilityMeasure_normalized (hK : IsCompact K) (hp : ContinuousOn p K)
    (hp₀ : ∀ x ∈ K, 0 ≤ p x) (hm : 0 < mass) (hmass : (∫ x in K, p x) = mass) :
    IsProbabilityMeasure ((volume.restrict K).withDensity
      (fun x => ENNReal.ofReal (p x / mass))) := by
  apply isProbabilityMeasure_withDensity hK (hp.div_const mass)
    (fun x hx => div_nonneg (hp₀ x hx) hm.le)
  rw [integral_div, hmass, div_self hm.ne']

/-- For positive continuous `p` on compact convex `K`, the midpoint bound for `log p`
suffices for the moments under `p / mass` for every positive `mass`. -/
theorem exp_moment_mul_le_normalized (hconv : Convex ℝ K) (hK : IsCompact K)
    (hp : ContinuousOn p K) (hg : ContinuousOn g K) (hA : ContinuousOn A K)
    (hp₀ : ∀ x ∈ K, 0 < p x) (hm : 0 < mass) {u δ : ℝ}
    (hmid : ∀ x ∈ K, ∀ y ∈ K,
      let z := (1 / 2 : ℝ) • (x + y)
      Real.log (p x) + Real.log (p y) + u * (g x - g y) ≤
        2 * Real.log (p z) + u ^ 2 * (A z + δ)) :
    let μ := (volume.restrict K).withDensity (fun x => ENNReal.ofReal (p x / mass))
    (∫ x, Real.exp (u * g x) ∂μ) * (∫ x, Real.exp (-u * g x) ∂μ) ≤
      (∫ x, Real.exp (u ^ 2 * (A x + δ) / 2) ∂μ) ^ 2 := by
  refine exp_moment_mul_le hconv hK (hp.div_const mass) hg hA
    (fun x hx => div_pos (hp₀ x hx) hm) ?_
  intro x hx y hy
  have hz := half_mem hconv hx hy
  dsimp only
  rw [Real.log_div (hp₀ x hx).ne' hm.ne', Real.log_div (hp₀ y hy).ne' hm.ne',
    Real.log_div (hp₀ _ hz).ne' hm.ne']
  linarith only [hmid x hx y hy]

end BlockMax.PLMoment
