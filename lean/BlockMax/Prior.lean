-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Variance
public import BlockMax.Independent
public import BlockMax.RadialLaw
public import BlockMax.Budget
public import BlockMax.LogWidth

/-! # Radius and width moments before any observations

Version 1.00. The prior is the distribution of the radii under uniform volume.
-/

@[expose] public section
noncomputable section
namespace BlockMax.Prior

open MeasureTheory ProbabilityTheory Filter Set
open BlockMax.Cutoff BlockMax.Tilt BlockMax.SecantTaylor BlockMax.Independent

variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

/-- With no observations the posterior density is the radial product of powers. -/
lemma weight_zero (m : Fin k → ℕ) :
    posteriorWeight m 0 0 = RadialLaw.weight m := by
  funext x
  simp [posteriorWeight, RadialLaw.weight]

/-- On an admissible body with positive block sizes the uniform radii have the prior law. -/
theorem map_radius_prior (hP : Admissible P) (hm : ∀ j, 0 < m j) :
    (uniform (body P m)).map radius = law P (posteriorWeight m 0 0) := by
  rw [weight_zero]
  exact RadialLaw.map_radius_uniform_weight hm hP

/-- Apply the prior variance inequality to a square-integrable test whose energy
is its square divided by the block exponent, away from the zero coordinate. -/
private theorem prior_test (hP : Admissible P) (hm : ∀ j, 2 ≤ m j) (i : Fin k)
    {g : Radii k → ℝ} (hg : ContDiffOn ℝ 2 g {x | ∀ j, 0 < x j}) (hgm : Measurable g)
    (h2 : IntegrableOn (fun x => posteriorWeight m 0 0 x * g x ^ 2) P)
    (hE : ∀ x, x i ≠ 0 → energy (power m 0) (D g) x = g x ^ 2 / (m i - 1 : ℝ)) :
    MemLp (fun x => g (radius x)) 2 (uniform (body P m)) ∧
      variance (fun x => g (radius x)) (uniform (body P m)) ≤
        (∫ x, g (radius x) ^ 2 ∂uniform (body P m)) / (m i - 1 : ℝ) := by
  have hm0 : ∀ j, 0 < m j := fun j => lt_of_lt_of_le (by decide : 0 < 2) (hm j)
  have hi : 1 < m i := hm i
  have hmap := map_radius_prior hP hm0
  have hr := (RadialLaw.continuous_radius (m := m)).measurable
  constructor
  · have hp : 0 < mass P (posteriorWeight m 0 0) := by
      rw [weight_zero]
      exact RadialLaw.integral_weight_pos hm0 hP
    have hL := memLp_two_law hP.compact.measurableSet (weight_continuous m 0 0).continuousOn
      (fun x hx => weight_nonneg m 0 0 x (hP.nonneg _ hx)) hp hgm.aemeasurable h2
    rw [← hmap] at hL
    exact hL.comp_of_map hr.aemeasurable
  · have h_int : IntegrableOn (fun x => posteriorWeight m 0 0 x *
        energy (power m 0) (D g) x) P := by
      apply (h2.div_const (m i - 1 : ℝ)).congr
      filter_upwards with x
      by_cases hx : x i = 0
      · have hz : posteriorWeight m 0 0 x = 0 := by
          rw [weight_zero, RadialLaw.weight]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by
            rw [hx, zero_pow (Nat.sub_pos_of_lt hi).ne'])
        simp [hz]
      · simp only [hE x hx, mul_div_assoc]
    have hv := posterior_variance hP hm 0 0 hg hgm h2 h_int
    rw [← hmap, variance_map hgm.aemeasurable hr.aemeasurable,
      integral_map hr.aemeasurable (measurable_energy _ _).aestronglyMeasurable] at hv
    refine hv.trans_eq ?_
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards [ae_radius_pos hP (hm0 i)] with x hx
    exact hE _ hx.ne'

/-- For an admissible body with block sizes at least two the realized radius
is square-integrable and satisfies the coordinate Brascamp–Lieb bound. -/
theorem radius_estimate (hP : Admissible P) (hm : ∀ j, 2 ≤ m j) (i : Fin k) :
    MemLp (fun x => radius x i) 2 (uniform (body P m)) ∧
      variance (fun x => radius x i) (uniform (body P m)) ≤
        (∫ x, radius x i ^ 2 ∂uniform (body P m)) / (m i - 1 : ℝ) := by
  apply prior_test hP hm i (g := fun x => x i) (by fun_prop) (measurable_pi_apply i)
  · exact ((weight_continuous m 0 0).mul ((continuous_apply i).pow 2)).continuousOn
      |>.integrableOn_compact hP.compact
  · intro x _
    have hi : 1 ≤ m i := le_trans (by decide : 1 ≤ 2) (hm i)
    unfold energy D
    rw [Finset.sum_eq_single i]
    · simp [(hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv, power, Nat.cast_sub hi]
    · intro j _ hji
      simp [(hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv, Pi.single_eq_of_ne hji.symm]
    · simp

/-- On an admissible body the relative position of a positive-dimensional
block radius in its allowed interval is square-integrable. -/
lemma fraction_memLp (hP : Admissible P) {i : Fin k} (hi : 0 < m i) :
    MemLp (fraction P i) 2 (uniform (body P m)) := by
  let _ := Independent.uniform_probability hP m
  apply MemLp.of_bound (measurable_fraction hP i).aestronglyMeasurable 1
  filter_upwards [ae_fraction_pos hP hi, ae_fraction_le_one hP m i] with x hx hu
  rwa [Real.norm_of_nonneg hx.le]

/-- The mean of a variable supported in the unit interval with power-law CDF. -/
private lemma mean_of_power_cdf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → ℝ} {a : ℝ} (ha : 0 < a)
    (hT : Measurable T) (hn : 0 ≤ᵐ[μ] T) (hu : ∀ᵐ x ∂μ, T x ≤ 1)
    (hc : ∀ t ∈ Ioc (0 : ℝ) 1, μ.real {x | T x ≤ t} = t ^ a) :
    (∫ x, T x ∂μ) = a / (a + 1) := by
  have hi : Integrable T μ := by
    apply (integrable_const (1 : ℝ)).mono' hT.aestronglyMeasurable
    filter_upwards [hn, hu] with x hx hx'
    rwa [Real.norm_of_nonneg hx]
  rw [hi.integral_eq_integral_meas_lt hn,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from fun _ ht => ht.1) ?_]
  · calc
      _ = ∫ t in Ioc (0 : ℝ) 1, 1 - t ^ a := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        dsimp only
        rw [← hc t ht, ← probReal_compl_eq_one_sub (measurableSet_le hT measurable_const)]
        simp only [compl_ofPred, not_le]
      _ = _ := by
        have ha' : -1 < a := by linarith
        rw [← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_sub intervalIntegrable_const
            (intervalIntegral.intervalIntegrable_rpow' ha'),
          intervalIntegral.integral_const, integral_rpow (Or.inl ha'), Real.one_rpow,
          Real.zero_rpow (by positivity)]
        simp only [sub_zero, smul_eq_mul, mul_one]
        field_simp
        ring
  · intro t ht
    have ht1 : 1 < t := lt_of_not_ge fun h => ht.2 ⟨ht.1, h⟩
    have hz : μ {x | t < T x} = 0 :=
      measure_mono_null (fun _ hx => not_le.mpr (ht1.trans hx)) (ae_iff.mp hu)
    simp [Measure.real, hz]

/-- In a positive-dimensional block of an admissible body, the pth moment
of the fraction is mᵢ/(mᵢ+p) for every positive integer p. -/
theorem moment_fraction (hP : Admissible P) {i : Fin k} (hi : 0 < m i)
    {p : ℕ} (hp : 0 < p) :
    (∫ x, fraction P i x ^ p ∂uniform (body P m)) = m i / (m i + p : ℝ) := by
  let _ := Independent.uniform_probability hP m
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hi' : (0 : ℝ) < m i := by exact_mod_cast hi
  have hn := ae_fraction_pos hP hi
  have hu := ae_fraction_le_one hP m i
  have he : m i / (m i + p : ℝ) = (m i / (p : ℝ)) / (m i / (p : ℝ) + 1) := by
    field_simp
  rw [he]
  apply mean_of_power_cdf (div_pos hi' hp') ((measurable_fraction hP i).pow_const p)
  · exact hn.mono fun _ hx => pow_nonneg hx.le _
  · exact (hn.and hu).mono fun _ hx => pow_le_one₀ hx.1.le hx.2
  · intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht' : t ^ (p : ℝ)⁻¹ ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.rpow_nonneg ht0 _, Real.rpow_le_one ht0 ht.2 (by positivity)⟩
    rw [div_eq_inv_mul, Real.rpow_mul_natCast ht0, ← cdf hP m i _ ht']
    apply measureReal_congr
    filter_upwards [hn] with x hx
    rw [Real.le_rpow_inv_iff_of_pos hx.le ht0 hp', Real.rpow_natCast]

/-- The mean fraction in a positive-dimensional block of an admissible body. -/
theorem mean_fraction (hP : Admissible P) {i : Fin k} (hi : 0 < m i) :
    (∫ x, fraction P i x ∂uniform (body P m)) = m i / (m i + 1 : ℝ) := by
  simpa only [pow_one, Nat.cast_one] using moment_fraction hP hi (by decide : 0 < 1)

/-- Under uniform volume on an admissible body, independence factors the mean
radius into the mean width and the mean fraction. -/
theorem mean_radius (hP : Admissible P) {i : Fin k} (hi : 0 < m i) :
    (∫ x, radius x i ∂uniform (body P m)) =
      meanWidth P m i * (m i / (m i + 1 : ℝ)) := by
  rw [integral_congr_ae (ae_radius_eq_mul hP m i), ← mean_fraction hP hi]
  exact (indepFun_permitted hP m i).integral_fun_mul_eq_mul_integral
    (measurable_permitted hP i).aestronglyMeasurable
    (measurable_fraction hP i).aestronglyMeasurable

/-- On an admissible body the second moment factors by independence. -/
lemma second_radius_factor (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    (∫ x, radius x i ^ 2 ∂uniform (body P m)) =
      second P m i * (∫ x, fraction P i x ^ 2 ∂uniform (body P m)) := by
  have hs : Measurable (fun t : ℝ => t ^ 2) := measurable_id.pow_const 2
  refine (integral_congr_ae ?_).trans
    (((indepFun_permitted hP m i).comp hs hs).integral_fun_mul_eq_mul_integral
      (hs.comp (measurable_permitted hP i)).aestronglyMeasurable
      (hs.comp (measurable_fraction hP i)).aestronglyMeasurable)
  filter_upwards [ae_radius_eq_mul hP m i] with x hx
  exact (congrArg (· ^ 2) hx).trans (mul_pow _ _ 2)

/-- Exact second moment of a positive-dimensional radius on an admissible body. -/
theorem second_radius (hP : Admissible P) {i : Fin k} (hi : 0 < m i) :
    (∫ x, radius x i ^ 2 ∂uniform (body P m)) =
      second P m i * (m i / (m i + 2 : ℝ)) := by
  rw [second_radius_factor hP, moment_fraction hP hi (by decide : 0 < 2), Nat.cast_ofNat]

/-- For a probability law, absorb the variance contribution to the second moment
in the Brascamp–Lieb bound when the block size exceeds one. -/
private lemma variance_vs_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {d : ℝ} (hd : 1 < d) (hX : MemLp X 2 μ)
    (hv : variance X μ ≤ (∫ x, X x ^ 2 ∂μ) / (d - 1)) :
    variance X μ * (d - 2) ≤ (∫ x, X x ∂μ) ^ 2 := by
  have he : variance X μ = (∫ x, X x ^ 2 ∂μ) - (∫ x, X x ∂μ) ^ 2 :=
    variance_eq_sub hX
  linarith only [he, (le_div_iff₀ (sub_pos.mpr hd)).mp hv]

/-- Under the admissible uniform law, the variance of the radius dominates the
width variance times the square of the mean fraction, by independence and Jensen. -/
theorem widthVar_mul_le_variance_radius (hP : Admissible P) (hm : ∀ j, 2 ≤ m j)
    (i : Fin k) :
    widthVar P m i * (m i / (m i + 1 : ℝ)) ^ 2 ≤
      variance (fun x => radius x i) (uniform (body P m)) := by
  have hm0 : ∀ j, 0 < m j := fun j => lt_of_lt_of_le (by decide : 0 < 2) (hm j)
  let _ := hP.uniform_probability hm0
  have hJ := variance_nonneg (fraction P i) (uniform (body P m))
  rw [variance_eq_sub (fraction_memLp hP (hm0 i)), mean_fraction hP (hm0 i)] at hJ
  rw [var_formula hP hm0, variance_eq_sub (radius_estimate hP hm i).1]
  simp only [Pi.pow_apply, second_radius_factor hP, mean_radius hP (hm0 i), mul_pow,
    sub_mul]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (sub_nonneg.mp hJ)
    (second_pos hP hm0 i).le) le_rfl

/-- With all blocks of size at least two and the selected size above two,
the squared coefficient of variation of the permitted width is at most 1/(mᵢ−2). -/
theorem v_le_one_div_sub_two (hP : Admissible P) (hm : ∀ j, 2 ≤ m j) {i : Fin k}
    (hi : 2 < m i) : v P m i ≤ 1 / (m i - 2 : ℝ) := by
  have hm0 : ∀ j, 0 < m j := fun j => lt_of_lt_of_le (by decide : 0 < 2) (hm j)
  let _ := hP.uniform_probability hm0
  have hd : (2 : ℝ) < m i := by exact_mod_cast hi
  have hden := sub_pos.mpr hd
  obtain ⟨hR, hv⟩ := radius_estimate hP hm i
  have hb := variance_vs_mean (by linarith : (1 : ℝ) < m i) hR hv
  rw [mean_radius hP (hm0 i), mul_pow] at hb
  have hw := (mul_le_mul_of_nonneg_right (widthVar_mul_le_variance_radius hP hm i)
    hden.le).trans hb
  unfold v
  rw [div_le_div_iff₀ (sq_pos_of_pos (hP.meanWidth_pos hm0 i)) hden, one_mul]
  have hd0 : 0 < (m i : ℝ) := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < (m i / (m i + 1 : ℝ)) ^ 2 by positivity)
  rwa [mul_right_comm]

/-- Section 2 prior bound for the normalized width variance on an admissible body
when every block has size at least four. -/
theorem v_le (hP : Admissible P) (hm : ∀ j, 4 ≤ m j) (i : Fin k) :
    v P m i ≤ 8 / (m i : ℝ) := by
  have hd : (4 : ℝ) ≤ m i := by exact_mod_cast hm i
  refine (v_le_one_div_sub_two hP (fun j => le_trans (by decide : 2 ≤ 4) (hm j))
    (lt_of_lt_of_le (by decide : 2 < 4) (hm i))).trans ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- Section 5 prior estimate for an inverse radius. Sizes at least two give the
variance inequality and a selected size above two gives the inverse second moment. -/
theorem inv_radius_estimate (hP : Admissible P) (hm : ∀ j, 2 ≤ m j) {i : Fin k}
    (hi : 2 < m i) :
    MemLp (fun x => (radius x i)⁻¹) 2 (uniform (body P m)) ∧
      variance (fun x => (radius x i)⁻¹) (uniform (body P m)) ≤
        (∫ x, (radius x i)⁻¹ ^ 2 ∂uniform (body P m)) / (m i - 1 : ℝ) := by
  have hm0 : ∀ j, 0 < m j := fun j => lt_of_lt_of_le (by decide : 0 < 2) (hm j)
  apply prior_test hP hm i (g := fun x => (x i)⁻¹) _ (measurable_pi_apply i).inv
  · have hp : 0 < mass P (posteriorWeight m 0 0) := by
      rw [weight_zero]
      exact RadialLaw.integral_weight_pos hm0 hP
    apply (integrable_law_iff hP.compact.measurableSet (weight_continuous m 0 0).continuousOn
      (fun x hx => weight_nonneg m 0 0 x (hP.nonneg _ hx)) hp).mp
    rw [← map_radius_prior hP hm0]
    exact (integrable_map_measure
      ((measurable_pi_apply i).inv.pow_const 2).aestronglyMeasurable
      RadialLaw.continuous_radius.measurable.aemeasurable).mpr
        (LogWidth.integrable_inv_sq_radius hP hm0 i hi)
  · intro x hx
    have hfd := (hasDerivAt_inv hx).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) i x)
    simp only [Function.comp_def] at hfd
    have hi1 : 1 ≤ m i := by omega
    unfold energy D
    rw [Finset.sum_eq_single i]
    · simp [hfd.fderiv, power, Nat.cast_sub hi1]
      field_simp
    · intro j _ hji
      simp [hfd.fderiv, Pi.single_eq_of_ne hji.symm]
    · simp
  · exact (contDiff_apply ℝ (fun _ : Fin k => ℝ) i).contDiffOn.inv
      (fun x hx => (hx i).ne')

/-- Cauchy–Schwarz in quadratic form. When XY = 1 almost surely and both relative
variances are at most one half, the mean of X controls the second moment of Y. -/
private lemma reciprocal_second {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hXY : ∀ᵐ x ∂μ, X x * Y x = 1)
    (hx : variance X μ * 2 ≤ (∫ x, X x ∂μ) ^ 2)
    (hy : variance Y μ * 2 ≤ (∫ x, Y x ∂μ) ^ 2) :
    (∫ x, X x ∂μ) ^ 2 * (∫ x, Y x ^ 2 ∂μ) ≤ 6 := by
  let A := ∫ x, X x ∂μ
  let B := ∫ x, Y x ∂μ
  have hcov : covariance X Y μ = 1 - A * B := by
    have h : (X * Y) =ᵐ[μ] fun _ => 1 := hXY
    rw [covariance_eq_sub hX hY, integral_congr_ae h]
    simp [A, B]
  have hv := variance_nonneg ((fun x => B * X x) + (fun x => A * Y x)) μ
  rw [variance_add (hX.const_mul B) (hY.const_mul A), variance_const_mul,
    variance_const_mul, covariance_const_mul_left, covariance_const_mul_right, hcov] at hv
  change variance X μ * 2 ≤ A ^ 2 at hx
  change variance Y μ * 2 ≤ B ^ 2 at hy
  have hx' := mul_le_mul_of_nonneg_left hx (sq_nonneg B)
  have hy' := mul_le_mul_of_nonneg_left hy (sq_nonneg A)
  have hab : (A * B) ^ 2 ≤ 2 * (A * B) := by linarith only [hv, hx', hy']
  have hab' : (A * B) ^ 2 ≤ 4 := by linarith only [hab, sq_nonneg (A * B - 2)]
  have he : variance Y μ = (∫ x, Y x ^ 2 ∂μ) - B ^ 2 := variance_eq_sub hY
  rw [he] at hy'
  change A ^ 2 * _ ≤ 6
  linarith only [hy', hab']

/-- At block size at least four the prior estimate bounds the variance
by half the squared mean. -/
private lemma twice_variance_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {d : ℝ} (hd : 4 ≤ d) (hX : MemLp X 2 μ)
    (hv : variance X μ ≤ (∫ x, X x ^ 2 ∂μ) / (d - 1)) :
    variance X μ * 2 ≤ (∫ x, X x ∂μ) ^ 2 :=
  (mul_le_mul_of_nonneg_left (by linarith : 2 ≤ d - 2) (variance_nonneg X μ)).trans
    (variance_vs_mean (by linarith : 1 < d) hX hv)

/-- On an admissible body with all block sizes at least four, the squared mean
radius times the inverse second moment is at most six. -/
theorem mean_radius_sq_mul_inv_second_le (hP : Admissible P) (hm : ∀ j, 4 ≤ m j)
    (i : Fin k) :
    (∫ x, radius x i ∂uniform (body P m)) ^ 2 *
      (∫ x, (radius x i)⁻¹ ^ 2 ∂uniform (body P m)) ≤ 6 := by
  have hm2 : ∀ j, 2 ≤ m j := fun j => le_trans (by decide : 2 ≤ 4) (hm j)
  have hi : 2 < m i := lt_of_lt_of_le (by decide : 2 < 4) (hm i)
  have hd : (4 : ℝ) ≤ m i := by exact_mod_cast hm i
  let _ := Independent.uniform_probability hP m
  obtain ⟨hR, hv⟩ := radius_estimate hP hm2 i
  obtain ⟨hS, hw⟩ := inv_radius_estimate hP hm2 hi
  refine reciprocal_second hR hS ?_ (twice_variance_le hd hR hv) (twice_variance_le hd hS hw)
  filter_upwards [ae_radius_pos hP (show 0 < m i by omega)] with x hx
  exact mul_inv_cancel₀ hx.ne'

/-- Section 5 inverse second moment on an admissible body with block sizes at
least four, in units of the mean permitted width. -/
theorem scaled_inv_second_le (hP : Admissible P) (hm : ∀ j, 4 ≤ m j) (i : Fin k) :
    (meanWidth P m i) ^ 2 * (∫ x, (radius x i)⁻¹ ^ 2 ∂uniform (body P m)) ≤ 75 / 8 := by
  have hd : (4 : ℝ) ≤ m i := by exact_mod_cast hm i
  have hi : 0 < m i := lt_of_lt_of_le (by decide : 0 < 4) (hm i)
  have hr := mean_radius_sq_mul_inv_second_le hP hm i
  rw [mean_radius hP hi, mul_pow] at hr
  have hfrac : (4 / 5 : ℝ) ≤ m i / (m i + 1 : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h := pow_le_pow_left₀ (by norm_num) hfrac 2
  have hs : 0 ≤ ∫ x, (radius x i)⁻¹ ^ 2 ∂uniform (body P m) :=
    integral_nonneg fun _ => sq_nonneg _
  linarith only [hr, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (sq_nonneg (meanWidth P m i))) hs]

/-- In the normalization of Section 5 the inverse square radius has uniformly
bounded expectation on admissible bodies with block sizes at least four. -/
theorem integral_meanWidth_div_radius_sq_le (hP : Admissible P) (hm : ∀ j, 4 ≤ m j) (i : Fin k) :
    (∫ x, (meanWidth P m i / radius x i) ^ 2 ∂uniform (body P m)) ≤ 75 / 8 := by
  simp only [div_eq_mul_inv, mul_pow, integral_const_mul]
  exact scaled_inv_second_le hP hm i

end BlockMax.Prior
