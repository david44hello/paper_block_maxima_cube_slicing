-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import BlockMax.Scalar

@[expose] public section

noncomputable section

namespace BlockMax.BlockEstimator

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Classical

/-! # Estimating the average width from a full block of midpoints

Version 1.00. Uniform second and fourth moments under the scalar product law.

The score is truncated at distance `1 / a` from the endpoints, with `a = d^(1/8)`.
This leaves room to pay for the exceptional widths with fourth powers alone.
-/

private def marginal (b c : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (Scalar.f b c x))

/-- Independent scalar midpoint coordinates for the two widths `b` and `c`. -/
def law (d : ℕ) (b c : ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => volume.withDensity (fun x => ENNReal.ofReal (Scalar.f b c x)))

private def root (d : ℕ) : ℝ := (d : ℝ) ^ (1 / 8 : ℝ)

private def band (a : ℝ) := Icc (1 / 2 : ℝ) (1 - 1 / a)

private def score (a u : ℝ) : ℝ :=
  if |u| ∈ Icc (1 / 2 : ℝ) (1 - 1 / a) then (1 - |u|)⁻¹ else 0

private def clip (x : ℝ) := max (7 / 8) (min (9 / 8) x)

/-- Project the calibrated mean of all `d` truncated scores onto the target interval. -/
def estimate (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  let a := (d : ℝ) ^ (1 / 8 : ℝ)
  let ψ := fun u : ℝ => if |u| ∈ Icc (1 / 2 : ℝ) (1 - 1 / a) then (1 - |u|)⁻¹ else 0
  max (7 / 8) (min (9 / 8) (1 + (((∑ i, ψ (x i)) / d) / 2 - (1 / 2 - 1 / a)) / log (a / 2)))

@[fun_prop] private theorem measurable_score (a : ℝ) : Measurable (score a) :=
  Measurable.ite ((measurable_id.abs)
    (show MeasurableSet (Icc (1 / 2 : ℝ) (1 - 1 / a)) from measurableSet_Icc))
    (by fun_prop) measurable_const

/-- The estimator is measurable in every dimension, including zero. -/
@[fun_prop] theorem measurable_estimate (d : ℕ) : Measurable (estimate d) := by
  change Measurable (fun x : Fin d → ℝ =>
    clip (1 + (((∑ i, score (root d) (x i)) / d) / 2 - (1 / 2 - 1 / root d)) / log (root d / 2)))
  unfold clip
  fun_prop

/-- The output is in the prescribed interval for every input. -/
theorem estimate_mem (d : ℕ) (x : Fin d → ℝ) : estimate d x ∈ Icc (7 / 8 : ℝ) (9 / 8) :=
  ⟨le_max_left _ _, max_le (by norm_num : (7 : ℝ) / 8 ≤ 9 / 8) (min_le_left _ _)⟩

variable {d : ℕ} {a l b c e : ℝ}

private theorem probability (hb : 0 < b) (hc : 0 < c) : IsProbabilityMeasure (marginal b c) := by
  constructor
  rw [marginal, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (Scalar.integrable_trapezoid hb hc).1
      (ae_of_all _ (Scalar.f_nonneg hb hc)), (Scalar.trapezoid hb hc).1, ENNReal.ofReal_one]

private theorem law_probability (d : ℕ) (hb : 0 < b) (hc : 0 < c) :
    IsProbabilityMeasure (law d b c) := by
  have := probability hb hc
  change IsProbabilityMeasure (Measure.pi (fun _ : Fin d => marginal b c))
  infer_instance

private theorem integrate (hb : 0 < b) (hc : 0 < c) (g : ℝ → ℝ) :
    (∫ u, g u ∂marginal b c) = ∫ u, Scalar.f b c u * g u := by
  have hm : Measurable (Scalar.f b c) :=
    ((Scalar.continuous_ℓ b c).div_const _).measurable
  rw [marginal, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (Scalar.f_nonneg hb hc _), smul_eq_mul]

private structure Scale (d : ℕ) (a l : ℝ) : Prop where
  large : 4 ≤ a
  dim : a ^ 8 = d
  span : log (a / 2) = l
  lower : 1 ≤ l

private theorem eventually_scale : ∀ᶠ d : ℕ in atTop, Scale d (root d) (log (root d / 2)) := by
  have ht : Tendsto root atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 4),
    ht.eventually (eventually_ge_atTop (2 * exp 1))] with d ha he
  refine ⟨ha, ?_, rfl, ?_⟩
  · rw [root, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  · rw [← Real.exp_le_exp, Real.exp_log (by linarith : 0 < root d / 2)]
    linarith

namespace Scale

private theorem ap (h : Scale d a l) : 0 < a := by linarith [h.large]
private theorem lp (h : Scale d a l) : 0 < l := by linarith [h.lower]
private theorem dp (h : Scale d a l) : 0 < (d : ℝ) := by rw [← h.dim]; exact pow_pos h.ap _
private theorem la (h : Scale d a l) : l ≤ a := by
  have ha := h.ap
  rw [← h.span]
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < a / 2)]

private theorem log_le (h : Scale d a l) : log d ≤ 16 * l := by
  have he := h.span
  rw [Real.log_div h.ap.ne' (by norm_num)] at he
  rw [← h.dim, Real.log_pow]
  push_cast
  linarith [h.lower, Real.log_two_lt_d9]

private theorem inv_le (h : Scale d a l) : 1 / a ≤ 1 / 2 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [h.large])

private theorem score_bounds (h : Scale d a l) (u : ℝ) : 0 ≤ score a u ∧ score a u ≤ a := by
  have ha := h.ap
  unfold score
  split
  · rename_i hu
    have hi : 1 / a ≤ 1 - |u| := by linarith [show |u| ≤ 1 - 1 / a from hu.2]
    have hp : 0 < 1 - |u| := lt_of_lt_of_le (by positivity : 0 < 1 / a) hi
    refine ⟨by positivity, ?_⟩
    simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (by positivity) hi
  · exact ⟨le_rfl, ha.le⟩

/-- An even integrand on the score band reduces to one interval integral. -/
private theorem band_integral (h : Scale d a l) (g : ℝ → ℝ) :
    (∫ u, (band a).indicator g |u|) = 2 * (∫ u in (1 / 2 : ℝ)..1 - 1 / a, g u) := by
  have hs : band a ⊆ Ioi (0 : ℝ) := fun x hx =>
    show 0 < x by linarith [show 1 / 2 ≤ x from hx.1]
  rw [integral_comp_abs (f := (band a).indicator g),
    setIntegral_indicator (show MeasurableSet (band a) from measurableSet_Icc),
    inter_eq_self_of_subset_right hs, band, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [h.inv_le])]

private theorem score_integral (h : Scale d a l) : (∫ u, score a u) = 2 * l := by
  have ha := h.ap
  let g : ℝ → ℝ := fun x => (1 - x)⁻¹
  have he (u : ℝ) : score a u = (band a).indicator g |u| := by
    simp [score, indicator, band, g]
  simp_rw [he]
  rw [h.band_integral g]
  unfold g
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹) 1,
    show (1 : ℝ) - (1 - 1 / a) = 1 / a by ring,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    integral_inv (by
      rw [uIcc_of_le h.inv_le]
      exact fun h0 => (by positivity : 0 < 1 / a).not_ge h0.1),
    show (1 / 2 : ℝ) / (1 / a) = a / 2 by field_simp, h.span]

private theorem score_base (h : Scale d a l) :
    (∫ u, (1 - |u|) * score a u) = 2 * (1 / 2 - 1 / a) := by
  have ha := h.ap
  have he (u : ℝ) : (1 - |u|) * score a u = (band a).indicator (fun _ => (1 : ℝ)) |u| := by
    by_cases hu : |u| ∈ Icc (1 / 2 : ℝ) (1 - 1 / a)
    · have hp : 0 < 1 - |u| := by
        linarith [show |u| ≤ 1 - 1 / a from hu.2, show 0 < 1 / a by positivity]
      rw [score, band, ite_eq_left hu, indicator_of_mem hu, mul_inv_cancel₀ hp.ne']
    · rw [score, band, ite_eq_right hu, indicator_of_notMem hu, mul_zero]
  simp_rw [he]
  rw [h.band_integral, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

end Scale

private structure Near (b c e : ℝ) : Prop where
  left : |b - 1| ≤ e
  right : |c - 1| ≤ e
  small : e ≤ 1 / 8

private theorem Near.nonneg (n : Near b c e) : 0 ≤ e :=
  (abs_nonneg _).trans n.left

private theorem radius_le (h1 : |b - 1| ≤ e) (h2 : |c - 1| ≤ e) : |Scalar.R b c - 1| ≤ e := by
  obtain ⟨hb, hb'⟩ := abs_le.mp h1
  obtain ⟨hc, hc'⟩ := abs_le.mp h2
  unfold Scalar.R
  rw [abs_le]
  constructor <;> linarith

private theorem Near.r (n : Near b c e) : |Scalar.R b c - 1| ≤ e := radius_le n.left n.right

private theorem Near.prod (n : Near b c e) : 1 / 2 ≤ b * c ∧ |1 - b * c| ≤ 3 * e := by
  obtain ⟨hb, hb'⟩ := abs_le.mp n.left
  obtain ⟨hc, hc'⟩ := abs_le.mp n.right
  have h1 : 0 < c := by linarith [n.small]
  have h2 : c ≤ 2 := by linarith [n.small]
  have hp := mul_le_mul_of_nonneg_left h2 n.nonneg
  have h3 := mul_le_mul_of_nonneg_right hb h1.le
  have h4 := mul_le_mul_of_nonneg_right hb' h1.le
  rw [abs_le]
  constructor
  · linarith [n.small]
  · constructor <;> linarith

private theorem Near.length (n : Near b c e) (h : Scale d a l) {u : ℝ}
    (hu : |u| ∈ band a) :
    Scalar.R b c - |u| ≤ Scalar.ℓ b c u ∧
    Scalar.ℓ b c u ≤ 1 - |u| + e ∧
    (e ≤ 1 / (2 * a) → Scalar.ℓ b c u = Scalar.R b c - |u|) := by
  obtain ⟨hb, hb'⟩ := abs_le.mp n.left
  obtain ⟨hc, hc'⟩ := abs_le.mp n.right
  obtain ⟨hr, hr'⟩ := abs_le.mp n.r
  have ha := h.ap
  have hlo : 1 / 2 ≤ |u| := hu.1
  have hhi : |u| ≤ 1 - 1 / a := hu.2
  have hh : |Scalar.H b c| ≤ |u| := by
    unfold Scalar.H
    rw [abs_le]
    constructor <;> linarith [n.small]
  refine ⟨?_, ?_, ?_⟩
  · rw [Scalar.ℓ, max_eq_left hh, posPart_def]
    exact le_max_left _ _
  · rw [Scalar.ℓ, max_eq_left hh, posPart_def]
    exact max_le (by linarith) (by linarith [n.nonneg, show 0 < 1 / a by positivity])
  · intro he
    exact Scalar.ℓ_ramp hh (by linarith [one_div_le_one_div_of_le ha (by linarith : a ≤ 2 * a)])

private def mean (a b c : ℝ) := ∫ u, score a u ∂marginal b c

private def bias (a l b c : ℝ) :=
  mean a b c / 2 - (1 / 2 - 1 / a) - (Scalar.R b c - 1) * l

private theorem Scale.int_score (h : Scale d a l) : Integrable (score a) := by
  by_contra hi
  have hz := integral_undef hi
  rw [h.score_integral] at hz
  linarith [h.lp]

private theorem Scale.int_base (h : Scale d a l) :
    Integrable (fun u : ℝ => (1 - |u|) * score a u) := by
  by_contra hi
  have hz := integral_undef hi
  rw [h.score_base] at hz
  have hi' : 1 / a < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith [h.large])
  linarith

/-- On the score band the truncated ramp dominates the affine ramp. They agree
when both widths are within half the cutoff distance of one. -/
private theorem mean_bounds (h : Scale d a l) (n : Near b c e) (hb : 0 < b) (hc : 0 < c) :
    1 / 2 - 1 / a + (Scalar.R b c - 1) * l ≤ b * c * (mean a b c / 2) ∧
    b * c * (mean a b c / 2) ≤ 1 / 2 - 1 / a + e * l ∧
    (e ≤ 1 / (2 * a) →
      b * c * (mean a b c / 2) = 1 / 2 - 1 / a + (Scalar.R b c - 1) * l) := by
  let g (r u : ℝ) := (1 - |u|) * score a u + r * score a u
  have gi (r : ℝ) : Integrable (g r) := h.int_base.fun_add (h.int_score.const_mul r)
  have ge (r : ℝ) : (∫ u, g r u) = 2 * (1 / 2 - 1 / a + r * l) := by
    unfold g
    rw [integral_add h.int_base (h.int_score.const_mul r), integral_const_mul,
      h.score_base, h.score_integral]
    ring
  let f (u : ℝ) := Scalar.ℓ b c u * score a u
  have fi : Integrable f :=
    (Scalar.integrable_comp_ℓ b c (g := id) continuous_id rfl).mul_bdd
      (measurable_score a).aestronglyMeasurable (c := a)
      (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h.score_bounds u).1]
        exact (h.score_bounds u).2)
  have fe : b * c * (mean a b c / 2) = (∫ u, f u) / 2 := by
    rw [mean, integrate hb hc]
    simp_rw [Scalar.f, div_mul_eq_mul_div]
    rw [integral_div]
    unfold f
    field_simp
  have cmp (u : ℝ) : g (Scalar.R b c - 1) u ≤ f u ∧ f u ≤ g e u ∧
      (e ≤ 1 / (2 * a) → f u = g (Scalar.R b c - 1) u) := by
    unfold f g
    by_cases hu : |u| ∈ band a
    · obtain ⟨hl, hr, he⟩ := n.length h hu
      have hp := (h.score_bounds u).1
      refine ⟨?_, ?_, fun ht => ?_⟩
      · linarith only [mul_le_mul_of_nonneg_right hl hp]
      · linarith only [mul_le_mul_of_nonneg_right hr hp]
      · rw [he ht]
        ring
    · unfold band at hu
      rw [score, ite_eq_right hu]
      simp
  rw [fe]
  refine ⟨?_, ?_, fun ht => ?_⟩
  · have hh := integral_mono (gi (Scalar.R b c - 1)) fi (fun u => (cmp u).1)
    rw [ge] at hh
    linarith
  · have hh := integral_mono fi (gi e) (fun u => (cmp u).2.1)
    rw [ge] at hh
    linarith
  · rw [show f = g (Scalar.R b c - 1) from funext fun u => (cmp u).2.2 ht, ge]
    ring

/-- The score variance is controlled by the first power of the logarithmic span. -/
private theorem score_second (h : Scale d a l) (n : Near b c e) (hb : 0 < b) (hc : 0 < c) :
    (∫ u, score a u ^ 2 ∂marginal b c) ≤ 4 * (1 + a * e) * l := by
  rw [integrate hb hc]
  have ha := h.ap
  have he := n.nonneg
  refine (integral_mono_of_nonneg (ae_of_all _ fun u =>
    mul_nonneg (Scalar.f_nonneg hb hc u) (sq_nonneg _))
    (h.int_score.const_mul (2 * (1 + a * e))) (ae_of_all _ ?_)).trans ?_
  · intro u
    change Scalar.f b c u * score a u ^ 2 ≤ 2 * (1 + a * e) * score a u
    obtain ⟨hp, hu'⟩ := h.score_bounds u
    by_cases hu : |u| ∈ band a
    · have h1 : (1 - |u|) * score a u = 1 := by
        unfold band at hu
        have hp' : 0 < 1 - |u| := by linarith [hu.2, show 0 < 1 / a by positivity]
        rw [score, ite_eq_left hu, mul_inv_cancel₀ hp'.ne']
      rw [sq, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hp
      rw [Scalar.f, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hb hc)]
      linarith only [h1, mul_le_mul_of_nonneg_right (n.length h hu).2.1 hp,
        mul_le_mul_of_nonneg_left hu' he,
        mul_le_mul_of_nonneg_left n.prod.1 (by positivity : 0 ≤ 1 + a * e)]
    · unfold band at hu
      rw [score, ite_eq_right hu]
      simp
  · rw [integral_const_mul, h.score_integral]
    exact le_of_eq (by ring)

/-- For deviations at most `e ≤ 1/8`, the unprojected bias multiplied by `l`
is at most `8 e l`. Inside the smaller central band it is at most `8 e`. -/
private theorem bias_bounds (h : Scale d a l) (n : Near b c e) (hb : 0 < b) (hc : 0 < c) :
    |bias a l b c| ≤ 8 * e * l ∧ (e ≤ 1 / (2 * a) → |bias a l b c| ≤ 8 * e) := by
  obtain ⟨hl, hu, hg⟩ := mean_bounds h n hb hc
  have he := n.nonneg
  have ha := h.ap
  have hp := h.lp
  have hm : 0 ≤ mean a b c / 2 :=
    div_nonneg (integral_nonneg fun u => (h.score_bounds u).1) (by norm_num)
  have hμ : mean a b c / 2 ≤ 1 + 2 * e * l := by
    linarith [mul_le_mul_of_nonneg_right n.prod.1 hm, show 0 < 1 / a by positivity]
  have hh : |(1 - b * c) * (mean a b c / 2)| ≤ 3 * e * (mean a b c / 2) := by
    rw [abs_mul, abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_right n.prod.2 hm
  obtain ⟨h1, h2⟩ := abs_le.mp hh
  unfold bias
  constructor
  · have h3 : mean a b c / 2 ≤ 2 * l := by
      linarith [h.lower, mul_le_mul_of_nonneg_right n.small hp.le]
    have h4 := mul_le_mul_of_nonneg_left h3 he
    have h5 := mul_le_mul_of_nonneg_right (abs_le.mp n.r).1 hp.le
    rw [abs_le]
    constructor <;> linarith only [h1, h2, h4, h5, hl, hu, mul_nonneg he hp.le]
  · intro ht
    have h3 : mean a b c / 2 ≤ 2 := by
      have h4 := (le_div_iff₀ (by positivity : 0 < 2 * a)).mp ht
      linarith [mul_le_mul_of_nonneg_left h.la he]
    rw [abs_le]
    constructor <;> linarith only [h1, h2, hg ht, he, mul_le_mul_of_nonneg_left h3 he]

private theorem int_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g : Ω → ℝ} {M : ℝ} (hg : Measurable g) (hb : ∀ x, |g x| ≤ M) (p : ℕ) :
    Integrable (fun x => g x ^ p) μ := by
  apply (integrable_const (M ^ p)).mono' (by fun_prop)
  exact ae_of_all _ fun x => by
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb x) _

private def noise (a b c u : ℝ) := score a u - mean a b c

private theorem centered (h : Scale d a l) (n : Near b c e) (hb : 0 < b) (hc : 0 < c) :
    (∀ u, |noise a b c u| ≤ a) ∧
    (∫ u, noise a b c u ∂marginal b c) = 0 ∧
    (∫ u, noise a b c u ^ 2 ∂marginal b c) ≤ 4 * (1 + a * e) * l := by
  have := probability hb hc
  have hi : Integrable (score a) (marginal b c) := by
    simpa only [pow_one] using int_pow (μ := marginal b c) (measurable_score a)
      (fun u => (abs_of_nonneg (h.score_bounds u).1).trans_le (h.score_bounds u).2) 1
  have h2 := int_pow (μ := marginal b c) (measurable_score a)
    (fun u => (abs_of_nonneg (h.score_bounds u).1).trans_le (h.score_bounds u).2) 2
  have hm : 0 ≤ mean a b c := integral_nonneg fun u => (h.score_bounds u).1
  have hm' : mean a b c ≤ a := by
    simpa only [mean, integral_const, probReal_univ, one_smul] using
      integral_mono hi (integrable_const a) (fun u => (h.score_bounds u).2)
  unfold noise
  refine ⟨fun u => ?_, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith [(h.score_bounds u).1, (h.score_bounds u).2]
  · rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  · simp_rw [sub_sq]
    have hi' : Integrable (fun x => score a x ^ 2 - 2 * score a x * mean a b c)
        (marginal b c) := h2.sub ((hi.const_mul 2).mul_const _)
    rw [integral_add hi' (integrable_const _),
      integral_sub h2 ((hi.const_mul 2).mul_const _), integral_mul_const, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    unfold mean
    linarith only [score_second h n hb hc, sq_nonneg (∫ u, score a u ∂marginal b c)]

private theorem coordinate_integral {μ : Measure ℝ} [IsProbabilityMeasure μ] (i : Fin d)
    {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ x, g (x i) ∂Measure.pi (fun _ : Fin d => μ)) = ∫ u, g u ∂μ := by
  have hi := measurePreserving_eval (fun _ : Fin d => μ) i
  exact (integral_map hi.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans
    (by rw [hi.map_eq])

/-- Factor a product of powers under independence. -/
private theorem cross {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (h : IndepFun X Y μ) (hx : Measurable X) (hy : Measurable Y)
    (p q : ℕ) (ix : Integrable (fun x => X x ^ p) μ) (iy : Integrable (fun x => Y x ^ q) μ) :
    Integrable (fun x => X x ^ p * Y x ^ q) μ ∧
    (∫ x, X x ^ p * Y x ^ q ∂μ) = (∫ x, X x ^ p ∂μ) * (∫ x, Y x ^ q ∂μ) := by
  have hh : IndepFun (fun x => X x ^ p) (fun x => Y x ^ q) μ :=
    h.comp (φ := fun t : ℝ => t ^ p) (ψ := fun t : ℝ => t ^ q) (by fun_prop) (by fun_prop)
  exact ⟨hh.integrable_mul ix iy,
    hh.integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop)⟩

/-- Add one independent centered observation. The fourth-power inequality only needs
the second and fourth moments, since the mixed term linear in the observation vanishes. -/
private theorem add_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (h : IndepFun X Y μ) (hx : Measurable X) (hy : Measurable Y)
    (ix : ∀ p : ℕ, Integrable (fun x => X x ^ p) μ)
    (iy : ∀ p : ℕ, Integrable (fun x => Y x ^ p) μ)
    (iz : ∀ p : ℕ, Integrable (fun x => (X x + Y x) ^ p) μ) (hy0 : (∫ x, Y x ∂μ) = 0) :
    (∫ x, (X x + Y x) ^ 2 ∂μ) = (∫ x, X x ^ 2 ∂μ) + (∫ x, Y x ^ 2 ∂μ) ∧
    (∫ x, (X x + Y x) ^ 4 ∂μ) ≤ (∫ x, X x ^ 4 ∂μ) + 3 * (∫ x, Y x ^ 4 ∂μ) +
      8 * (∫ x, X x ^ 2 ∂μ) * (∫ x, Y x ^ 2 ∂μ) := by
  obtain ⟨i11, h11⟩ := cross h hx hy 1 1 (ix 1) (iy 1)
  obtain ⟨i31, h31⟩ := cross h hx hy 3 1 (ix 3) (iy 1)
  obtain ⟨i22, h22⟩ := cross h hx hy 2 2 (ix 2) (iy 2)
  simp only [pow_one, hy0, mul_zero] at i11 h11 i31 h31
  constructor
  · simp_rw [add_sq, mul_assoc (2 : ℝ)]
    rw [integral_add ((ix 2).fun_add (i11.const_mul 2)) (iy 2),
      integral_add (ix 2) (i11.const_mul 2), integral_const_mul, h11]
    ring
  · have i1 := (ix 4).fun_add ((iy 4).const_mul 3)
    have i2 := i1.fun_add (i22.const_mul 8)
    refine (integral_mono (iz 4) (i2.fun_add (i31.const_mul 4)) ?_).trans ?_
    · intro x
      change (X x + Y x) ^ 4 ≤ X x ^ 4 + 3 * Y x ^ 4 +
        8 * (X x ^ 2 * Y x ^ 2) + 4 * (X x ^ 3 * Y x)
      linarith only [sq_nonneg (Y x ^ 2 - X x * Y x)]
    rw [integral_add i2 (i31.const_mul 4), integral_add i1 (i22.const_mul 8),
      integral_add (ix 4) ((iy 4).const_mul 3), integral_const_mul, integral_const_mul,
      integral_const_mul, h31, h22]
    exact le_of_eq (by ring)

private theorem int_total {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (hg : Measurable g) (hb : ∀ u, |g u| ≤ a) (s : Finset (Fin d)) (p : ℕ) :
    Integrable (fun x => (∑ i ∈ s, g (x i)) ^ p) (Measure.pi (fun _ : Fin d => μ)) := by
  refine int_pow (g := fun x : Fin d → ℝ => ∑ i ∈ s, g (x i)) (by fun_prop) (M := s.card * a) ?_ p
  intro x
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := s) fun i _ => hb (x i))

/-- Moment bounds for a partial sum of bounded centered independent coordinates. -/
private theorem sum_moments {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} {V : ℝ}
    (hg : Measurable g) (hb : ∀ u, |g u| ≤ a) (h0 : (∫ u, g u ∂μ) = 0)
    (h2 : (∫ u, g u ^ 2 ∂μ) ≤ V) (h4 : (∫ u, g u ^ 4 ∂μ) ≤ d)
    (s : Finset (Fin d)) :
    let P := Measure.pi (fun _ : Fin d => μ)
    (∫ x, (∑ i ∈ s, g (x i)) ^ 2 ∂P) ≤ s.card * V ∧
    (∫ x, (∑ i ∈ s, g (x i)) ^ 4 ∂P) ≤ 3 * s.card * d + 4 * (s.card : ℝ) ^ 2 * V ^ 2 := by
  let P := Measure.pi (fun _ : Fin d => μ)
  let F (i : Fin d) (x : Fin d → ℝ) := g (x i)
  have hm (i : Fin d) : Measurable (F i) := hg.comp (measurable_pi_apply i)
  have ind : iIndepFun F P :=
    iIndepFun_pi (μ := fun _ : Fin d => μ) (X := fun _ => g) (fun _ => hg.aemeasurable)
  have hv : 0 ≤ V := (integral_nonneg (fun u => sq_nonneg (g u))).trans h2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let S (x : Fin d → ℝ) := ∑ j ∈ s, g (x j)
    have hS : Measurable S := by unfold S; fun_prop
    have hind : IndepFun S (F i) P := by
      have he : (∑ j ∈ s, F j) = S := by ext x; simp only [Finset.sum_apply, S, F]
      rw [← he]
      exact ind.indepFun_finsetSum_of_notMem hm hi
    have iy (p : ℕ) : Integrable (fun x => F i x ^ p) P := by
      unfold P
      exact int_pow (hm i) (fun x => hb (x i)) p
    have iz (p : ℕ) : Integrable (fun x => (S x + F i x) ^ p) P := by
      simpa only [S, F, Finset.sum_insert hi, add_comm] using int_total (μ := μ) hg hb (insert i s) p
    have hy0 : (∫ x, F i x ∂P) = 0 := (coordinate_integral i hg).trans h0
    have hy2 : (∫ x, F i x ^ 2 ∂P) ≤ V :=
      (coordinate_integral (μ := μ) (g := fun t => g t ^ 2) i (by fun_prop)).trans_le h2
    have hy4 : (∫ x, F i x ^ 4 ∂P) ≤ d :=
      (coordinate_integral (μ := μ) (g := fun t => g t ^ 4) i (by fun_prop)).trans_le h4
    obtain ⟨e2, e4⟩ := add_moments hind hS (hm i) (int_total hg hb s) iy iz hy0
    have hxy := mul_le_mul ih.1 hy2 (integral_nonneg fun x => sq_nonneg (F i x))
      (by positivity : 0 ≤ (s.card : ℝ) * V)
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    simp_rw [add_comm (g _)]
    constructor
    · exact e2.trans_le ((add_le_add ih.1 hy2).trans_eq (by ring))
    · refine e4.trans ?_
      linarith only [ih.2, hy4, hxy, sq_nonneg V]

private def budget (d : ℕ) (e : ℝ) : ℝ := 1 + (d : ℝ) ^ 2 * e ^ 4

private theorem budget_one (d : ℕ) (e : ℝ) : 1 ≤ budget d e := by
  unfold budget
  exact le_add_of_nonneg_right (by positivity)

private theorem budget_quad (d : ℕ) (e : ℝ) : d * e ^ 2 ≤ budget d e := by
  unfold budget
  linarith only [sq_nonneg ((d : ℝ) * e ^ 2 - 1 / 2)]

private theorem Scale.pow_le (h : Scale d a l) {p : ℕ} (hp : p ≤ 8) : a ^ p ≤ d :=
  (pow_le_pow_right₀ (by linarith [h.large] : 1 ≤ a) hp).trans_eq h.dim

private theorem variance_scale (h : Scale d a l) (e : ℝ) :
    4 * (1 + a * e) * l ≤ 8 * l * budget d e ∧
    (4 * (1 + a * e) * l) ^ 2 ≤ 64 * l ^ 2 * budget d e := by
  have hh : (a * e) ^ 2 ≤ budget d e := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (h.pow_le (by decide : 2 ≤ 8)) (sq_nonneg e)).trans
      (budget_quad d e)
  have h1 : 1 + a * e ≤ 2 * budget d e := by
    linarith only [hh, budget_one d e, sq_nonneg (a * e - 1)]
  have h2 : (1 + a * e) ^ 2 ≤ 4 * budget d e := by
    linarith only [hh, budget_one d e, sq_nonneg (a * e - 1)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h1 h.lp.le]
  · linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg l)]

/-- Outside the central band, `4 a² e² ≥ 1` pays for the extra logarithm
in the second moment. The fourth moment uses the wider bias bound throughout. -/
private theorem bias_scale (h : Scale d a l) (n : Near b c e) (hb : 0 < b) (hc : 0 < c) :
    d * bias a l b c ^ 2 ≤ 256 * l * budget d e ∧
    (d : ℝ) ^ 2 * bias a l b c ^ 4 ≤ 4096 * l ^ 4 * budget d e := by
  obtain ⟨hall, hsmall⟩ := bias_bounds h n hb hc
  have ha := h.ap
  have hl := h.lp
  have hd := h.dp
  have hT : 0 ≤ budget d e := zero_le_one.trans (budget_one d e)
  constructor
  · by_cases ht : e ≤ 1 / (2 * a)
    · have h2 := pow_le_pow_left₀ (abs_nonneg _) (hsmall ht) 2
      rw [sq_abs] at h2
      linarith only [mul_le_mul_of_nonneg_left h2 hd.le, budget_quad d e, hT,
        mul_le_mul_of_nonneg_right h.lower hT]
    · have hq : 1 ≤ 4 * a ^ 2 * e ^ 2 := by
        have hg := (div_le_iff₀ (by positivity : 0 < 2 * a)).mp (le_of_not_ge ht)
        linarith only [pow_le_pow_left₀ zero_le_one hg 2]
      have hh : l ≤ 4 * d * e ^ 2 := by
        linarith only [h.la, mul_le_mul_of_nonneg_left hq ha.le,
          mul_le_mul_of_nonneg_right (h.pow_le (by decide : 3 ≤ 8)) (sq_nonneg e)]
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hall 2
      rw [sq_abs] at h2
      unfold budget
      linarith only [mul_le_mul_of_nonneg_left h2 hd.le, hl,
        mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ d * e ^ 2 * l)]
  · have h4 := pow_le_pow_left₀ (abs_nonneg _) hall 4
    rw [Even.pow_abs (by norm_num : Even 4)] at h4
    unfold budget
    linarith only [mul_le_mul_of_nonneg_left h4 (sq_nonneg (d : ℝ)),
      show 0 ≤ l ^ 4 by positivity]

private def total (d : ℕ) (a b c : ℝ) (x : Fin d → ℝ) := ∑ i, noise a b c (x i)

private theorem total_bounds (h : Scale d a l) (n : Near b c e) (hb : 0 < b) (hc : 0 < c) :
    (∀ p : ℕ, Integrable (fun x => total d a b c x ^ p) (law d b c)) ∧
    (∫ x, total d a b c x ^ 2 ∂law d b c) ≤ 8 * d * l * budget d e ∧
    (∫ x, total d a b c x ^ 4 ∂law d b c) ≤
      259 * (d : ℝ) ^ 2 * l ^ 2 * budget d e := by
  have := probability hb hc
  obtain ⟨hbnd, h0, h2⟩ := centered h n hb hc
  have hm : Measurable (noise a b c) := (measurable_score a).sub measurable_const
  have h4 : (∫ u, noise a b c u ^ 4 ∂marginal b c) ≤ d := by
    refine (integral_mono (int_pow hm hbnd 4) (integrable_const ((d : ℝ))) ?_).trans_eq ?_
    · intro u
      calc
        _ = |noise a b c u| ^ 4 := (Even.pow_abs (by norm_num : Even 4) _).symm
        _ ≤ a ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (hbnd u) _
        _ ≤ _ := h.pow_le (by decide)
    · rw [integral_const, probReal_univ, one_smul]
  have hh := sum_moments hm hbnd h0 h2 h4 Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hh
  obtain ⟨hv, hv2⟩ := variance_scale h e
  refine ⟨int_total (μ := marginal b c) hm hbnd Finset.univ, hh.1.trans ?_, hh.2.trans ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hv h.dp.le]
  · have h1 : 1 ≤ l ^ 2 * budget d e :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.lower) (budget_one d e)
    linarith only [mul_le_mul_of_nonneg_left hv2 (sq_nonneg (d : ℝ)),
      mul_le_mul_of_nonneg_left h1 (sq_nonneg (d : ℝ))]

private theorem clip_le {r : ℝ} (hr : r ∈ Icc (7 / 8 : ℝ) (9 / 8)) (y : ℝ) :
    |clip y - r| ≤ |y - r| := by
  obtain ⟨hl, hu⟩ := hr
  have h1 := le_abs_self (y - r)
  have h2 := neg_le_abs (y - r)
  rw [abs_le]
  simp only [clip, max_def, min_def]
  split_ifs <;> constructor <;> linarith

private theorem error_le (h : Scale d (root d) l) (n : Near b c e) (x : Fin d → ℝ) :
    |(d * l) * (estimate d x - Scalar.R b c)| ≤
      |total d (root d) b c x| + |d * bias (root d) l b c| := by
  let a := root d
  let y := 1 + (((∑ i, score a (x i)) / d) / 2 - (1 / 2 - 1 / a)) / l
  have he : estimate d x = clip y := by
    unfold y a
    rw [← h.span]
    rfl
  have hr : Scalar.R b c ∈ Icc (7 / 8 : ℝ) (9 / 8) := by
    obtain ⟨h1, h2⟩ := abs_le.mp n.r
    constructor <;> linarith [n.small]
  have hd := h.dp
  have hl := h.lp
  have hy : (d * l) * (y - Scalar.R b c) =
      total d a b c x / 2 + d * bias a l b c := by
    simp only [y, total, noise, bias, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [he, abs_mul]
  refine (mul_le_mul_of_nonneg_left (clip_le hr y) (abs_nonneg _)).trans ?_
  rw [← abs_mul, hy]
  refine (abs_add_le ..).trans (add_le_add_left ?_ _)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  change |total d a b c x| / 2 ≤ |total d a b c x|
  linarith [abs_nonneg (total d a b c x)]

private theorem power_bounds {x y z : ℝ} (h : |x| ≤ |y| + |z|) :
    x ^ 2 ≤ 2 * (y ^ 2 + z ^ 2) ∧ x ^ 4 ≤ 8 * (y ^ 4 + z ^ 4) := by
  have h2 : x ^ 2 ≤ 2 * (y ^ 2 + z ^ 2) := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) h 2
    have hs := sq_nonneg (|y| - |z|)
    rw [add_sq, sq_abs, sq_abs, sq_abs] at ht
    rw [sub_sq, sq_abs, sq_abs] at hs
    linarith only [ht, hs]
  refine ⟨h2, ?_⟩
  linarith only [pow_le_pow_left₀ (sq_nonneg _) h2 2, sq_nonneg (y ^ 2 - z ^ 2)]

private theorem integrate_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g f : Ω → ℝ} {p : ℕ} {K A B : ℝ} (hp : Even p)
    (hi : Integrable (fun x => g x ^ p) μ)
    (h : ∀ x, (A * f x) ^ p ≤ K * (g x ^ p + B ^ p)) :
    A ^ p * (∫ x, f x ^ p ∂μ) ≤ K * ((∫ x, g x ^ p ∂μ) + B ^ p) := by
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg ?_
    ((hi.fun_add (integrable_const (B ^ p))).const_mul K) ?_).trans_eq ?_
  · exact ae_of_all _ fun x => mul_nonneg (hp.pow_nonneg _) (hp.pow_nonneg _)
  · exact ae_of_all _ fun x => by simpa only [mul_pow] using h x
  · rw [integral_const_mul, integral_add hi (integrable_const _), integral_const,
      probReal_univ, one_smul]

/-- The variance and calibration bias after projection, for widths close to one. -/
private theorem near_risk (h : Scale d (root d) l) (n : Near b c e) (hb : 0 < b) (hc : 0 < c) :
    d * log d * (∫ x, (estimate d x - Scalar.R b c) ^ 2 ∂law d b c) ≤ 10 ^ 5 * budget d e ∧
    (d : ℝ) ^ 2 * (∫ x, (estimate d x - Scalar.R b c) ^ 4 ∂law d b c) ≤
      10 ^ 5 * budget d e := by
  have := law_probability d hb hc
  obtain ⟨hi, h2, h4⟩ := total_bounds h n hb hc
  obtain ⟨hb2, hb4⟩ := bias_scale h n hb hc
  have hd := h.dp
  have hl := h.lp
  have hT : 0 ≤ budget d e := zero_le_one.trans (budget_one d e)
  let f := fun x => estimate d x - Scalar.R b c
  constructor
  · have hi2 := integrate_bound (f := f) (by norm_num : Even 2) (hi 2)
      (fun x => (power_bounds (error_le h n x)).1)
    have hs : d * l * (∫ x, f x ^ 2 ∂law d b c) ≤ 528 * budget d e := by
      apply le_of_mul_le_mul_left _ (show 0 < d * l by positivity)
      linarith only [hi2, h2, mul_le_mul_of_nonneg_left hb2 hd.le]
    have hn : 0 ≤ (d : ℝ) * (∫ x, f x ^ 2 ∂law d b c) :=
      mul_nonneg hd.le (integral_nonneg fun x => sq_nonneg (f x))
    change d * log d * (∫ x, f x ^ 2 ∂law d b c) ≤ _
    linarith only [hs, mul_le_mul_of_nonneg_right h.log_le hn, hT]
  · have hi4 := integrate_bound (f := f) (by norm_num : Even 4) (hi 4)
      (fun x => (power_bounds (error_le h n x)).2)
    have hh := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ h.lower (by decide : 2 ≤ 4))
      (mul_nonneg (sq_nonneg (d : ℝ)) hT)
    change (d : ℝ) ^ 2 * (∫ x, f x ^ 4 ∂law d b c) ≤ _
    apply le_of_mul_le_mul_left _ (show 0 < (d : ℝ) ^ 2 * l ^ 4 by positivity)
    linarith only [hi4, h4, mul_le_mul_of_nonneg_left hb4 (sq_nonneg (d : ℝ)), hh,
      show 0 ≤ (d : ℝ) ^ 2 * l ^ 4 * budget d e by positivity]

/-- Beyond the fixed projection interval, the error is at most twice the larger
width deviation. This controls both losses even with no upper bound on the widths. -/
private theorem far_risk (h : Scale d a l) (he : 1 / 8 ≤ e)
    (h1 : |b - 1| ≤ e) (h2 : |c - 1| ≤ e) (hb : 0 < b) (hc : 0 < c) :
    d * log d * (∫ x, (estimate d x - Scalar.R b c) ^ 2 ∂law d b c) ≤ 10 ^ 5 * budget d e ∧
    (d : ℝ) ^ 2 * (∫ x, (estimate d x - Scalar.R b c) ^ 4 ∂law d b c) ≤
      10 ^ 5 * budget d e := by
  have := law_probability d hb hc
  have hd := h.dp
  have ht (x : Fin d → ℝ) : |estimate d x - Scalar.R b c| ≤ 2 * e := by
    obtain ⟨hr, hr'⟩ := abs_le.mp (radius_le h1 h2)
    obtain ⟨hx, hx'⟩ := estimate_mem d x
    rw [abs_le]
    constructor <;> linarith
  have hi (p : ℕ) (hp : Even p) :
      (∫ x, (estimate d x - Scalar.R b c) ^ p ∂law d b c) ≤ (2 * e) ^ p := by
    refine (integral_mono_of_nonneg (ae_of_all _ (fun _ => hp.pow_nonneg _))
      (integrable_const ((2 * e) ^ p)) (ae_of_all _ ?_)).trans_eq ?_
    · intro x
      rw [← hp.pow_abs (estimate d x - Scalar.R b c)]
      exact pow_le_pow_left₀ (abs_nonneg _) (ht x) _
    · rw [integral_const, probReal_univ, one_smul]
  unfold budget
  have hn : 0 ≤ (d : ℝ) ^ 2 * e ^ 4 := by positivity
  constructor
  · have hl : d * log d ≤ (d : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hd]) hd.le
    refine (mul_le_mul_of_nonneg_right hl (integral_nonneg fun _ => sq_nonneg _)).trans ?_
    have he' : (2 * e) ^ 2 ≤ 256 * e ^ 4 := by
      linarith only [mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) he 2) (sq_nonneg e)]
    linarith only [mul_le_mul_of_nonneg_left ((hi 2 (by norm_num)).trans he')
      (sq_nonneg (d : ℝ)), hn]
  · linarith only [mul_le_mul_of_nonneg_left (hi 4 (by norm_num)) (sq_nonneg (d : ℝ)), hn]

/-- The same constant works for all positive widths, with no dependence on `k`. -/
private theorem uniform_risk :
    ∀ᶠ d : ℕ in atTop, ∀ b c : ℝ, 0 < b → 0 < c →
      d * log d * (∫ x, (estimate d x - Scalar.R b c) ^ 2 ∂law d b c) ≤
        10 ^ 5 * (1 + (d : ℝ) ^ 2 * ((b - 1) ^ 4 + (c - 1) ^ 4)) ∧
      (d : ℝ) ^ 2 * (∫ x, (estimate d x - Scalar.R b c) ^ 4 ∂law d b c) ≤
        10 ^ 5 * (1 + (d : ℝ) ^ 2 * ((b - 1) ^ 4 + (c - 1) ^ 4)) := by
  filter_upwards [eventually_scale] with d h b c hb hc
  let e := max |b - 1| |c - 1|
  have h1 : |b - 1| ≤ e := le_max_left _ _
  have h2 : |c - 1| ≤ e := le_max_right _ _
  have he : e ^ 4 ≤ (b - 1) ^ 4 + (c - 1) ^ 4 := by
    unfold e
    rcases le_total |b - 1| |c - 1| with hbc | hcb
    · rw [max_eq_right hbc, Even.pow_abs (by norm_num : Even 4)]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left hcb, Even.pow_abs (by norm_num : Even 4)]
      exact le_add_of_nonneg_right (by positivity)
  have hT : 10 ^ 5 * budget d e ≤
      10 ^ 5 * (1 + (d : ℝ) ^ 2 * ((b - 1) ^ 4 + (c - 1) ^ 4)) := by
    unfold budget
    gcongr
  by_cases hs : e ≤ 1 / 8
  · obtain ⟨hv, hw⟩ := near_risk h ⟨h1, h2, hs⟩ hb hc
    exact ⟨hv.trans hT, hw.trans hT⟩
  · obtain ⟨hv, hw⟩ := far_risk h (le_of_not_ge hs) h1 h2 hb hc
    exact ⟨hv.trans hT, hw.trans hT⟩

/-- For fixed `k`, the squared error times `d log d` is controlled by the fourth
powers of the width deviations, uniformly for positive widths at most `k`. -/
theorem second_moment (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ b c : ℝ, 0 < b → b ≤ k → 0 < c → c ≤ k →
      d * Real.log d * (∫ x, (estimate d x - Scalar.R b c) ^ 2 ∂law d b c) ≤
        C * (1 + (d : ℝ) ^ 2 * ((b - 1) ^ 4 + (c - 1) ^ 4)) := by
  refine ⟨10 ^ 5, by norm_num, ?_⟩
  filter_upwards [uniform_risk] with d h b c hb _ hc _
  exact (h b c hb hc).1

/-- For fixed `k`, the fourth moment times `d²` has the same fourth-power
width penalty, uniformly for positive widths at most `k`. -/
theorem fourth_moment (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ b c : ℝ, 0 < b → b ≤ k → 0 < c → c ≤ k →
      (d : ℝ) ^ 2 * (∫ x, (estimate d x - Scalar.R b c) ^ 4 ∂law d b c) ≤
        C * (1 + (d : ℝ) ^ 2 * ((b - 1) ^ 4 + (c - 1) ^ 4)) := by
  refine ⟨10 ^ 5, by norm_num, ?_⟩
  filter_upwards [uniform_risk] with d h b c hb _ hc _
  exact (h b c hb hc).2

end BlockMax.BlockEstimator
