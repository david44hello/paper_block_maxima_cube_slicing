-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.SecantTaylor
public import BlockMax.Retain

@[expose] public section
noncomputable section

namespace BlockMax.SmoothExp

/-!
The product density on the nonnegative orthant is a polynomial in the rates times
a Laplace weight. Around any positive `r`, use the weight at `r / 4` to dominate the
first derivative. The differentiated test is again integrable at every positive
rate, so iteration gives all finite orders of smoothness.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

variable {k : ℕ} {l : Fin k → ℕ} {M r : Radii k} {f : Point l → ℝ} {B : ℝ}

/-- Independent exponential observations, with rate `r i / M i` throughout block `i`. -/
def law (l : Fin k → ℕ) (M r : Radii k) : Measure (Point l) :=
  Measure.pi (fun a : Coord l => expMeasure (r a.1 / M a.1))

/-- The expectation of a batch test at radii `r`. -/
def g (M : Radii k) (f : Point l → ℝ) (r : Radii k) : ℝ :=
  ∫ u, f u ∂law l M r

/-- Positive scales and radii make the batch law a probability measure. -/
theorem probability_law (l : Fin k → ℕ) (hM : ∀ i, 0 < M i) (hr : ∀ i, 0 < r i) :
    IsProbabilityMeasure (law l M r) := by
  let : ∀ a : Coord l, IsProbabilityMeasure (expMeasure (r a.1 / M a.1)) :=
    fun a => isProbabilityMeasure_expMeasure (div_pos (hr a.1) (hM a.1))
  unfold law
  infer_instance

private abbrev halfLine : Measure ℝ := volume.restrict (Set.Ici 0)

private abbrev base (l : Fin k → ℕ) : Measure (Point l) :=
  Measure.pi (fun _ : Coord l => halfLine)

private lemma base_nonneg (l : Fin k → ℕ) :
    ∀ᵐ u ∂base l, ∀ a, 0 ≤ u a := by
  unfold base halfLine
  rw [← Measure.restrict_pi_pi]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi (fun _ => measurableSet_Ici))]
    with u hu a using hu a (Set.mem_univ a)

private lemma integrable_exp {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => Real.exp (-(t * x))) halfLine := by
  change IntegrableOn _ (Set.Ici 0) volume
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) 0

/-- Taking the positive part matches `expMeasure` even outside the positive orthant. -/
private def density (t x : ℝ) : ℝ := max t 0 * Real.exp (-(t * x))

private lemma density_nonneg (t x : ℝ) : 0 ≤ density t x :=
  mul_nonneg (le_max_right _ _) (Real.exp_pos _).le

private lemma exp_eq {t : ℝ} :
    expMeasure t = halfLine.withDensity (fun x => ENNReal.ofReal (density t x)) := by
  unfold halfLine
  rw [← withDensity_indicator measurableSet_Ici]
  change volume.withDensity (exponentialPDF t) = _
  congr 1
  funext x
  by_cases hx : 0 ≤ x
  · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hx), exponentialPDF_of_nonneg hx, density]
    rcases le_total 0 t with ht | ht
    · rw [max_eq_left ht]
    · rw [max_eq_right ht, zero_mul,
        ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ht (Real.exp_pos _).le),
        ENNReal.ofReal_zero]
  · rw [Set.indicator_of_notMem (mt Set.mem_Ici.mp hx), exponentialPDF_of_neg (lt_of_not_ge hx)]

/-- On measurable rectangles the product density factors into one-dimensional integrals. -/
private lemma pi_exp_density {ι : Type} [Fintype ι] (t : ι → ℝ) :
    Measure.pi (fun i => expMeasure (t i)) =
      (Measure.pi (fun _ : ι => halfLine)).withDensity
        (fun u => ENNReal.ofReal (∏ i, density (t i) (u i))) := by
  let p (i : ι) := density (t i)
  have hp (i : ι) : Integrable (p i) halfLine := by
    rcases lt_or_ge 0 (t i) with ht | ht
    · exact (integrable_exp ht).const_mul _
    · unfold p density
      simp [max_eq_right ht]
  have hn (i : ι) (x : ℝ) : 0 ≤ p i x := density_nonneg _ _
  let : ∀ i, IsFiniteMeasure (expMeasure (t i)) := by
    intro i
    rw [exp_eq]
    exact isFiniteMeasure_withDensity_ofReal (hp i).hasFiniteIntegral
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have hps (i : ι) : Integrable (p i) (halfLine.restrict (s i)) := (hp i).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hps)
    (Eventually.of_forall fun u => Finset.prod_nonneg fun i _ => hn i (u i)),
    integral_fintype_prod_eq_prod p, ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg (hn i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [exp_eq, withDensity_apply _ (hs i),
    ofReal_integral_eq_lintegral_ofReal (hps i) (Eventually.of_forall (hn i))]

private lemma g_density (M r : Radii k) (f : Point l → ℝ) :
    g M f r = ∫ u, (∏ a : Coord l, density (r a.1 / M a.1) (u a)) * f u ∂base l := by
  have hmeas : Measurable (fun u : Point l =>
      ∏ a : Coord l, density (r a.1 / M a.1) (u a)) := by unfold density; fun_prop
  rw [g, law, pi_exp_density, integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal, smul_eq_mul]
  exact Finset.prod_nonneg fun _ _ => density_nonneg _ _

/-- For a measurable test the product-law mean is measurable on the whole radius space. -/
theorem measurable_g (M : Radii k) (hf : Measurable f) : Measurable (g M f) := by
  rw [show g M f = _ from funext (fun r => g_density M r f)]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry density
  fun_prop

private def stat (M : Radii k) (u : Point l) : Radii k →L[ℝ] ℝ :=
  ∑ i, ((∑ j, u ⟨i, j⟩) / M i) • (ContinuousLinearMap.proj i : Radii k →L[ℝ] ℝ)

private def weight (M r : Radii k) (u : Point l) : ℝ :=
  Real.exp (-(stat M u r))

private def factor (l : Fin k → ℕ) (M r : Radii k) : ℝ :=
  ∏ a : Coord l, r a.1 / M a.1

private lemma stat_apply (M : Radii k) (u : Point l) (r : Radii k) :
    stat M u r = ∑ i, ((∑ j, u ⟨i, j⟩) / M i) * r i := by
  simp [stat]

private lemma weight_prod (M r : Radii k) (u : Point l) :
    weight M r u = ∏ a : Coord l, Real.exp (-(r a.1 / M a.1 * u a)) := by
  rw [weight, stat_apply, ← Real.exp_sum, Finset.sum_neg_distrib, Fintype.sum_sigma,
    Real.exp_eq_exp, neg_inj]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← Finset.mul_sum]
  ring

private lemma weight_int (l : Fin k → ℕ) (hM : ∀ i, 0 < M i) (hr : ∀ i, 0 < r i) :
    Integrable (weight (l := l) M r) (base l) := by
  simp_rw [show weight (l := l) M r = _ from funext (weight_prod (l := l) M r)]
  exact Integrable.fintype_prod (μ := fun _ : Coord l => halfLine)
    (f := fun a x => Real.exp (-(r a.1 / M a.1 * x)))
    (fun a => integrable_exp (div_pos (hr a.1) (hM a.1)))

private def laplace (M : Radii k) (f : Point l → ℝ) (r : Radii k) : ℝ :=
  ∫ u, weight M r u * f u ∂base l

private lemma g_eq (hM : ∀ i, 0 < M i) (hr : ∀ i, 0 < r i) (f : Point l → ℝ) :
    g M f r = factor l M r * laplace M f r := by
  have ht (i : Fin k) : 0 ≤ r i / M i := (div_pos (hr i) (hM i)).le
  rw [g_density, laplace, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [density, max_eq_left (ht _), Finset.prod_mul_distrib, factor, weight_prod, mul_assoc]

private lemma stat_cont (M : Radii k) (l : Fin k → ℕ) :
    Continuous (stat (l := l) M) := by
  unfold stat
  fun_prop

private lemma stat_mono (hM : ∀ i, 0 < M i) {u : Point l} (hu : ∀ a, 0 ≤ u a) :
    Monotone (stat M u) := by
  intro x y h
  rw [stat_apply, stat_apply]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i)
    (div_nonneg (Finset.sum_nonneg fun _ _ => hu _) (hM i).le)

/-- Each nonnegative coefficient is controlled by the exponential at positive radii. -/
private lemma stat_bound (hM : ∀ i, 0 < M i) {b : Radii k} (hb : ∀ i, 0 < b i)
    {u : Point l} (hu : ∀ a, 0 ≤ u a) :
    ‖stat M u‖ ≤ (∑ i, (b i)⁻¹) * Real.exp (stat M u b) := by
  rw [stat_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hpos (i : Fin k) : 0 ≤ (∑ j, u ⟨i, j⟩) / M i :=
    div_nonneg (Finset.sum_nonneg fun _ _ => hu _) (hM i).le
  have hp : ‖(ContinuousLinearMap.proj i : Radii k →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simpa only [one_mul, ContinuousLinearMap.proj_apply] using norm_le_pi_norm v i
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hpos i)]
  refine (mul_le_of_le_one_right (hpos i) hp).trans ?_
  rw [le_inv_mul_iff₀ (hb i), mul_comm]
  refine (Finset.single_le_sum (f := fun a => ((∑ j, u ⟨a, j⟩) / M a) * b a)
    (fun a _ => mul_nonneg (hpos a) (hb a).le) hi).trans ?_
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

/-- Absolute integrability against every strictly positive rate vector. -/
private def LaplaceIntegrable (M : Radii k) (f : Point l → ℝ) : Prop :=
  ∀ r : Radii k, (∀ i, 0 < r i) → Integrable (fun u => weight M r u * f u) (base l)

private lemma of_bounded (hM : ∀ i, 0 < M i) (hf : Measurable f) (hB : ∀ u, |f u| ≤ B) :
    LaplaceIntegrable M f := by
  intro r hr
  have hw := weight_int l hM hr
  refine (hw.norm.mul_const B).mono' (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun u => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using hB u) (norm_nonneg _)

private def gradient (M : Radii k) (f : Point l → ℝ) (r : Radii k) (u : Point l) :
    Radii k →L[ℝ] ℝ :=
  (weight M r u * f u) • (-stat M u)

private lemma gradient_meas (hf : LaplaceIntegrable M f) (hr : ∀ i, 0 < r i) :
    AEStronglyMeasurable (gradient M f r) (base l) :=
  (hf r hr).aestronglyMeasurable.smul (stat_cont M l).neg.aestronglyMeasurable

/-- At rates above twice `b`, the extra exponential decay absorbs the derivative. -/
private lemma gradient_bound (hM : ∀ i, 0 < M i) (f : Point l → ℝ) {b : Radii k}
    (hb : ∀ i, 0 < b i) {u : Point l} (hu : ∀ a, 0 ≤ u a) (hx : b + b ≤ r) :
    ‖gradient M f r u‖ ≤ (∑ i, (b i)⁻¹) * ‖weight M b u * f u‖ := by
  have hm := stat_mono hM hu hx
  rw [map_add] at hm
  have hdec : weight M r u * Real.exp (stat M u b) ≤ weight M b u := by
    rw [weight, weight, ← Real.exp_add, Real.exp_le_exp]
    linarith
  have hc : 0 ≤ ∑ i, (b i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.mpr (hb i)).le
  rw [gradient, norm_smul, norm_neg, norm_mul, norm_mul,
    Real.norm_of_nonneg (show 0 ≤ weight M r u from (Real.exp_pos _).le),
    Real.norm_of_nonneg (show 0 ≤ weight M b u from (Real.exp_pos _).le)]
  calc
    _ ≤ weight M r u * ‖f u‖ * ((∑ i, (b i)⁻¹) * Real.exp (stat M u b)) :=
      mul_le_mul_of_nonneg_left (stat_bound hM hb hu)
        (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    _ = (∑ i, (b i)⁻¹) * ((weight M r u * Real.exp (stat M u b)) * ‖f u‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hdec (norm_nonneg _)) hc

private lemma gradient_int (hM : ∀ i, 0 < M i) (hf : LaplaceIntegrable M f)
    (hr : ∀ i, 0 < r i) : Integrable (gradient M f r) (base l) := by
  let b : Radii k := fun i => r i / 2
  have hb : ∀ i, 0 < b i := fun i => half_pos (hr i)
  refine ((hf b hb).norm.const_mul (∑ i, (b i)⁻¹)).mono' (gradient_meas hf hr) ?_
  filter_upwards [base_nonneg l] with u hu
  exact gradient_bound hM f hb hu (fun i => (add_halves (r i)).le)

/-- A fixed slower exponential weight dominates the differential on a neighborhood of `r`. -/
private lemma hasFDerivAt_laplace (hM : ∀ i, 0 < M i) (hf : LaplaceIntegrable M f)
    (hr : ∀ i, 0 < r i) :
    HasFDerivAt (laplace M f) (∫ u, gradient M f r u ∂base l) r := by
  let b : Radii k := fun i => r i / 4
  have hb : ∀ i, 0 < b i := fun i => div_pos (hr i) (by norm_num)
  have hs : {x : Radii k | b + b ≤ x} ∈ 𝓝 r := by
    have hopen : IsOpen {x : Radii k | ∀ i, b i + b i < x i} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    refine Filter.mem_of_superset (hopen.mem_nhds ?_) (fun x hx i => (hx i).le)
    intro i
    dsimp [b]
    linarith [hr i]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x u => weight M x u * f u) (F' := gradient M f) hs ?_ (hf r hr)
    (gradient_meas hf hr) ?_ ((hf b hb).norm.const_mul (∑ i, (b i)⁻¹)) ?_
  · filter_upwards [SecantTaylor.isOpen_positive.mem_nhds hr] with x hx using
      (hf x hx).aestronglyMeasurable
  · filter_upwards [base_nonneg l] with u hu x hx using gradient_bound hM f hb hu hx
  · refine Eventually.of_forall fun u x _ => ?_
    rw [gradient, mul_comm, ← smul_smul]
    exact ((stat M u).hasFDerivAt (x := x)).neg.exp.mul_const (f u)

private def directional (M : Radii k) (f : Point l → ℝ) (v : Radii k) (u : Point l) : ℝ :=
  f u * (-stat M u v)

private lemma gradient_apply (M r v : Radii k) (f : Point l → ℝ) (u : Point l) :
    gradient M f r u v = weight M r u * directional M f v u := by
  simp [gradient, directional, mul_assoc]

private lemma directional_int (hM : ∀ i, 0 < M i) (hf : LaplaceIntegrable M f) (v : Radii k) :
    LaplaceIntegrable M (directional M f v) := by
  intro r hr
  have h := (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp (gradient_int hM hf hr)
  change Integrable (fun u => gradient M f r u v) (base l) at h
  simpa only [gradient_apply] using h

private lemma differential_laplace (hM : ∀ i, 0 < M i) (hf : LaplaceIntegrable M f)
    (hr : ∀ i, 0 < r i) (v : Radii k) :
    fderiv ℝ (laplace M f) r v = laplace M (directional M f v) r := by
  rw [(hasFDerivAt_laplace hM hf hr).fderiv, ContinuousLinearMap.integral_apply
    (gradient_int hM hf hr)]
  simp only [gradient_apply, laplace]

/-- Differentiation in any fixed direction preserves absolute integrability at every rate. -/
private lemma contDiffOn_laplace (hM : ∀ i, 0 < M i) (hf : LaplaceIntegrable M f) (n : ℕ) :
    ContDiffOn ℝ n (laplace M f) {x | ∀ i, 0 < x i} := by
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun _ hr => (hasFDerivAt_laplace hM hf hr).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen SecantTaylor.isOpen_positive]
    refine ⟨fun _ hr => (hasFDerivAt_laplace hM hf hr).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, contDiffOn_clm_apply.mpr fun v => ?_⟩
    exact (ih (directional_int hM hf v)).congr fun _ hr => differential_laplace hM hf hr v

private lemma contDiff_factor (l : Fin k → ℕ) (M : Radii k) (n : ℕ) :
    ContDiff ℝ n (factor l M) := by
  unfold factor
  fun_prop

/-- Positive scales and a bounded measurable test give smoothness of every finite order. -/
theorem contDiffOn_g_nat (hM : ∀ i, 0 < M i) (hf : Measurable f) (hB : ∀ u, |f u| ≤ B)
    (n : ℕ) : ContDiffOn ℝ n (g M f) {x | ∀ i, 0 < x i} := by
  refine ((contDiff_factor l M n).contDiffOn.mul
    (contDiffOn_laplace hM (of_bounded hM hf hB) n)).congr ?_
  exact fun _ hr => g_eq hM hr f

/-- A bounded measurable batch test at positive scales has a C² mean on the open orthant. -/
theorem contDiffOn_g (hM : ∀ i, 0 < M i) (hf : Measurable f) (hB : ∀ u, |f u| ≤ B) :
    ContDiffOn ℝ 2 (g M f) {x | ∀ i, 0 < x i} := by
  simpa using contDiffOn_g_nat hM hf hB 2

/-- An absolute test bound is preserved under the batch law at positive radii and scales. -/
theorem abs_g_le (hM : ∀ i, 0 < M i) (hB : ∀ u, |f u| ≤ B) (hr : ∀ i, 0 < r i) :
    |g M f r| ≤ B := by
  let := probability_law l hM hr
  rw [g, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const B)
    (Eventually.of_forall fun u => ?_)).trans ?_
  · simpa using hB u
  · simp

/-- The logarithmic derivative of the product of rates counts the observations in a block. -/
private lemma D_factor (l : Fin k → ℕ) (M r : Radii k) (i : Fin k) :
    SecantTaylor.D (factor l M) r i = (l i : ℝ) * factor l M r := by
  classical
  let p (a : Coord l) (x : Radii k) := x a.1 / M a.1
  let dp (a : Coord l) : Radii k →L[ℝ] ℝ :=
    (M a.1)⁻¹ • (ContinuousLinearMap.proj a.1 : Radii k →L[ℝ] ℝ)
  have hp (a : Coord l) : HasFDerivAt (p a) (dp a) r := by
    simp only [p, dp, div_eq_mul_inv]
    exact (ContinuousLinearMap.proj a.1 : Radii k →L[ℝ] ℝ).hasFDerivAt.mul_const _
  have hd := HasFDerivAt.finsetProd (u := Finset.univ) (fun a _ => hp a)
  change r i * fderiv ℝ (fun x => ∏ a, p a x) r (Pi.single i 1) = _
  rw [hd.fderiv]
  simp only [sum_apply, dp, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Finset.mul_sum]
  trans ∑ a : Coord l, if a.1 = i then factor l M r else 0
  · refine Finset.sum_congr rfl fun a ha => ?_
    by_cases h : a.1 = i
    · rw [ite_eq_left h, ← h, Pi.single_eq_same]
      change _ = ∏ b, p b r
      rw [← Finset.prod_erase_mul _ _ ha]
      simp only [p, div_eq_mul_inv]
      ring
    · rw [ite_eq_right h, Pi.single_eq_of_ne h]
      ring
  · rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp

private lemma D_eq_laplace (hM : ∀ i, 0 < M i) (hf : LaplaceIntegrable M f)
    (hr : ∀ i, 0 < r i) (i : Fin k) :
    SecantTaylor.D (g M f) r i =
      factor l M r * ((l i : ℝ) * laplace M f r +
        r i * laplace M (directional M f (Pi.single i 1)) r) := by
  have hz : DifferentiableAt ℝ (factor l M) r :=
    (contDiff_factor l M 1).differentiable (by simp) r
  have hL := (hasFDerivAt_laplace hM hf hr).differentiableAt
  have he : g M f =ᶠ[𝓝 r] fun x => factor l M x * laplace M f x := by
    filter_upwards [SecantTaylor.isOpen_positive.mem_nhds hr] with x hx using g_eq hM hx f
  have hd := (hz.hasFDerivAt.fun_mul hL.hasFDerivAt).congr_of_eventuallyEq he
  have hc := D_factor l M r i
  unfold SecantTaylor.D at hc ⊢
  rw [hd.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    differential_laplace hM hf hr]
  linear_combination laplace M f r * hc

private lemma stat_single (M : Radii k) (u : Point l) (i : Fin k) :
    stat M u (Pi.single i 1) = (∑ j, u ⟨i, j⟩) / M i := by
  rw [stat_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, mul_zero]
  · simp

/-- At positive scales and radii, the logarithmic derivative of a bounded measurable
test mean is its expectation against the centered exponential score. -/
theorem D_g (hM : ∀ i, 0 < M i) (hf : Measurable f) (hB : ∀ u, |f u| ≤ B)
    (hr : ∀ i, 0 < r i) (i : Fin k) :
    SecantTaylor.D (g M f) r i =
      ∫ u, f u * ((l i : ℝ) - r i / M i * ∑ j, u ⟨i, j⟩) ∂law l M r := by
  have h := of_bounded hM hf hB
  let v : Radii k := Pi.single i 1
  change _ = g M (fun u => f u * ((l i : ℝ) - r i / M i * ∑ j, u ⟨i, j⟩)) r
  rw [D_eq_laplace hM h hr, g_eq hM hr]
  congr 1
  unfold laplace
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((h r hr).const_mul (l i : ℝ))
      ((directional_int hM h v r hr).const_mul (r i))]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [v, directional, stat_single]
  ring

/-- The block score, in the same scale as the logarithmic derivative. -/
def score (l : Fin k → ℕ) (M r : Radii k) (i : Fin k) (u : Point l) : ℝ :=
  (l i : ℝ) - r i / M i * ∑ j, u ⟨i, j⟩

/-- Under the positive-rate product law the scores are centered and orthogonal,
with variance equal to the block sample count, including zero counts. -/
theorem score_stats (l : Fin k → ℕ) (hM : ∀ i, 0 < M i) (hr : ∀ i, 0 < r i) :
    (∀ i, MemLp (score l M r i) 2 (law l M r)) ∧
    (∀ i, (∫ u, score l M r i u ∂law l M r) = 0) ∧
    (∀ i, Var[score l M r i; law l M r] = l i) ∧
    ∀ i j, i ≠ j → cov[score l M r i, score l M r j; law l M r] = 0 := by
  let := probability_law l hM hr
  let t (a : Coord l) := r a.1 / M a.1
  have ht (a : Coord l) : 0 < t a := div_pos (hr _) (hM _)
  let : ∀ a : Coord l, IsProbabilityMeasure (expMeasure (t a)) :=
    fun a => isProbabilityMeasure_expMeasure (ht a)
  let Z (a : Coord l) (u : Point l) := t a * u a
  have hZ (a : Coord l) : HasLaw (Z a) (expMeasure 1) (law l M r) :=
    Retain.scaled_exponential (ht a)
      (measurePreserving_eval (fun a => expMeasure (t a)) a).hasLaw
  have hi : iIndepFun Z (law l M r) :=
    iIndepFun_pi (μ := fun a => expMeasure (t a)) (X := fun a x => t a * x)
      (fun _ => (measurable_const.mul measurable_id).aemeasurable)
  have he : score l M r = Retain.blockScore l Z := by
    funext i
    exact (Retain.blockScore_mul l (fun i (_ : Point l) => r i / M i) (fun a u => u a) i).symm
  rw [he]
  exact ⟨Retain.blockScore_memLp (fun a => (hZ a).memLp Retain.unitExp_stats.1),
    Retain.blockScore_stats hZ (fun _ _ hne => hi.indepFun hne)⟩

private lemma memLp_test (hM : ∀ i, 0 < M i) (hf : Measurable f) (hB : ∀ u, |f u| ≤ B)
    (hr : ∀ i, 0 < r i) : MemLp f 2 (law l M r) := by
  let := probability_law l hM hr
  exact MemLp.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun u => by simpa using hB u)

/-- For bounded measurable tests at positive rates the score expectation is a covariance. -/
theorem D_g_covariance (hM : ∀ i, 0 < M i) (hf : Measurable f) (hB : ∀ u, |f u| ≤ B)
    (hr : ∀ i, 0 < r i) (i : Fin k) :
    SecantTaylor.D (g M f) r i = cov[f, score l M r i; law l M r] := by
  let := probability_law l hM hr
  obtain ⟨hs, hzero, _⟩ := score_stats l hM hr
  rw [covariance_eq_sub (memLp_test hM hf hB hr) (hs i), hzero i, mul_zero, sub_zero]
  exact D_g hM hf hB hr i

/-- Each squared logarithmic derivative is bounded by the test variance times the block size. -/
theorem D_g_sq_le (hM : ∀ i, 0 < M i) (hf : Measurable f) (hB : ∀ u, |f u| ≤ B)
    (hr : ∀ i, 0 < r i) (i : Fin k) :
    SecantTaylor.D (g M f) r i ^ 2 ≤ Var[f; law l M r] * (l i : ℝ) := by
  let := probability_law l hM hr
  obtain ⟨hs, _, hv, _⟩ := score_stats l hM hr
  rw [D_g_covariance hM hf hB hr, ← hv i]
  exact Retain.covariance_sq_le (memLp_test hM hf hB hr) (hs i)

/-- A uniform test bound gives a uniform derivative bound throughout the open orthant. -/
theorem abs_D_g_le (hM : ∀ i, 0 < M i) (hf : Measurable f) (hB : ∀ u, |f u| ≤ B)
    (hr : ∀ i, 0 < r i) (i : Fin k) :
    |SecantTaylor.D (g M f) r i| ≤ B * Real.sqrt (l i) := by
  let := probability_law l hM hr
  have hnonneg := (abs_nonneg _).trans (hB 0)
  have hv : Var[f; law l M r] ≤ B ^ 2 := by
    have hmem : ∀ᵐ u ∂law l M r, f u ∈ Set.Icc (-B) B :=
      Eventually.of_forall fun u => abs_le.mp (hB u)
    simpa only [show (B - -B) / 2 = B by ring] using
      variance_le_sq_of_bounded hmem hf.aemeasurable
  apply le_of_sq_le_sq _ (mul_nonneg hnonneg (Real.sqrt_nonneg _))
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ l i)]
  exact (D_g_sq_le hM hf hB hr i).trans (mul_le_mul_of_nonneg_right hv (by positivity))

/-- The derivative vector is uniformly bounded, even if every block is empty. -/
theorem norm_D_g_le (hM : ∀ i, 0 < M i) (hf : Measurable f) (hB : ∀ u, |f u| ≤ B)
    (hr : ∀ i, 0 < r i) :
    ‖SecantTaylor.D (g M f) r‖ ≤ B * Real.sqrt (∑ i, (l i : ℝ)) := by
  have hnonneg := (abs_nonneg _).trans (hB 0)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hnonneg (Real.sqrt_nonneg _))]
  intro i
  rw [Real.norm_eq_abs]
  refine (abs_D_g_le hM hf hB hr i).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt ?_) hnonneg)
  exact Finset.single_le_sum (f := fun a => (l a : ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (Finset.mem_univ i)

/-- For positive dimensions and scales, Bessel's inequality bounds the weighted energy
at fixed positive radii by the single-batch variance times the largest block ratio. -/
theorem energy_g_le [Nonempty (Fin k)] {m : Fin k → ℕ} (hm : ∀ i, 0 < m i)
    (j : ℕ) (hM : ∀ i, 0 < M i) (hf : Measurable f) (hB : ∀ u, |f u| ≤ B)
    (hr : ∀ i, 0 < r i) :
    Tilt.energy (Retain.denom m l j) (SecantTaylor.D (g M f)) r ≤
      Retain.maxFactor m l j * Var[f; law l M r] := by
  let := probability_law l hM hr
  obtain ⟨hs, _, hv, ho⟩ := score_stats l hM hr
  simp only [Tilt.energy, D_g_covariance hM hf hB hr]
  exact Retain.weighted_bessel hm j (memLp_test hM hf hB hr) hs ho hv

end BlockMax.SmoothExp
