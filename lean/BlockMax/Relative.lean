-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

namespace BlockMax.Relative

/-!
# Lemma 3.1. Variance on a common event

Version 1.00. The estimates apply to measurable block widths and radii on any probability space.

* `common_event_bound` accepts separate bounds for weighted tails and small fractions.
* `relative_bound` and `relative_epsilon` use `Inputs` to give uniform bounds for every block.
* `Inputs.of_downSet` derives the section and width-mean hypotheses from geometric data.
* `tail_bound_of_density_shift` gives a sufficient condition for the weighted tail input.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Chebyshev association for integrable functions varying in opposite directions. -/
theorem integral_mul_le_of_antivary [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : Integrable (fun x => f x * g x) μ)
    (hanti : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, (f x - f y) * (g x - g y) ≤ 0) :
    (∫ x, f x * g x ∂μ) ≤ (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  have h : ∀ᵐ x ∂μ, f x * g x + (∫ y, f y * g y ∂μ) ≤
      f x * (∫ y, g y ∂μ) + (∫ y, f y ∂μ) * g x := by
    filter_upwards [hanti] with x hx
    have hi := integral_mono_ae ((integrable_const (f x * g x)).add hfg)
      ((hg.const_mul (f x)).add (hf.mul_const (g x))) (by
        filter_upwards [hx] with y hy
        dsimp
        linarith)
    simp only [Pi.add_apply] at hi
    rw [integral_add (integrable_const _) hfg, integral_add (hg.const_mul _) (hf.mul_const _),
      integral_const, integral_const_mul, integral_mul_const] at hi
    simpa using hi
  have hi := integral_mono_ae (hfg.add (integrable_const _))
    ((hf.mul_const _).add (hg.const_mul _)) h
  simp only [Pi.add_apply] at hi
  rw [integral_add hfg (integrable_const _), integral_add (hf.mul_const _) (hg.const_mul _),
    integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul] at hi
  linarith

/-- A lower interval has nonpositive covariance with a function increasing on the support. -/
theorem setIntegral_Iio_le_of_monotoneOn {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {s : Set ℝ} (hs : ∀ᵐ x ∂ν, x ∈ s) {f : ℝ → ℝ}
    (hf : Integrable f ν) (hmono : MonotoneOn f s) (u : ℝ) :
    (∫ x in Iio u, f x ∂ν) ≤ (∫ x, f x ∂ν) * ν.real (Iio u) := by
  have he : (fun x => f x * (Iio u).indicator (1 : ℝ → ℝ) x) = (Iio u).indicator f := by
    ext x
    by_cases hx : x < u <;> simp [indicator, hx]
  have hg : Integrable ((Iio u).indicator (1 : ℝ → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  rw [← integral_indicator measurableSet_Iio, ← he, ← integral_indicator_one measurableSet_Iio]
  refine integral_mul_le_of_antivary hf hg (he.symm ▸ hf.indicator measurableSet_Iio) ?_
  filter_upwards [hs] with x hx
  filter_upwards [hs] with y hy
  by_cases hxu : x < u <;> by_cases hyu : y < u <;> simp [indicator, hxu, hyu]
  · exact hmono hx hy (by linarith)
  · exact hmono hy hx (by linarith)

/-- Condition by an independent variable Z. Only almost every section must be increasing. -/
theorem setIntegral_le_of_indep_monotone [IsProbabilityMeasure μ]
    {X : Type*} [MeasurableSpace X] {Z : Ω → X} {T : Ω → ℝ}
    (hZ : Measurable Z) (hT : Measurable T) (hind : IndepFun Z T μ)
    (ht : ∀ᵐ ω ∂μ, T ω ∈ Icc (0 : ℝ) 1) {f : X × ℝ → ℝ}
    (hf : Measurable f) (hi : Integrable (fun ω => f (Z ω, T ω)) μ)
    (hmono : ∀ᵐ z ∂μ.map Z, MonotoneOn (fun t => f (z, t)) (Icc (0 : ℝ) 1)) (u : ℝ) :
    (∫ ω in {ω | T ω < u}, f (Z ω, T ω) ∂μ) ≤
      (∫ ω, f (Z ω, T ω) ∂μ) * μ.real {ω | T ω < u} := by
  let p := fun ω => (Z ω, T ω)
  let s : Set (X × ℝ) := Prod.snd ⁻¹' Iio u
  have hs : MeasurableSet s := measurable_snd measurableSet_Iio
  have hp : Measurable p := hZ.prodMk hT
  have he : μ.map p = (μ.map Z).prod (μ.map T) :=
    hind.map_prod_eq_prod_map_map hZ.aemeasurable hT.aemeasurable
  have hf' : Integrable f ((μ.map Z).prod (μ.map T)) := by
    rw [← he, integrable_map_measure hf.aestronglyMeasurable hp.aemeasurable]
    exact hi
  have hν : ∀ᵐ t ∂μ.map T, t ∈ Icc (0 : ℝ) 1 :=
    (ae_map_iff hT.aemeasurable measurableSet_Icc).2 ht
  change (∫ ω in p ⁻¹' s, f (p ω) ∂μ) ≤ (∫ ω, f (p ω) ∂μ) * μ.real (T ⁻¹' Iio u)
  rw [← setIntegral_map hs hf.aestronglyMeasurable hp.aemeasurable,
    ← integral_map hp.aemeasurable hf.aestronglyMeasurable, he,
    measureReal_def, ← Measure.map_apply hT measurableSet_Iio, ← measureReal_def,
    ← integral_indicator hs, integral_prod _ (hf'.indicator hs), integral_prod _ hf',
    ← integral_mul_const]
  apply integral_mono_ae (hf'.indicator hs).integral_prod_left (hf'.integral_prod_left.mul_const _)
  filter_upwards [hf'.prod_right_ae, hmono] with z hz hm
  have hindic : (fun t => s.indicator f (z, t)) = (Iio u).indicator (fun t => f (z, t)) := by
    ext t
    simp [s, indicator]
  rw [hindic, integral_indicator measurableSet_Iio]
  exact setIntegral_Iio_le_of_monotoneOn hν hz hm u

/-- Cauchy–Schwarz with a nonnegative integrand and the mass of a set. -/
theorem setIntegral_le_sqrt [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (h2 : Integrable (fun x => f x ^ 2) μ) (s : Set Ω) :
    (∫ x in s, f x ∂μ) ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (μ.real s) := by
  have hp : MemLp f (ENNReal.ofReal 2) (μ.restrict s) := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
    exact h2.restrict
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ hn) (ae_of_all _ (fun _ => zero_le_one)) hp (memLp_const (1 : ℝ))
  simp only [mul_one, Real.rpow_two, one_pow, ← Real.sqrt_eq_rpow, setIntegral_one_eq_measureReal] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
    (setIntegral_le_integral h2 (ae_of_all _ (fun _ => sq_nonneg _)))) (Real.sqrt_nonneg _))

/-- The variance weight centered at the actual mean. -/
def sqDev (μ : Measure Ω) (B : Ω → ℝ) (ω : Ω) : ℝ := (B ω - μ[B]) ^ 2

/-- Squared positive deviation, whose second moment is the upper fourth moment. -/
def upperSq (μ : Measure Ω) (B : Ω → ℝ) (ω : Ω) : ℝ := max (B ω - μ[B]) 0 ^ 2

/-- Squared negative deviation, increasing as the width decreases. -/
def lowerSq (μ : Measure Ω) (B : Ω → ℝ) (ω : Ω) : ℝ := max (μ[B] - B ω) 0 ^ 2

/-- A measurable representation of B decreasing in T after fixing independent data Z. -/
def AntitoneSections {X : Type*} [MeasurableSpace X] (μ : Measure Ω) (Z : Ω → X)
    (B T : Ω → ℝ) : Prop :=
  Measurable Z ∧ IndepFun Z T μ ∧ ∃ F : X × ℝ → ℝ, Measurable F ∧
    B =ᵐ[μ] (fun ω => F (Z ω, T ω)) ∧
    ∀ᵐ z ∂μ.map Z, AntitoneOn (fun t => F (z, t)) (Icc (0 : ℝ) 1)

variable {B U : Ω → ℝ} {K D p : ℝ}

/-- The two one-sided squared deviations sum to the variance weight. -/
theorem sqDev_split (μ : Measure Ω) (B : Ω → ℝ) (ω : Ω) :
    sqDev μ B ω = upperSq μ B ω + lowerSq μ B ω := by
  unfold sqDev upperSq lowerSq
  rcases le_total (B ω) μ[B] with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring

/-- A bounded measurable width has integrable variance weight. -/
theorem integrable_sqDev [IsFiniteMeasure μ] (hB : Measurable B)
    (hb : ∀ᵐ ω ∂μ, B ω ∈ Icc (0 : ℝ) K) : Integrable (sqDev μ B) μ := by
  apply (integrable_const ((K + |μ[B]|) ^ 2)).mono' (by unfold sqDev; fun_prop)
  filter_upwards [hb] with ω hω
  rw [Real.norm_eq_abs, sqDev, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (add_le_add_left (le_trans (abs_of_nonneg hω.1).le hω.2) _)) 2

/-- The upper fourth moment is finite for a bounded measurable width. -/
private theorem integrable_upperSq_sq [IsFiniteMeasure μ] (hB : Measurable B)
    (hb : ∀ᵐ ω ∂μ, B ω ∈ Icc (0 : ℝ) K) :
    Integrable (fun ω => upperSq μ B ω ^ 2) μ := by
  apply (integrable_const (((K + |μ[B]|) ^ 2) ^ 2)).mono' (by unfold upperSq; fun_prop)
  filter_upwards [hb] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (sq_nonneg _)
  apply pow_le_pow_left₀ (le_max_right _ _)
  exact max_le (by linarith [hω.2, neg_le_abs μ[B]]) (by linarith [hω.1, hω.2, abs_nonneg μ[B]])

/-- Conditional association bounds the negative part without a lower fourth moment. -/
theorem AntitoneSections.lower_bound [IsProbabilityMeasure μ] {X : Type*} [MeasurableSpace X]
    {Z : Ω → X} (hs : AntitoneSections μ Z B U)
    (hU : Measurable U) (hu : ∀ᵐ ω ∂μ, U ω ∈ Icc (0 : ℝ) 1)
    (hi : Integrable (lowerSq μ B) μ) (u : ℝ) :
    (∫ ω in {ω | U ω < u}, lowerSq μ B ω ∂μ) ≤
      (∫ ω, lowerSq μ B ω ∂μ) * μ.real {ω | U ω < u} := by
  obtain ⟨hZ, hind, F, hF, he, ha⟩ := hs
  let f := fun x => max (μ[B] - F x) 0 ^ 2
  have he' : lowerSq μ B =ᵐ[μ] (fun ω => f (Z ω, U ω)) := by
    filter_upwards [he] with ω hω
    simp only [lowerSq, hω, f]
  rw [integral_congr_ae (ae_restrict_of_ae he'), integral_congr_ae he']
  refine setIntegral_le_of_indep_monotone hZ hU hind hu (f := f) (by unfold f; fun_prop)
    (hi.congr he') ?_ u
  filter_upwards [ha] with z hz
  intro x hx y hy hxy
  exact pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub_left (hz hx hy hxy) _) le_rfl) 2

/-- A fourth moment controls the positive part on any set of mass at most p. -/
theorem upperSq_bound [IsProbabilityMeasure μ] (hB : Measurable B)
    (hb : ∀ᵐ ω ∂μ, B ω ∈ Icc (0 : ℝ) K) (hD : 0 ≤ D)
    (h4 : (∫ ω, max (B ω - μ[B]) 0 ^ 4 ∂μ) ≤ D * Var[B; μ] ^ 2)
    {s : Set Ω} (hp : μ.real s ≤ p) :
    (∫ ω in s, upperSq μ B ω ∂μ) ≤ Real.sqrt D * Real.sqrt p * Var[B; μ] := by
  have h4' : (∫ ω, upperSq μ B ω ^ 2 ∂μ) ≤ D * Var[B; μ] ^ 2 := by
    simpa only [upperSq, ← pow_mul] using h4
  refine (setIntegral_le_sqrt (f := upperSq μ B) (by unfold upperSq; fun_prop)
    (fun _ => sq_nonneg _) (integrable_upperSq_sq hB hb) s).trans ?_
  refine (mul_le_mul (Real.sqrt_le_sqrt h4') (Real.sqrt_le_sqrt hp)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul hD, Real.sqrt_sq (variance_nonneg _ _)]
  ring

/-- Combined variance cost of a lower U-tail, from monotone sections and an upper fourth moment. -/
theorem smallT_bound [IsProbabilityMeasure μ] {X : Type*} [MeasurableSpace X]
    {Z : Ω → X} (hs : AntitoneSections μ Z B U)
    (hB : Measurable B) (hb : ∀ᵐ ω ∂μ, B ω ∈ Icc (0 : ℝ) K)
    (hU : Measurable U) (hu : ∀ᵐ ω ∂μ, U ω ∈ Icc (0 : ℝ) 1)
    (hD : 0 ≤ D) (h4 : (∫ ω, max (B ω - μ[B]) 0 ^ 4 ∂μ) ≤ D * Var[B; μ] ^ 2)
    (u : ℝ) (hp : μ.real {ω | U ω < u} ≤ p) :
    (∫ ω in {ω | U ω < u}, sqDev μ B ω ∂μ) ≤
      (Real.sqrt D * Real.sqrt p + p) * Var[B; μ] := by
  have hi := integrable_sqDev hB hb
  have hupp : Integrable (upperSq μ B) μ := by
    apply hi.mono' (by unfold upperSq; fun_prop)
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ upperSq μ B ω from sq_nonneg _),
      sqDev_split]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hlow : ∀ ω, lowerSq μ B ω ≤ sqDev μ B ω := by
    intro ω
    rw [sqDev_split]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hl : Integrable (lowerSq μ B) μ := by
    apply hi.mono' (by unfold lowerSq; fun_prop)
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ lowerSq μ B ω from sq_nonneg _)]
    exact hlow ω
  have hv : (∫ ω, lowerSq μ B ω ∂μ) ≤ Var[B; μ] := by
    rw [variance_eq_integral hB.aemeasurable]
    exact integral_mono hl hi hlow
  simp_rw [sqDev_split]
  rw [integral_add hupp.restrict hl.restrict, add_mul, mul_comm p]
  exact add_le_add (upperSq_bound hB hb hD h4 hp)
    ((hs.lower_bound hU hu hl u).trans
      (mul_le_mul hv hp measureReal_nonneg (variance_nonneg _ _)))

/-- The power-law CDF upper bound implies exponential decay, even for a nonpositive cutoff. -/
theorem prob_smallT_le [IsProbabilityMeasure μ] {m : ℕ}
    (hu : ∀ᵐ ω ∂μ, U ω ∈ Icc (0 : ℝ) 1)
    (hcdf : ∀ t ∈ Icc (0 : ℝ) 1, μ.real {ω | U ω ≤ t} ≤ t ^ m)
    {x : ℝ} (hx : 0 ≤ x) :
    μ.real {ω | U ω < 1 - x} ≤ Real.exp (-(m : ℝ) * x) := by
  by_cases h : 0 ≤ 1 - x
  · calc
      _ ≤ μ.real {ω | U ω ≤ 1 - x} := by
        refine measureReal_mono ?_
        exact fun ω (hω : U ω < 1 - x) => hω.le
      _ ≤ (1 - x) ^ m := hcdf _ ⟨h, by linarith⟩
      _ ≤ Real.exp (-x) ^ m :=
        pow_le_pow_left₀ h (by linarith [Real.add_one_le_exp (-x)]) _
      _ = _ := by rw [← Real.exp_natCast_mul, mul_neg, neg_mul]
  · have hz : μ {ω | U ω < 1 - x} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hu] with ω hω
      exact not_lt.mpr ((le_of_not_ge h).trans hω.1)
    rw [measureReal_def, hz, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le

/-- A common exceptional set with a single tolerance for widths and radii. -/
def badEvent (b r : ι → Ω → ℝ) (δ : ℝ) : Set Ω :=
  {ω | ∃ l, δ < max |r l ω - 1| |b l ω - 1|}

/-- The one-dimensional tail set centered at the mean. -/
def tailSet (μ : Measure Ω) (B : Ω → ℝ) (a : ℝ) : Set Ω := {ω | a < |B ω - μ[B]|}

/-- Measurability, support bounds and the radius factorization, valid almost surely. -/
structure BlockData (μ : Measure Ω) (b r T : ι → Ω → ℝ) (K : ℝ) : Prop where
  meas_b : ∀ l, Measurable (b l)
  meas_r : ∀ l, Measurable (r l)
  meas_T : ∀ l, Measurable (T l)
  bound : ∀ l, ∀ᵐ ω ∂μ, b l ω ∈ Icc (0 : ℝ) K
  unit : ∀ l, ∀ᵐ ω ∂μ, T l ω ∈ Icc (0 : ℝ) 1
  factor : ∀ l, ∀ᵐ ω ∂μ, r l ω = b l ω * T l ω

variable {b r T : ι → Ω → ℝ} {δ : ℝ}

/-- If this width and its mean are close together and to one, a bad block forces small T. -/
theorem small_of_bad {B R U M : ℝ} (hK : 0 < K) (hδ : 0 ≤ δ)
    (hb : B ∈ Icc (0 : ℝ) K) (hu : U ≤ 1) (hr : R = B * U)
    (hm : |M - 1| ≤ δ / 4) (hc : |B - M| ≤ δ / 4)
    (hbad : δ < max |R - 1| |B - 1|) : U < 1 - δ / (2 * K) := by
  rw [abs_le] at hm hc
  have hB : |B - 1| ≤ δ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  by_contra! h
  have h' : (1 - U) * (2 * K) ≤ δ := (le_div_iff₀ (by positivity : 0 < 2 * K)).mp
    (by linarith)
  have hR : |R - 1| ≤ δ := by
    rw [abs_le] at hB
    exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.mpr hu)],
      by nlinarith [mul_le_mul_of_nonneg_left hu hb.1]⟩
  exact (not_lt.mpr (max_le hR (hB.trans (by linarith)))) hbad

variable [Fintype ι]

/-- Measurability of the finite union defining the common event. -/
theorem BlockData.measurable_badEvent (h : BlockData μ b r T K) (δ : ℝ) :
    MeasurableSet (badEvent b r δ) := by
  rw [badEvent, ofPred_exists]
  apply MeasurableSet.iUnion
  intro l
  exact measurableSet_lt measurable_const (((h.meas_r l).sub_const 1).abs.max
    ((h.meas_b l).sub_const 1).abs)

/-- A large centered deviation pays for itself. Otherwise a bad block supplies either
a larger centered deviation or a small fraction. -/
private theorem weighted_cover (h : BlockData μ b r T K) (hK : 0 < K) (hδ : 0 ≤ δ)
    (hm : ∀ l, |μ[b l] - 1| ≤ δ / 4) (j : ι) :
    ∀ᵐ ω ∂μ, ω ∈ badEvent b r δ → sqDev μ (b j) ω ≤
      ∑ l, ((tailSet μ (b l) (δ / 4)).indicator (sqDev μ (b l)) ω +
        {ω | T l ω < 1 - δ / (2 * K)}.indicator (sqDev μ (b j)) ω) := by
  classical
  filter_upwards [ae_all_iff.mpr h.bound, ae_all_iff.mpr h.unit, ae_all_iff.mpr h.factor]
    with ω hb ht hr
  rintro ⟨l, hl⟩
  let F := fun i => (tailSet μ (b i) (δ / 4)).indicator (sqDev μ (b i)) ω
  let G := fun i => {x | T i x < 1 - δ / (2 * K)}.indicator (sqDev μ (b j)) ω
  have hf : ∀ i, 0 ≤ F i := fun _ => indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hg : ∀ i, 0 ≤ G i := fun _ => indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hsum (i : ι) : F i + G i ≤ ∑ k, (F k + G k) :=
    Finset.single_le_sum (f := fun k => F k + G k)
      (fun k _ => add_nonneg (hf k) (hg k)) (Finset.mem_univ i)
  have htail (i : ι) (hi : δ / 4 < |b i ω - μ[b i]|) :
      sqDev μ (b i) ω ≤ ∑ k, (F k + G k) := by
    have he : F i = sqDev μ (b i) ω := indicator_of_mem (s := tailSet μ (b i) (δ / 4)) hi _
    exact he.ge.trans ((le_add_of_nonneg_right (hg i)).trans (hsum i))
  by_cases hj : δ / 4 < |b j ω - μ[b j]|
  · exact htail j hj
  by_cases hl' : δ / 4 < |b l ω - μ[b l]|
  · exact (sq_le_sq.mpr ((le_of_not_gt hj).trans hl'.le)).trans (htail l hl')
  have hs := small_of_bad hK hδ (hb l) (ht l).2 (hr l) (hm l) (le_of_not_gt hl') hl
  have he : G l = sqDev μ (b j) ω :=
    indicator_of_mem (s := {x | T l x < 1 - δ / (2 * K)}) hs _
  exact he.ge.trans ((le_add_of_nonneg_left (hf l)).trans (hsum l))

/-- Split the common weighted integral into one-dimensional tails and small-T terms. -/
theorem common_event_split [IsProbabilityMeasure μ]
    (h : BlockData μ b r T K) (hK : 0 < K) (hδ : 0 ≤ δ)
    (hm : ∀ l, |μ[b l] - 1| ≤ δ / 4) (j : ι) :
    (∫ ω in badEvent b r δ, sqDev μ (b j) ω ∂μ) ≤
      ∑ l, ((∫ ω in tailSet μ (b l) (δ / 4), sqDev μ (b l) ω ∂μ) +
        ∫ ω in {ω | T l ω < 1 - δ / (2 * K)}, sqDev μ (b j) ω ∂μ) := by
  let S := fun l => tailSet μ (b l) (δ / 4)
  let E := fun l => {ω | T l ω < 1 - δ / (2 * K)}
  let cost := fun l ω => (S l).indicator (sqDev μ (b l)) ω + (E l).indicator (sqDev μ (b j)) ω
  have hS (l) : MeasurableSet (S l) :=
    measurableSet_lt measurable_const ((h.meas_b l).sub_const _).abs
  have hE (l) : MeasurableSet (E l) := measurableSet_lt (h.meas_T l) measurable_const
  have hi (l) := integrable_sqDev (h.meas_b l) (h.bound l)
  have hc (l) : Integrable (cost l) μ :=
    ((hi l).indicator (hS l)).add ((hi j).indicator (hE l))
  have hsum := integrable_finsetSum Finset.univ (f := cost) (fun i _ => hc i)
  refine (setIntegral_mono_on_ae (hi j).integrableOn hsum.integrableOn
    (h.measurable_badEvent δ) (weighted_cover h hK hδ hm j)).trans ?_
  refine (setIntegral_le_integral hsum (ae_of_all _ (fun ω =>
    Finset.sum_nonneg fun i _ => add_nonneg
      (indicator_nonneg (fun _ _ => sq_nonneg _) ω)
      (indicator_nonneg (fun _ _ => sq_nonneg _) ω)))).trans_eq ?_
  rw [integral_finsetSum Finset.univ (f := cost) (fun i _ => hc i)]
  apply Finset.sum_congr rfl
  intro i _
  unfold cost
  rw [integral_add ((hi i).indicator (hS i)) ((hi j).indicator (hE i)),
    integral_indicator (hS i), integral_indicator (hE i)]

/-- Each width decreases in the selected block fraction given independent remaining coordinates.
A constant section handles the selected block's own width. -/
def SectionLaw (μ : Measure Ω) (b T : ι → Ω → ℝ) : Prop :=
  ∀ j l, ∃ Z : Ω → ι → ℝ, AntitoneSections μ Z (b j) (T l)

/-- A common upper bound v on the variances gives the weighted finite-block estimate.
Here q is the relative one-dimensional tail bound and p bounds each small-T probability. -/
theorem common_event_bound [IsProbabilityMeasure μ] {q v : ℝ}
    (h : BlockData μ b r T K) (hs : SectionLaw μ b T) (hK : 0 < K) (hδ : 0 ≤ δ)
    (hm : ∀ l, |μ[b l] - 1| ≤ δ / 4) (hv : ∀ l, Var[b l; μ] ≤ v)
    (hq : 0 ≤ q) (hD : 0 ≤ D) (hp : 0 ≤ p)
    (htail : ∀ l, (∫ ω in tailSet μ (b l) (δ / 4), sqDev μ (b l) ω ∂μ) ≤ q * Var[b l; μ])
    (h4 : ∀ l, (∫ ω, max (b l ω - μ[b l]) 0 ^ 4 ∂μ) ≤ D * Var[b l; μ] ^ 2)
    (hprob : ∀ l, μ.real {ω | T l ω < 1 - δ / (2 * K)} ≤ p) (j : ι) :
    (∫ ω in badEvent b r δ, sqDev μ (b j) ω ∂μ) ≤
      (Fintype.card ι : ℝ) * (q + (Real.sqrt D * Real.sqrt p + p)) * v := by
  refine (common_event_split h hK hδ hm j).trans ?_
  calc
    _ ≤ ∑ _l : ι, (q * v + (Real.sqrt D * Real.sqrt p + p) * v) := by
      apply Finset.sum_le_sum
      intro l _
      obtain ⟨Z, hz⟩ := hs j l
      have ht := smallT_bound hz (h.meas_b j) (h.bound j) (h.meas_T l) (h.unit l)
        hD (h4 j) _ (hprob l)
      exact add_le_add ((htail l).trans (mul_le_mul_of_nonneg_left (hv l) hq))
        (ht.trans (mul_le_mul_of_nonneg_left (hv j) (by positivity)))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← add_mul, mul_assoc]

/-- A lower scale bound mσ ≥ c turns the power-law CDF into a bound uniform in m. -/
theorem prob_smallT_scaled [IsProbabilityMeasure μ] {m : ℕ} {σ c L : ℝ}
    (hK : 0 < K) (hσ : 0 ≤ σ) (hc : c ≤ m * σ) (hL : 0 ≤ L)
    (hu : ∀ᵐ ω ∂μ, U ω ∈ Icc (0 : ℝ) 1)
    (hcdf : ∀ t ∈ Icc (0 : ℝ) 1, μ.real {ω | U ω ≤ t} ≤ t ^ m) :
    μ.real {ω | U ω < 1 - L * σ / (2 * K)} ≤ Real.exp (-(c / (2 * K)) * L) := by
  refine (prob_smallT_le hu hcdf (x := L * σ / (2 * K)) (by positivity)).trans ?_
  apply Real.exp_le_exp.mpr
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hc hL]

/-- The uniform coefficient with tail constants C, a, fourth-moment constant D,
scale lower bound c and width upper bound K. -/
def coefficient (n : ℕ) (C a D c K L : ℝ) : ℝ :=
  let p := Real.exp (-(c / (2 * K)) * L)
  n * (C * Real.exp (-(a / 4) * L) + (Real.sqrt D * Real.sqrt p + p))

/-- The coefficient vanishes for fixed block count and positive decay and scale constants. -/
theorem coefficient_tendsto_zero (n : ℕ) (C D : ℝ) {a c K : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hK : 0 < K) :
    Tendsto (coefficient n C a D c K) atTop (𝓝 0) := by
  have decay {d : ℝ} (hd : 0 < d) :
      Tendsto (fun L : ℝ => Real.exp (-d * L)) atTop (𝓝 0) := by
    simp_rw [neg_mul]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_const_mul_atTop_of_pos hd).2 tendsto_id))
  have hq := decay (show 0 < a / 4 by positivity)
  have hp := decay (show 0 < c / (2 * K) by positivity)
  unfold coefficient
  simpa only [Real.sqrt_zero, mul_zero, add_zero] using
    (((hq.const_mul C).add ((hp.sqrt.const_mul (Real.sqrt D)).add hp)).const_mul (n : ℝ))

/-- The largest block variance. -/
def maxVariance (μ : Measure Ω) (b : ι → Ω → ℝ) : ℝ := ⨆ j, Var[b j; μ]

/-- Each block variance is bounded by the maximum over a finite family. -/
theorem variance_le_maxVariance (μ : Measure Ω) (b : ι → Ω → ℝ) (j : ι) :
    Var[b j; μ] ≤ maxVariance μ b :=
  le_ciSup (finite_range (fun i => Var[b i; μ])).bddAbove j

/-- Inputs for the uniform estimate. The mean and tail bounds use the scale σ.
The upper fourth moment and the tail are relative to each block's own variance. -/
structure Inputs (μ : Measure Ω) (b r T : ι → Ω → ℝ) (m : ℕ)
    (σ K H A₀ C a D c : ℝ) : Prop where
  data : BlockData μ b r T K
  sections : SectionLaw μ b T
  scale : c ≤ m * σ
  mean : ∀ l, |μ[b l] - 1| ≤ H * σ
  cdf : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, μ.real {ω | T l ω ≤ t} ≤ t ^ m
  tail : ∀ l, ∀ A ≥ A₀, (∫ ω in tailSet μ (b l) (A * σ), sqDev μ (b l) ω ∂μ) ≤
    C * Real.exp (-a * A) * Var[b l; μ]
  fourth : ∀ l, (∫ ω, max (b l ω - μ[b l]) 0 ^ 4 ∂μ) ≤ D * Var[b l; μ] ^ 2

variable {m : ℕ} {σ H A₀ C a c L ε : ℝ}

/-- Lemma 3.1 with an explicit coefficient, for any scale satisfying mσ ≥ c > 0. -/
theorem relative_bound [IsProbabilityMeasure μ] (h : Inputs μ b r T m σ K H A₀ C a D c)
    (hK : 0 < K) (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hL : 0 ≤ L) (hH : H ≤ L / 4) (hA : A₀ ≤ L / 4) (j : ι) :
    (∫ ω in badEvent b r (L * σ), sqDev μ (b j) ω ∂μ) ≤
      coefficient (Fintype.card ι) C a D c K L * maxVariance μ b := by
  have hσ : 0 ≤ σ := by
    by_contra! hn
    exact (not_le.mpr (hc.trans_le h.scale)) (mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg _) hn.le)
  have he : L * σ / 4 = L / 4 * σ := by ring
  have hm (l) : |μ[b l] - 1| ≤ L * σ / 4 := by
    rw [he]
    exact (h.mean l).trans (mul_le_mul_of_nonneg_right hH hσ)
  refine common_event_bound h.data h.sections hK (mul_nonneg hL hσ) hm
    (variance_le_maxVariance μ b) (q := C * Real.exp (-(a / 4) * L))
    (p := Real.exp (-(c / (2 * K)) * L)) (by positivity) hD (by positivity)
    ?_ h.fourth ?_ j
  · intro l
    rw [he, show -(a / 4) * L = -a * (L / 4) by ring]
    exact h.tail l _ hA
  · exact fun l => prob_smallT_scaled hK hσ h.scale hL (h.data.unit l) (h.cdf l)

/-- One threshold works for every probability space, m, scale and family satisfying the inputs.
The same exceptional set serves every block, including those of zero variance. -/
theorem relative_epsilon (ι : Type*) [Fintype ι] (H A₀ : ℝ)
    (hK : 0 < K) (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 < a) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, ∀ {Ω : Type*} [MeasurableSpace Ω]
      {μ : Measure Ω} [IsProbabilityMeasure μ] {b r T : ι → Ω → ℝ} {m : ℕ} {σ : ℝ},
      Inputs μ b r T m σ K H A₀ C a D c → ∀ j : ι,
      (∫ ω in badEvent b r (L * σ), sqDev μ (b j) ω ∂μ) ≤ ε * maxVariance μ b := by
  have hlim := coefficient_tendsto_zero (Fintype.card ι) C D ha hc hK
  have hev : ∀ᶠ L : ℝ in atTop, 0 < L ∧ H ≤ L / 4 ∧ A₀ ≤ L / 4 ∧
      coefficient (Fintype.card ι) C a D c K L ≤ ε := by
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (4 * H),
      eventually_ge_atTop (4 * A₀), hlim.eventually (gt_mem_nhds hε)] with L hL hH hA he
    exact ⟨hL, by linarith, by linarith, he.le⟩
  obtain ⟨L₀, h₀⟩ := eventually_atTop.1 hev
  refine ⟨L₀, (h₀ L₀ le_rfl).1, ?_⟩
  intro L hL Ω _ μ _ b r T m σ h j
  obtain ⟨hpos, hH, hA, he⟩ := h₀ L hL
  exact (relative_bound h hK hc hC hD hpos.le hH hA j).trans
    (mul_le_mul_of_nonneg_right he ((variance_nonneg _ _).trans (variance_le_maxVariance μ b j)))

section Sections

variable [DecidableEq ι]

/-- All radii except l, with a zero in the omitted slot. -/
def otherRadii (r : ι → Ω → ℝ) (l : ι) (ω : Ω) : ι → ℝ :=
  Function.update (fun i => r i ω) l 0

/-- Measurable widths decreasing in the other radii give the required conditional monotonicity
when each fraction is independent of those radii. -/
theorem sectionLaw_of_antitone (h : BlockData μ b r T K)
    (hind : ∀ l, IndepFun (otherRadii r l) (T l) μ) (w : ι → (ι → ℝ) → ℝ)
    (hw : ∀ j, Measurable (w j)) (ha : ∀ j, AntitoneOn (w j) (Ici 0))
    (hb : ∀ j, ∀ᵐ ω ∂μ, b j ω = w j (otherRadii r j ω)) : SectionLaw μ b T := by
  intro j l
  let Z := otherRadii r l
  have hZ : Measurable Z :=
    measurable_update_left.comp (Measurable.of_eval (f := fun ω i => r i ω) h.meas_r)
  let fill := fun x : (ι → ℝ) × ℝ => Function.update x.1 l (w l x.1 * x.2)
  let F := fun x => w j (Function.update (fill x) j 0)
  have hfill : Measurable fill := measurable_update'.comp
    (measurable_fst.prodMk (((hw l).comp measurable_fst).mul measurable_snd))
  refine ⟨Z, hZ, hind l, F, (hw j).comp (measurable_update_left.comp hfill), ?_, ?_⟩
  · filter_upwards [hb j, hb l, h.factor l] with ω hj hl hr
    have he : fill (Z ω, T l ω) = fun i => r i ω := by
      dsimp only [fill, Z, otherRadii]
      rw [Function.update_idem, ← show b l ω = w l (Function.update (fun i => r i ω) l 0)
          from hl, ← hr]
      exact Function.update_eq_self l (fun i => r i ω)
    simpa only [F, he, otherRadii] using hj
  · have hz : ∀ᵐ z ∂μ.map Z, ∀ i, 0 ≤ z i := by
      apply ae_all_iff.mpr
      intro i
      refine (ae_map_iff hZ.aemeasurable
        (measurableSet_le measurable_const (measurable_pi_apply i))).mpr ?_
      filter_upwards [h.factor i, h.bound i, h.unit i] with ω hr hBi hTi
      by_cases he : i = l
      · simp [Z, otherRadii, he]
      · simp only [Z, otherRadii, Function.update_of_ne he, hr]
        exact mul_nonneg hBi.1 hTi.1
    have hwl : ∀ᵐ z ∂μ.map Z, 0 ≤ w l z := by
      refine (ae_map_iff hZ.aemeasurable (measurableSet_le measurable_const (hw l))).mpr ?_
      filter_upwards [h.bound l, hb l] with ω hω he
      exact hω.1.trans_eq he
    filter_upwards [hz, hwl] with z hz' hw'
    have hpos (t : ℝ) (ht : 0 ≤ t) : Function.update (fill (z, t)) j 0 ∈ Ici 0 := by
      have hfill' : 0 ≤ fill (z, t) :=
        le_update_iff.mpr ⟨mul_nonneg hw' ht, fun i _ => hz' i⟩
      exact le_update_iff.mpr ⟨le_rfl, fun i _ => hfill' i⟩
    intro x hx y hy hxy
    have hle : fill (z, x) ≤ fill (z, y) :=
      update_le_update_iff'.mpr (mul_le_mul_of_nonneg_left hxy hw')
    exact ha j (hpos x hx.1) (hpos y hy.1)
      (update_le_update_iff.mpr ⟨le_rfl, fun i _ => hle i⟩)

/-- A compact set of nonnegative radii closed under coordinatewise decrease to zero. -/
structure CompactDownSet (P : Set (ι → ℝ)) : Prop where
  compact : IsCompact P
  nonneg : ∀ ⦃x⦄, x ∈ P → 0 ≤ x
  down : ∀ ⦃x y⦄, x ∈ P → 0 ≤ y → y ≤ x → y ∈ P

/-- Maximal permitted radius in coordinate j, set to zero on empty fibers. -/
def sectionWidth (P : Set (ι → ℝ)) (j : ι) (z : ι → ℝ) : ℝ :=
  sSup (insert 0 {t : ℝ | Function.update z j t ∈ P})

variable {P : Set (ι → ℝ)}

omit [Fintype ι] in
/-- Compactness bounds every coordinate slice from above. -/
private theorem bdd_section (hP : IsCompact P) (j : ι) (z : ι → ℝ) :
    BddAbove (insert 0 {t : ℝ | Function.update z j t ∈ P}) := by
  refine bddAbove_insert.mpr ((hP.bddAbove_image (continuous_apply j).continuousOn).mono ?_)
  intro t ht
  exact ⟨Function.update z j t, ht, Function.update_self j t z⟩

omit [Fintype ι] in
/-- Inserting zero ensures nonnegative widths even for empty slices. -/
theorem sectionWidth_nonneg (hP : IsCompact P) (j : ι) (z : ι → ℝ) :
    0 ≤ sectionWidth P j z :=
  le_csSup (bdd_section hP j z) (mem_insert _ _)

omit [Fintype ι] in
/-- By compactness and downward closure, positive superlevel sets are closed slices. -/
theorem CompactDownSet.le_width_iff (hP : CompactDownSet P) (j : ι) (z : ι → ℝ)
    {t : ℝ} (ht : 0 < t) : t ≤ sectionWidth P j z ↔ Function.update z j t ∈ P := by
  refine ⟨fun h => ?_, fun hz => le_csSup (bdd_section hP.compact j z) (mem_insert_of_mem _ hz)⟩
  have hc : IsClosed (insert 0 {u : ℝ | Function.update z j u ∈ P}) :=
    (hP.compact.isClosed.preimage (continuous_const.update j continuous_id)).insert _
  have hmem : Function.update z j (sectionWidth P j z) ∈ P := by
    rcases hc.csSup_mem (insert_nonempty _ _) (bdd_section hP.compact j z) with he | he
    · exact ((ht.trans_le h).ne' he).elim
    · exact he
  have hz := (le_update_iff.mp (hP.nonneg hmem)).2
  exact hP.down hmem (le_update_iff.mpr ⟨ht.le, hz⟩) (update_le_update_iff'.mpr h)

/-- The section widths of a compact down-set are measurable. -/
theorem CompactDownSet.measurable_width (hP : CompactDownSet P) (j : ι) :
    Measurable (sectionWidth P j) := by
  apply measurable_of_Ici
  intro t
  rcases le_or_gt t 0 with ht | ht
  · have he : sectionWidth P j ⁻¹' Ici t = univ :=
      eq_univ_of_forall fun z => ht.trans (sectionWidth_nonneg hP.compact j z)
    rw [he]
    exact MeasurableSet.univ
  · have he : sectionWidth P j ⁻¹' Ici t = {z | Function.update z j t ∈ P} :=
      Set.ext fun z => hP.le_width_iff j z ht
    rw [he]
    exact measurable_update_left hP.compact.isClosed.measurableSet

omit [Fintype ι] in
/-- Enlarging the other nonnegative radii can only shrink a section. -/
theorem CompactDownSet.antitone_width (hP : CompactDownSet P) (j : ι) :
    AntitoneOn (sectionWidth P j) (Ici 0) := by
  intro x hx y _ hxy
  rcases le_or_gt (sectionWidth P j y) 0 with hy | hy
  · exact hy.trans (sectionWidth_nonneg hP.compact j x)
  apply (hP.le_width_iff j x hy).mpr
  exact hP.down ((hP.le_width_iff j y hy).mp le_rfl)
    (le_update_iff.mpr ⟨hy.le, fun i _ => hx i⟩)
    (update_le_update_iff.mpr ⟨le_rfl, fun i _ => hxy i⟩)

/-- For actual maximal sections, independence from the other radii suffices for SectionLaw. -/
theorem sectionLaw_of_downSet (h : BlockData μ b r T K) (hP : CompactDownSet P)
    (hind : ∀ l, IndepFun (otherRadii r l) (T l) μ)
    (hmax : ∀ j, ∀ᵐ ω ∂μ, IsGreatest
      {t : ℝ | Function.update (fun i => r i ω) j t ∈ P} (b j ω)) :
    SectionLaw μ b T := by
  refine sectionLaw_of_antitone h hind (sectionWidth P) hP.measurable_width
    hP.antitone_width ?_
  intro j
  filter_upwards [hmax j, h.bound j] with ω hω hb
  simpa only [sectionWidth, otherRadii, Function.update_idem, max_eq_right hb.1]
    using (hω.insert 0).csSup_eq.symm

end Sections

/-- A measurable function in a bounded nonnegative interval is integrable. -/
private theorem integrable_Icc_of_bound [IsFiniteMeasure μ] (hm : Measurable B)
    (hb : ∀ᵐ ω ∂μ, B ω ∈ Icc (0 : ℝ) K) : Integrable B μ := by
  refine (integrable_const K).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hb] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
  exact hω.2

/-- Integrating the exponential bound for small U gives a mean deficit at most 1/m. -/
theorem mean_deficit_le [IsProbabilityMeasure μ] (hm : 0 < (m : ℝ))
    (hU : Measurable U) (hu : ∀ᵐ ω ∂μ, U ω ∈ Icc (0 : ℝ) 1)
    (hcdf : ∀ t ∈ Icc (0 : ℝ) 1, μ.real {ω | U ω ≤ t} ≤ t ^ m) :
    (∫ ω, 1 - U ω ∂μ) ≤ 1 / (m : ℝ) := by
  have hi : Integrable (fun ω => 1 - U ω) μ :=
    (integrable_const (1 : ℝ)).sub (integrable_Icc_of_bound hU hu)
  have hn : 0 ≤ᵐ[μ] (fun ω => 1 - U ω) := hu.mono fun _ hω => sub_nonneg.mpr hω.2
  rw [hi.integral_eq_integral_meas_lt hn]
  refine (integral_mono_of_nonneg (ae_of_all _ (fun _ => measureReal_nonneg))
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hm) 0) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have he : {ω | x < 1 - U ω} = {ω | U ω < 1 - x} := by
      ext ω
      exact lt_sub_comm
    rw [he]
    exact prob_smallT_le hu hcdf (le_of_lt hx)
  · rw [integral_exp_mul_Ioi (neg_neg_of_pos hm)]
    simp

omit [Fintype ι] in
/-- The elementary radius-mean bound and mσ ≥ c imply the required width-mean bound.
Only the marginal CDF and bounded factorization enter this step. -/
theorem BlockData.width_mean_le [IsProbabilityMeasure μ] (h : BlockData μ b r T K)
    (hK : 0 < K) (hc : 0 < c) (hscale : c ≤ m * σ)
    (hcdf : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, μ.real {ω | T l ω ≤ t} ≤ t ^ m)
    (hr : ∀ l, |μ[r l] - 1| ≤ H * σ) (l : ι) :
    |μ[b l] - 1| ≤ (H + K / c) * σ := by
  have hm : 0 < (m : ℝ) := by
    by_contra! hn
    have he := le_antisymm hn (Nat.cast_nonneg m)
    exact (not_le.mpr (hc.trans_le hscale)) (by rw [he, zero_mul])
  have hb := integrable_Icc_of_bound (h.meas_b l) (h.bound l)
  have ht := integrable_Icc_of_bound (h.meas_T l) (h.unit l)
  have hle : ∀ᵐ ω ∂μ, r l ω ∈ Icc (0 : ℝ) (b l ω) := by
    filter_upwards [h.factor l, h.bound l, h.unit l] with ω he hB hT
    rw [he]
    exact ⟨mul_nonneg hB.1 hT.1, mul_le_of_le_one_right hB.1 hT.2⟩
  have hi : Integrable (r l) μ := by
    apply hb.mono' (h.meas_r l).aestronglyMeasurable
    filter_upwards [hle] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
    exact hω.2
  have hgap : |μ[b l] - μ[r l]| ≤ K / c * σ := by
    rw [abs_of_nonneg (sub_nonneg.mpr (integral_mono_ae hi hb (hle.mono fun _ hω => hω.2))),
      ← integral_sub hb hi]
    calc
      _ ≤ ∫ ω, K * (1 - T l ω) ∂μ := by
        apply integral_mono_ae (hb.sub hi) (((integrable_const (1 : ℝ)).sub ht).const_mul K)
        filter_upwards [h.factor l, h.bound l, h.unit l] with ω he hB hT
        dsimp
        rw [he, ← mul_one_sub]
        exact mul_le_mul_of_nonneg_right hB.2 (sub_nonneg.mpr hT.2)
      _ ≤ K * (1 / (m : ℝ)) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (mean_deficit_le hm (h.meas_T l) (h.unit l) (hcdf l)) hK.le
      _ ≤ K / c * σ := by
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left hscale hK.le]
  exact (abs_sub_le _ μ[r l] _).trans
    ((add_le_add hgap (hr l)).trans_eq (by ring))

/-- Construct all the uniform inputs from maximal sections of a compact down-set,
independent fractions, elementary radius bounds and the two one-dimensional estimates. -/
theorem Inputs.of_downSet [DecidableEq ι] [IsProbabilityMeasure μ] {P : Set (ι → ℝ)}
    (h : BlockData μ b r T K) (hP : CompactDownSet P)
    (hind : ∀ l, IndepFun (otherRadii r l) (T l) μ)
    (hmax : ∀ j, ∀ᵐ ω ∂μ, IsGreatest
      {t : ℝ | Function.update (fun i => r i ω) j t ∈ P} (b j ω))
    (hK : 0 < K) (hc : 0 < c) (hscale : c ≤ m * σ)
    (hr : ∀ l, |μ[r l] - 1| ≤ H * σ)
    (hcdf : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, μ.real {ω | T l ω ≤ t} ≤ t ^ m)
    (htail : ∀ l, ∀ A ≥ A₀, (∫ ω in tailSet μ (b l) (A * σ), sqDev μ (b l) ω ∂μ) ≤
      C * Real.exp (-a * A) * Var[b l; μ])
    (h4 : ∀ l, (∫ ω, max (b l ω - μ[b l]) 0 ^ 4 ∂μ) ≤ D * Var[b l; μ] ^ 2) :
    Inputs μ b r T m σ K (H + K / c) A₀ C a D c :=
  ⟨h, sectionLaw_of_downSet h hP hind hmax, hscale,
    h.width_mean_le hK hc hscale hcdf hr, hcdf, htail, h4⟩

section DensityShift

variable {M d q : ℝ} {ρ : ℝ → ℝ}

/-- A nonnegative increasing weight, such as x times a nondecreasing hazard, preserves
the density comparison under a right shift. The weight is extended by zero for x ≤ 0. -/
theorem density_shift_of_monotone_weight {w f : ℝ → ℝ}
    (hd : 0 ≤ d) (hq : 0 ≤ q) (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x)
    (hz : ∀ x ≤ 0, w x = 0) (hm : MonotoneOn w (Ioo 0 M))
    (hr : ∀ x ∈ Ioo 0 (M - d), f x ≤ q * f (x + d / 2)) :
    ∀ x < M - d, w x * f x ≤ q * (w (x + d / 2) * f (x + d / 2)) := by
  intro x hx
  rcases le_or_gt x 0 with h | h
  · rw [hz x h, zero_mul]
    exact mul_nonneg hq (mul_nonneg (hw _) (hf _))
  have hle : w x ≤ w (x + d / 2) :=
    hm ⟨h, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  exact (mul_le_mul hle (hr x ⟨h, hx⟩) (hf x) (hw _)).trans_eq (by ring)

/-- Translate by d/2 and compare the two squared distances to M on the lower tail. -/
theorem weighted_shift_le (hd : 0 ≤ d) (hq : 0 ≤ q) (hn : ∀ x, 0 ≤ ρ x)
    (hi : IntegrableOn (fun x => ρ x * (x - M) ^ 2) (Iio M))
    (hr : ∀ x < M - d, ρ x ≤ q * ρ (x + d / 2)) :
    (∫ x in Iio (M - d), ρ x * (x - M) ^ 2) ≤
      4 * q * ∫ x in Iio M, ρ x * (x - M) ^ 2 := by
  let F := fun x => ρ x * (x - M) ^ 2
  have hF : ∀ x, 0 ≤ F x := fun x => mul_nonneg (hn x) (sq_nonneg _)
  have hi' : Integrable ((Iio M).indicator F) volume :=
    (integrable_indicator_iff measurableSet_Iio).mpr hi
  rw [← integral_indicator measurableSet_Iio,
    ← integral_add_right_eq_self ((Iio (M - d)).indicator F) (-(d / 2)),
    ← integral_indicator measurableSet_Iio, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (ae_of_all _ (fun _ => indicator_nonneg (fun x _ => hF x) _)) (hi'.const_mul _) ?_
  filter_upwards with y
  by_cases hy : y + -(d / 2) < M - d
  · rw [indicator_of_mem (show y + -(d / 2) ∈ Iio (M - d) from hy),
      indicator_of_mem (show y ∈ Iio M by exact mem_Iio.mpr (by linarith))]
    have hρ := hr _ hy
    rw [neg_add_cancel_right] at hρ
    have hsq : (y + -(d / 2) - M) ^ 2 ≤ 4 * (y - M) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ M - y - d / 2 by linarith)
        (show 0 ≤ 3 * (M - y) + d / 2 by linarith)]
    exact (mul_le_mul hρ hsq (sq_nonneg _) (mul_nonneg hq (hn _))).trans_eq (by ring)
  · rw [indicator_of_notMem (show y + -(d / 2) ∉ Iio (M - d) from hy)]
    exact mul_nonneg (by positivity) (indicator_nonneg (fun x _ => hF x) _)

/-- A density only below the mean suffices. An atom at the maximum need not be excluded. -/
theorem lower_tail_of_density_shift [IsProbabilityMeasure μ] (hB : Measurable B)
    (hb : ∀ᵐ ω ∂μ, B ω ∈ Icc (0 : ℝ) K) (hd : 0 ≤ d) (hq : 0 ≤ q)
    (hρ : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x)
    (hden : (μ.map B).restrict (Iio μ[B]) =
      (volume.withDensity fun x => ENNReal.ofReal (ρ x)).restrict (Iio μ[B]))
    (hr : ∀ x < μ[B] - d, ρ x ≤ q * ρ (x + d / 2)) :
    (∫ ω in {ω | B ω < μ[B] - d}, sqDev μ B ω ∂μ) ≤ 4 * q * Var[B; μ] := by
  let F := fun x : ℝ => (x - μ[B]) ^ 2
  have hF : Measurable F := by unfold F; fun_prop
  have hmeas := hρ.ennreal_ofReal
  have hrepr (u : ℝ) (hu : u ≤ μ[B]) :
      (∫ ω in {ω | B ω < u}, sqDev μ B ω ∂μ) = ∫ x in Iio u, ρ x * (x - μ[B]) ^ 2 := by
    have hsub := Iio_subset_Iio hu
    have he := congrArg (fun ν : Measure ℝ => ν.restrict (Iio u)) hden
    simp only [Measure.restrict_restrict_of_subset hsub] at he
    change (∫ ω in B ⁻¹' Iio u, F (B ω) ∂μ) = _
    rw [← setIntegral_map measurableSet_Iio hF.aestronglyMeasurable hB.aemeasurable, he,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hmeas
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) F measurableSet_Iio]
    simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul, F]
  have hi : Integrable F (μ.map B) :=
    (integrable_map_measure hF.aestronglyMeasurable hB.aemeasurable).mpr (integrable_sqDev hB hb)
  have hrestr : Integrable F ((μ.map B).restrict (Iio μ[B])) := hi.restrict
  rw [hden, restrict_withDensity measurableSet_Iio, integrable_withDensity_iff_integrable_smul'
    hmeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hrestr
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul, F] at hrestr
  rw [hrepr _ (sub_le_self _ hd)]
  refine (weighted_shift_le hd hq hn hrestr hr).trans ?_
  rw [← hrepr _ le_rfl, variance_eq_integral hB.aemeasurable]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (integrable_sqDev hB hb) (ae_of_all _ fun _ => sq_nonneg _))
    (by positivity)

/-- A sufficient condition for the one-dimensional weighted tail, from a lower density
comparison, an upper survival bound and the upper fourth moment. -/
theorem tail_bound_of_density_shift [IsProbabilityMeasure μ] (hB : Measurable B)
    (hb : ∀ᵐ ω ∂μ, B ω ∈ Icc (0 : ℝ) K) (hd : 0 ≤ d) (hq : 0 ≤ q)
    (hρ : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x)
    (hden : (μ.map B).restrict (Iio μ[B]) =
      (volume.withDensity fun x => ENNReal.ofReal (ρ x)).restrict (Iio μ[B]))
    (hr : ∀ x < μ[B] - d, ρ x ≤ q * ρ (x + d / 2))
    (hp : μ.real {ω | μ[B] + d < B ω} ≤ p) (hD : 0 ≤ D)
    (h4 : (∫ ω, max (B ω - μ[B]) 0 ^ 4 ∂μ) ≤ D * Var[B; μ] ^ 2) :
    (∫ ω in tailSet μ B d, sqDev μ B ω ∂μ) ≤
      (Real.sqrt D * Real.sqrt p + 4 * q) * Var[B; μ] := by
  let s := {ω | μ[B] + d < B ω}
  let t := {ω | B ω < μ[B] - d}
  have he : tailSet μ B d = s ∪ t := by
    ext ω
    change d < |B ω - μ[B]| ↔ μ[B] + d < B ω ∨ B ω < μ[B] - d
    rw [abs_eq_max_neg, lt_max_iff]
    exact or_congr (by constructor <;> intro h <;> linarith)
      (by constructor <;> intro h <;> linarith)
  have hst : Disjoint s t := by
    apply disjoint_left.mpr
    intro ω (hs : μ[B] + d < B ω) (ht : B ω < μ[B] - d)
    linarith
  have heq : EqOn (sqDev μ B) (upperSq μ B) s := by
    intro ω (hω : μ[B] + d < B ω)
    rw [sqDev, upperSq, max_eq_left (by linarith)]
  have hi := integrable_sqDev hB hb
  rw [he, setIntegral_union hst (measurableSet_lt hB measurable_const)
    hi.integrableOn hi.integrableOn, setIntegral_congr_fun
    (measurableSet_lt measurable_const hB) heq, add_mul]
  exact add_le_add (upperSq_bound hB hb hD h4 hp) (lower_tail_of_density_shift hB hb hd hq hρ hn
    hden hr)

end DensityShift

end BlockMax.Relative
