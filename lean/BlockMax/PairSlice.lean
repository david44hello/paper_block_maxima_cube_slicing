-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.CubeGap
public import BlockMax.MidpointLaw
public import BlockMax.Scalar

@[expose] public section
noncomputable section

namespace BlockMax.PairSlice

open MeasureTheory Set
open scoped ENNReal

/-! # Midpoints of two different boxes

Version 1.00. Each half-difference coordinate ranges over an interval determined by
the two half-widths. Its length gives the corresponding factor of the midpoint law.
-/

/-- The half-difference interval at any midpoint, with reversed endpoints allowed. -/
theorem slice_eq_Icc (b c s : ℝ) :
    {z : ℝ | |s + z| ≤ b ∧ |s - z| ≤ c} =
      Icc (max (-b - s) (s - c)) (min (b - s) (s + c)) := by
  ext z
  simp only [mem_ofPred_eq, abs_le, mem_Icc, max_le_iff, le_min_iff]
  grind

/-- Half the slice length equals the trapezoid numerator, even for an empty slice. -/
theorem half_length (b c s : ℝ) :
    volume.real {z : ℝ | |s + z| ≤ b ∧ |s - z| ≤ c} / 2 = Scalar.ℓ b c s := by
  have h : min (b - s) (s + c) - max (-b - s) (s - c) =
      (Scalar.R b c - max |s| |Scalar.H b c|) * 2 := by
    simp only [Scalar.R, Scalar.H, abs_eq_max_neg]
    grind
  rw [slice_eq_Icc, Real.volume_real_Icc, h, div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
  change _ = max _ 0 * 2
  rw [max_mul_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), zero_mul]

/-- For positive half-widths the scalar trapezoid defines a probability measure. -/
theorem trapezoid_probability {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    IsProbabilityMeasure (volume.withDensity fun u => ENNReal.ofReal (Scalar.f b c u)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (Scalar.integrable_trapezoid hb hc).1
      (ae_of_all _ (Scalar.f_nonneg hb hc)), (Scalar.trapezoid hb hc).1, ENNReal.ofReal_one]

variable {ι : Type} {a b : ι → ℝ}

/-- Feasible half-differences for midpoint `s` and half-width vectors `a`, `b`. -/
def slice (a b s : ι → ℝ) : Set (ι → ℝ) :=
  {t | s + t ∈ Icc (-a) a ∧ s - t ∈ Icc (-b) b}

/-- The half-difference constraints separate by coordinate for any two boxes. -/
theorem slice_eq_pi (a b s : ι → ℝ) :
    slice a b s = univ.pi (fun i => {z : ℝ | |s i + z| ≤ a i ∧ |s i - z| ≤ b i}) := by
  ext t
  simp only [slice, mem_ofPred_eq, mem_Icc, Pi.le_def, Pi.neg_apply, Pi.add_apply,
    Pi.sub_apply, mem_univ_pi, abs_le, ← forall_and]

/-- Each slice is compact, including when some of its intervals are empty. -/
theorem isCompact_slice (a b s : ι → ℝ) : IsCompact (slice a b s) := by
  rw [slice_eq_pi]
  apply isCompact_univ_pi
  intro i
  rw [slice_eq_Icc]
  exact isCompact_Icc

variable [Fintype ι]

/-- The slice volume is the product of the full interval lengths at any midpoint. -/
theorem volume_real_slice (a b s : ι → ℝ) :
    volume.real (slice a b s) = ∏ i, 2 * Scalar.ℓ (a i) (b i) (s i) := by
  rw [slice_eq_pi, Measure.real, volume_pi, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← half_length, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rfl

/-- For positive half-widths, normalizing the slice gives the product of trapezoids. -/
theorem density_eq_prod (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (s : ι → ℝ) :
    2 ^ Fintype.card ι * volume.real (slice a b s) /
      (volume.real (Icc (-a) a) * volume.real (Icc (-b) b)) =
      ∏ i, Scalar.f (a i) (b i) (s i) := by
  rw [volume_real_slice, CubeGap.volume_real_symm ha, CubeGap.volume_real_symm hb,
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold Scalar.f
  ring

private theorem volume_box_pos (ha : ∀ i, 0 < a i) : 0 < volume (Icc (-a) a) := by
  refine (ENNReal.toReal_pos_iff.mp ?_).1
  rw [← Measure.real, CubeGap.volume_real_symm ha]
  exact Finset.prod_pos fun i _ => mul_pos (by norm_num) (ha i)

/-- In extended reals the density contains both uniform factors and the Jacobian. -/
theorem ofReal_prod_f (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (s : ι → ℝ) :
    ENNReal.ofReal (∏ i, Scalar.f (a i) (b i) (s i)) =
      (volume (Icc (-a) a))⁻¹ * ((volume (Icc (-b) b))⁻¹ *
        (ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι) * volume (slice a b s))) := by
  have hA := MidpointLaw.volumeReal_pos isCompact_Icc (volume_box_pos ha)
  have hB := MidpointLaw.volumeReal_pos isCompact_Icc (volume_box_pos hb)
  rw [← density_eq_prod ha hb, ENNReal.ofReal_div_of_pos (mul_pos hA hB),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hA.le, Measure.real, Measure.real,
    Measure.real, ENNReal.ofReal_toReal (isCompact_slice a b s).measure_lt_top.ne,
    ENNReal.ofReal_toReal isCompact_Icc.measure_lt_top.ne,
    ENNReal.ofReal_toReal isCompact_Icc.measure_lt_top.ne, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (volume_box_pos ha).ne') (Or.inr (volume_box_pos hb).ne')]
  ac_rfl

/-- For positive half-widths the joint density is the product of the scalar laws. -/
theorem withDensity_eq_pi (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (volume.withDensity fun s : ι → ℝ =>
      ENNReal.ofReal (∏ i, Scalar.f (a i) (b i) (s i))) =
    Measure.pi (fun i => volume.withDensity fun u => ENNReal.ofReal (Scalar.f (a i) (b i) u)) := by
  let f := fun i => Scalar.f (a i) (b i)
  have hp : ∀ i, IsProbabilityMeasure (volume.withDensity fun u => ENNReal.ofReal (f i u)) :=
    fun i => trapezoid_probability (ha i) (hb i)
  refine (Measure.pi_eq fun t ht => ?_).symm
  have hi : ∀ i, Integrable (f i) (volume.restrict (t i)) :=
    fun i => (Scalar.integrable_trapezoid (ha i) (hb i)).1.restrict
  have hn : ∀ i u, 0 ≤ f i u := fun i => Scalar.f_nonneg (ha i) (hb i)
  rw [withDensity_apply _ (MeasurableSet.univ_pi ht), volume_pi, Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
      (ae_of_all _ fun s => Finset.prod_nonneg fun i _ => hn i (s i)),
    integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ) f]
  have he (i : ι) :
      (volume.withDensity fun u => ENNReal.ofReal (f i u)) (t i) =
        ENNReal.ofReal (∫ u in t i, f i u) := by
    rw [withDensity_apply _ (ht i), ofReal_integral_eq_lintegral_ofReal (hi i)
      (ae_of_all _ (hn i))]
  change _ = ∏ i, (volume.withDensity fun u => ENNReal.ofReal (f i u)) (t i)
  simp_rw [he]
  have hnn (i : ι) : 0 ≤ ∫ u in t i, f i u := integral_nonneg (hn i)
  apply (ENNReal.toReal_eq_toReal_iff' ENNReal.ofReal_ne_top
    (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)).mp
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => hnn i), ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => (ENNReal.toReal_ofReal (hnn i)).symm

/-- For positive half-widths, projection onto any coordinate gives its scalar trapezoid. -/
theorem map_eval_density (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (i : ι) :
    (volume.withDensity fun s : ι → ℝ =>
      ENNReal.ofReal (∏ j, Scalar.f (a j) (b j) (s j))).map (fun s => s i) =
    volume.withDensity (fun u => ENNReal.ofReal (Scalar.f (a i) (b i) u)) := by
  let μ := fun j => volume.withDensity fun u => ENNReal.ofReal (Scalar.f (a j) (b j) u)
  have hp : ∀ j, IsProbabilityMeasure (μ j) := fun j => trapezoid_probability (ha j) (hb j)
  rw [withDensity_eq_pi ha hb]
  exact (measurePreserving_eval μ i).map_eq

/-- The product density in extended reals is measurable for arbitrary half-widths. -/
theorem measurable_prod_f (a b : ι → ℝ) :
    Measurable (fun s : ι → ℝ => ENNReal.ofReal (∏ i, Scalar.f (a i) (b i) (s i))) := by
  apply Measurable.ennreal_ofReal
  apply Finset.measurable_prod
  intro i _
  exact ((Scalar.continuous_ℓ (a i) (b i)).measurable.comp
    (measurable_pi_apply i)).div_const _

/-- Restricting the two endpoints to their boxes restricts the half-difference to a slice. -/
theorem lintegral_prod_restrict (a b : ι → ℝ)
    {F : (ι → ℝ) × (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p in Icc (-a) a ×ˢ Icc (-b) b, F p ∂volume.prod volume) =
      ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι) *
        ∫⁻ s, ∫⁻ t in slice a b s, F (s + t, s - t) := by
  rw [← lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc),
    MidpointLaw.lintegral_midpoint_change
      (hF.indicator (measurableSet_Icc.prod measurableSet_Icc))]
  congr 1
  apply lintegral_congr
  intro s
  rw [← lintegral_indicator (isCompact_slice a b s).measurableSet]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ slice a b s
  · rw [indicator_of_mem (show (s + t, s - t) ∈ Icc (-a) a ×ˢ Icc (-b) b from ht),
      indicator_of_mem ht]
  · rw [indicator_of_notMem (show (s + t, s - t) ∉ Icc (-a) a ×ˢ Icc (-b) b from ht),
      indicator_of_notMem ht]

/-- Independent uniforms on two positive boxes disintegrate over the midpoint with
uniform half-difference on the slice, for every nonnegative measurable test. -/
theorem lintegral_uniform_prod (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {F : (ι → ℝ) × (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂(uniform (Icc (-a) a)).prod (uniform (Icc (-b) b))) =
      ∫⁻ s, ∫⁻ t, F (s + t, s - t) ∂uniform (slice a b s)
        ∂volume.withDensity (fun s => ENNReal.ofReal (∏ i, Scalar.f (a i) (b i) (s i))) := by
  have hA := ENNReal.inv_ne_top.mpr (volume_box_pos ha).ne'
  have hB := ENNReal.inv_ne_top.mpr (volume_box_pos hb).ne'
  rw [uniform, uniform, Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict,
    lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
    lintegral_prod_restrict a b hF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ hB, ← lintegral_const_mul' _ _ hA,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_prod_f a b)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply lintegral_congr
  intro s
  rw [Pi.mul_apply, ofReal_prod_f ha hb, uniform, lintegral_smul_measure, smul_eq_mul]
  simp only [mul_assoc]
  rw [ENNReal.mul_inv_cancel_left' (fun hz => by rw [Measure.restrict_eq_zero.mpr hz]; simp)
    (fun ht => ((isCompact_slice a b s).measure_lt_top.ne ht).elim)]

/-- For positive half-widths, almost all midpoint slices carry uniform probability. -/
theorem ae_uniform_slice_probability (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∀ᵐ s ∂volume.withDensity (fun s : ι → ℝ => ENNReal.ofReal (∏ i, Scalar.f (a i) (b i) (s i))),
      IsProbabilityMeasure (uniform (slice a b s)) := by
  rw [ae_withDensity_iff (measurable_prod_f a b)]
  filter_upwards with s hs
  refine MidpointLaw.uniform_probability (pos_iff_ne_zero.mpr ?_)
    (isCompact_slice a b s).measure_lt_top
  intro hz
  apply hs
  simp [ofReal_prod_f ha hb, hz]

/-- The midpoint of independent uniforms on two boxes with positive half-widths
has density equal to the product of the scalar trapezoids. -/
theorem map_midpoint (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ((uniform (Icc (-a) a)).prod (uniform (Icc (-b) b))).map
        (fun p => (2 : ℝ)⁻¹ • (p.1 + p.2)) =
      volume.withDensity (fun s => ENNReal.ofReal (∏ i, Scalar.f (a i) (b i) (s i))) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg (by fun_prop), lintegral_uniform_prod ha hb (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_uniform_slice_probability ha hb] with s hs
  have he (t : ι → ℝ) : (2 : ℝ)⁻¹ • (s + t + (s - t)) = s := by
    rw [show s + t + (s - t) = (2 : ℝ) • s by rw [two_smul]; abel,
      inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [he, lintegral_const, measure_univ, mul_one]

/-- For two positive boxes the midpoint law is the product of its coordinate laws. -/
theorem map_midpoint_pi (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ((uniform (Icc (-a) a)).prod (uniform (Icc (-b) b))).map
        (fun p => (2 : ℝ)⁻¹ • (p.1 + p.2)) =
      Measure.pi (fun i => volume.withDensity fun u => ENNReal.ofReal (Scalar.f (a i) (b i) u)) :=
  (map_midpoint ha hb).trans (withDensity_eq_pi ha hb)

/-- For positive half-widths, each scalar midpoint has the corresponding trapezoid law. -/
theorem map_midpoint_coord (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (i : ι) :
    ((uniform (Icc (-a) a)).prod (uniform (Icc (-b) b))).map
        (fun p => (p.1 i + p.2 i) / 2) =
      volume.withDensity (fun u => ENNReal.ofReal (Scalar.f (a i) (b i) u)) := by
  rw [← map_eval_density ha hb i, ← map_midpoint ha hb,
    Measure.map_map (measurable_pi_apply i) (by fun_prop)]
  simp only [Function.comp_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, div_eq_inv_mul]

/-- Integrate a nonnegative measurable test of one midpoint coordinate for positive boxes. -/
theorem lintegral_midpoint_coord (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (i : ι)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, g ((p.1 i + p.2 i) / 2) ∂(uniform (Icc (-a) a)).prod (uniform (Icc (-b) b))) =
      ∫⁻ u, ENNReal.ofReal (Scalar.f (a i) (b i) u) * g u := by
  have hm : Measurable (fun p : (ι → ℝ) × (ι → ℝ) => (p.1 i + p.2 i) / 2) := by fun_prop
  rw [← lintegral_map hg hm, map_midpoint_coord ha hb i]
  exact lintegral_withDensity_eq_lintegral_mul _
    (((Scalar.continuous_ℓ (a i) (b i)).measurable.div_const _).ennreal_ofReal) hg

open ProbabilityTheory in
/-- Independent random vectors uniform on positive boxes have the product midpoint density. -/
theorem hasLaw_midpoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ι → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hX : HasLaw X (uniform (Icc (-a) a)) P) (hY : HasLaw Y (uniform (Icc (-b) b)) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω => (2 : ℝ)⁻¹ • (X ω + Y ω))
      (volume.withDensity fun s => ENNReal.ofReal (∏ i, Scalar.f (a i) (b i) (s i))) P := by
  refine HasLaw.comp (Y := fun p : (ι → ℝ) × (ι → ℝ) => (2 : ℝ)⁻¹ • (p.1 + p.2))
    ?_ (hXY.hasLaw_prod hX hY)
  exact ⟨by fun_prop, map_midpoint ha hb⟩

end BlockMax.PairSlice
