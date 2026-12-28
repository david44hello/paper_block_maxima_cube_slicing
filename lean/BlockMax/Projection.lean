-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Survival
public import BlockMax.ConditionalCube
public import BlockMax.Independent

@[expose] public section
noncomputable section
namespace BlockMax.Projection

open MeasureTheory Set Filter ConditionalCube
open scoped ENNReal

variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

/-- The projection of the body onto all coordinates outside block `i`. -/
def Y (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) : Set (Rest m i) :=
  rest i '' body P m

/-- Permitted width as a function of the remaining coordinates. -/
def W (P : Set (Radii k)) (i : Fin k) (y : Rest m i) : ℝ :=
  permitted P i (assemble i 0 y)

/-- Normalized volume on the projection, including zero-dimensional projections. -/
def μ₀ (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) : Measure (Rest m i) :=
  uniform (Y P m i)

/-- Inclusive survival of the width under normalized projection volume. -/
def S (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (t : ℝ) : ℝ :=
  (μ₀ P m i).real {y | t ≤ W P i y}

/-- Coordinate projection is continuous for every choice of block sizes. -/
theorem continuous_rest (m : Fin k → ℕ) (i : Fin k) :
    Continuous (rest (m := m) i) :=
  continuous_pi fun c => continuous_apply c.val

/-- The projection of an admissible body is compact. -/
theorem Y_compact (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    IsCompact (Y P m i) :=
  (hP.body_compact m).image (continuous_rest m i)

/-- For admissible radii the projection is measurable. -/
theorem measurableSet_Y (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    MeasurableSet (Y P m i) :=
  (Y_compact hP m i).measurableSet

/-- Projection preserves the permitted width at every point. -/
@[simp] theorem W_rest (P : Set (Radii k)) (i : Fin k) (x : Point m) :
    W P i (rest i x) = permitted P i x :=
  permitted_assemble_rest P i 0 x

/-- For admissible radii the width is measurable on the entire complementary space. -/
theorem measurable_W (hP : Admissible P) (i : Fin k) :
    Measurable (W (m := m) P i) :=
  (Independent.measurable_permitted hP i).comp
    ((splitBlock m i).symm.measurable.comp (measurable_const.prodMk measurable_id))

/-- For admissible radii the width is nonnegative even off the projection. -/
theorem W_nonneg (hP : Admissible P) (i : Fin k) (y : Rest m i) :
    0 ≤ W P i y := by
  rw [W, permitted, Independent.width_eq_sectionWidth hP]
  exact Relative.sectionWidth_nonneg hP.compact i _

/-- Over a point of the projection the admissible fiber is a centered cube. -/
theorem fiber_eq (hP : Admissible P) (i : Fin k) {y : Rest m i} (hy : y ∈ Y P m i) :
    fiber (body P m) i y = cube (m i) (W P i y) := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [W_rest, fiber_rest_eq_cube hP i hx]

/-- Slicing a measurable event in an admissible body over the projection. -/
theorem volume_inter_body (hP : Admissible P) (i : Fin k)
    {s : Set (Point m)} (hs : MeasurableSet s) :
    volume (s ∩ body P m) =
      ∫⁻ y in Y P m i, volume ((fun u => assemble i u y) ⁻¹' s ∩ cube (m i) (W P i y)) := by
  rw [← (volume_preserving_splitBlock m i).symm.measure_preimage_equiv,
    Measure.prod_apply_symm ((hs.inter (hP.body_closed m).measurableSet).preimage
      (splitBlock m i).symm.measurable), ← lintegral_indicator (measurableSet_Y hP m i)]
  refine lintegral_congr fun y => ?_
  change volume ((fun u => assemble i u y) ⁻¹' s ∩ fiber (body P m) i y) = _
  by_cases hy : y ∈ Y P m i
  · rw [indicator_of_mem hy, fiber_eq hP i hy]
  · have he : fiber (body P m) i y = ∅ := by
      exact eq_empty_of_forall_notMem fun u hu => hy ⟨assemble i u y, hu, rest_assemble i u y⟩
    rw [indicator_of_notMem hy, he, inter_empty, measure_empty]

/-- An admissible body has positive volume for arbitrary block sizes. -/
private theorem body_volume_pos (hP : Admissible P) (m : Fin k → ℕ) :
    0 < volume (body P m) := by
  have h := (Independent.uniform_probability hP m).measure_univ
  by_contra! he
  rw [uniform, Measure.restrict_eq_zero.mpr (nonpos_iff_eq_zero.mp he), smul_zero,
    FunLike.coe_zero, Pi.zero_apply] at h
  exact zero_ne_one h

/-- The projection of an admissible body has positive volume, also for one block. -/
theorem Y_volume_pos (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    0 < volume (Y P m i) := by
  by_contra! he
  have h := volume_inter_body (m := m) hP i MeasurableSet.univ
  rw [univ_inter, Measure.restrict_eq_zero.mpr (nonpos_iff_eq_zero.mp he),
    lintegral_zero_measure] at h
  exact (body_volume_pos hP m).ne' h

/-- Admissibility makes normalized projection volume a probability measure. -/
theorem μ₀_probability (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    IsProbabilityMeasure (μ₀ P m i) := by
  constructor
  rw [μ₀, uniform, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    smul_eq_mul, ENNReal.inv_mul_cancel (Y_volume_pos hP m i).ne'
      (Y_compact hP m i).measure_lt_top.ne]

/-- Normalized projection volume is concentrated on the admissible projection. -/
theorem ae_Y (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    ∀ᵐ y ∂μ₀ P m i, y ∈ Y P m i :=
  Measure.ae_smul_measure (ae_restrict_mem (measurableSet_Y hP m i)) _

/-- Under admissibility the support of projection volume lies in the compact projection. -/
theorem μ₀_support (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    (μ₀ P m i).support ⊆ Y P m i :=
  Measure.support_subset_of_isClosed (Y_compact hP m i).isClosed (ae_Y hP m i)

/-! ### Projected superlevel sets -/

/-- The part of the projection with permitted width at least `t`. -/
def level (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (t : ℝ) : Set (Rest m i) :=
  {y ∈ Y P m i | t ≤ W P i y}

/-- The projected level set is the image of the corresponding body level set. -/
theorem level_eq_image (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (t : ℝ) :
    level P m i t = rest i '' Survival.level P m i t := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ht⟩
    exact ⟨x, ⟨hx, (W_rest P i x) ▸ ht⟩, rfl⟩
  · rintro ⟨x, ⟨hx, ht⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, by rwa [W_rest]⟩

/-- Under admissibility the projected level sets are compact for all real thresholds. -/
theorem level_compact (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) (t : ℝ) :
    IsCompact (level P m i t) := by
  rw [level_eq_image]
  exact (Survival.level_compact hP m i t).image (continuous_rest m i)

/-- For admissible radii, convex interpolation preserves the interpolated threshold. -/
theorem level_interpolate (hP : Admissible P) {i : Fin k} {s t a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {x y : Rest m i} (hx : x ∈ level P m i s) (hy : y ∈ level P m i t) :
    a • x + b • y ∈ level P m i (a * s + b * t) := by
  rw [level_eq_image] at hx hy ⊢
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨_, Survival.level_interpolate hP ha hb hab hu hv, rfl⟩

/-- The projection of an admissible body is convex. -/
theorem Y_convex (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    Convex ℝ (Y P m i) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  exact ⟨_, hP.body_convex m hx hy ha hb hab, rfl⟩

/-- Under admissibility the permitted width is concave on the projection. -/
theorem W_concaveOn (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    ConcaveOn ℝ (Y P m i) (W P i) := by
  refine ⟨Y_convex hP m i, ?_⟩
  intro x hx y hy a b ha hb hab
  exact (level_interpolate hP ha hb hab
    (show x ∈ level P m i (W P i x) from ⟨hx, le_rfl⟩)
    (show y ∈ level P m i (W P i y) from ⟨hy, le_rfl⟩)).2

/-- For admissible radii survival is the ratio of projected volumes. -/
theorem S_eq (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) (t : ℝ) :
    S P m i t = ((volume (Y P m i))⁻¹ * volume (level P m i t)).toReal := by
  rw [S, measureReal_def, μ₀, uniform, smul_apply,
    Measure.restrict_apply' (measurableSet_Y hP m i), smul_eq_mul, inter_comm]
  rfl

/-- For admissible radii projection survival is log-concave on the whole real line. -/
theorem S_logConcave (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    Survival.LogConcave (S P m i) := by
  intro s t a b ha hb hab
  rcases ha.eq_or_lt with ha | ha
  · subst a
    simp only [zero_add] at hab
    simp [hab]
  rcases hb.eq_or_lt with hb | hb
  · subst b
    simp only [add_zero] at hab
    simp [hab]
  have ms (u : ℝ) := (level_compact hP m i u).measurableSet
  have hv := Survival.volume_interpolate (ms s) (ms t) (ms (a * s + b * t)) ha hb hab
    (fun _ hx _ hy => level_interpolate hP ha.le hb.le hab hx hy)
  simp only [S_eq hP, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
    (Y_volume_pos hP m i).ne') (level_compact hP m i _).measure_lt_top.ne) ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le,
    mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ ha.le hb.le, hab, ENNReal.rpow_one]
  exact mul_le_mul_right hv _

/-- Under admissibility survival decreases as the threshold increases. -/
theorem S_antitone (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    Antitone (S P m i) := by
  let _ := μ₀_probability hP m i
  intro s t hst
  exact measureReal_mono (fun _ hy => hst.trans hy)

/-- Projection survival is measurable for admissible radii. -/
theorem measurable_S (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    Measurable (S P m i) :=
  (S_antitone hP m i).measurable

/-- Survival is nonnegative for every threshold. -/
theorem S_nonneg (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (t : ℝ) :
    0 ≤ S P m i t :=
  measureReal_nonneg

/-- For admissible radii every nonpositive threshold has survival one. -/
theorem S_eq_one (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) {t : ℝ} (ht : t ≤ 0) :
    S P m i t = 1 := by
  let _ := μ₀_probability hP m i
  have he : {y : Rest m i | t ≤ W P i y} = univ :=
    eq_univ_of_forall fun y => ht.trans (W_nonneg hP i y)
  rw [S, he, probReal_univ]

/-- Under admissibility survival is at most one for all real thresholds. -/
theorem S_le_one (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) (t : ℝ) :
    S P m i t ≤ 1 := by
  let _ := μ₀_probability hP m i
  exact (measureReal_mono (subset_univ _)).trans probReal_univ.le

/-! ### The width law and its normalizing moment -/

/-- Distribution of the permitted width under the uniform projection law. -/
def widthLaw (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) : Measure ℝ :=
  (μ₀ P m i).map (W P i)

/-- For admissible radii the projected width has a probability law. -/
theorem widthLaw_probability (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    IsProbabilityMeasure (widthLaw P m i) := by
  let _ := μ₀_probability hP m i
  unfold widthLaw
  infer_instance

/-- Inclusive tails of the projected width law recover survival for admissible radii. -/
theorem widthLaw_Ici (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) (t : ℝ) :
    (widthLaw P m i).real (Ici t) = S P m i t := by
  rw [measureReal_def, widthLaw, Measure.map_apply (measurable_W hP i) measurableSet_Ici]
  rfl

/-- The projected width law of an admissible body is supported on nonnegative values. -/
theorem widthLaw_support (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    (widthLaw P m i).support ⊆ Ici 0 := by
  apply Measure.support_subset_of_isClosed isClosed_Ici
  exact (mem_ae_map_iff (measurable_W hP i).aemeasurable measurableSet_Ici).mpr
    (Eventually.of_forall (W_nonneg hP i))

/-- Any coordinate bound on admissible radii bounds the width on the projection. -/
theorem W_le (hP : Admissible P) {i : Fin k} {C : ℝ} (hC : ∀ r ∈ P, r i ≤ C)
    {y : Rest m i} (hy : y ∈ Y P m i) : W P i y ≤ C := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [W_rest, permitted]
  simpa only [Function.update_self] using hC _ (hP.width_mem hx i)

/-- For admissible radii survival vanishes above any upper bound for block `i`. -/
theorem S_eq_zero (hP : Admissible P) (m : Fin k → ℕ) {i : Fin k} {C t : ℝ}
    (hC : ∀ r ∈ P, r i ≤ C) (ht : C < t) : S P m i t = 0 := by
  have he : level P m i t = ∅ :=
    eq_empty_of_forall_notMem fun _ hy => ht.not_ge (hy.2.trans (W_le hP hC hy.1))
  rw [S_eq hP, he, measure_empty, mul_zero, ENNReal.toReal_zero]

/-- For admissible radii the projected law is concentrated on a bounded interval. -/
theorem widthLaw_ae_Icc (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    ∃ C : ℝ, ∀ᵐ x ∂widthLaw P m i, x ∈ Icc 0 C := by
  obtain ⟨C, hC⟩ := hP.upper i
  refine ⟨C, (ae_map_iff (measurable_W hP i).aemeasurable measurableSet_Icc).mpr ?_⟩
  filter_upwards [ae_Y hP m i] with y hy
  exact ⟨W_nonneg hP i y, W_le hP hC hy⟩

/-- For admissible radii the projected width law has compact support. -/
theorem widthLaw_compact (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    IsCompact (widthLaw P m i).support := by
  obtain ⟨C, hC⟩ := widthLaw_ae_Icc hP m i
  exact isCompact_Icc.of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed isClosed_Icc hC)

/-- Under admissibility every natural power of the projected width is integrable. -/
theorem widthLaw_integrable_pow (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (widthLaw P m i) := by
  let _ := widthLaw_probability hP m i
  obtain ⟨C, hC⟩ := widthLaw_ae_Icc hP m i
  refine (integrable_const (C ^ n)).mono' (by fun_prop) ?_
  filter_upwards [hC] with x hx
  rw [Real.norm_of_nonneg (pow_nonneg hx.1 _)]
  exact pow_le_pow_left₀ hx.1 hx.2 _

/-- The common normalizer is the block-size moment under the projected width law. -/
def mass (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) : ℝ :=
  ∫ x, x ^ (m i) ∂widthLaw P m i

/-- For admissible radii the normalizer is the projection mean of the width power. -/
theorem mass_eq_integral (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    mass P m i = ∫ y, (W P i y) ^ (m i) ∂μ₀ P m i :=
  integral_map (measurable_W hP i).aemeasurable (by fun_prop)

/-- The nonnegative integral formula for the moment of an admissible projection. -/
theorem ofReal_mass (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    ENNReal.ofReal (mass P m i) =
      ∫⁻ y, ENNReal.ofReal ((W P i y) ^ (m i)) ∂μ₀ P m i := by
  obtain ⟨C, hC⟩ := widthLaw_ae_Icc hP m i
  have hn : 0 ≤ᵐ[widthLaw P m i] fun x => x ^ (m i) :=
    hC.mono fun _ hx => pow_nonneg hx.1 _
  rw [mass, ofReal_integral_eq_lintegral_ofReal (widthLaw_integrable_pow hP m i _) hn,
    widthLaw, lintegral_map (by fun_prop) (measurable_W hP i)]

/-- The sup-norm cube of any nonnegative radius has side length twice that radius. -/
theorem volume_cube (d : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    volume (cube d w) = (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (w ^ d) := by
  rw [cube, CubeGap.volume_symm, ENNReal.ofReal_pow hw]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
  norm_num

/-- Convert a cube slice formula for a measurable event into a projection integral. -/
private theorem volume_slice (hP : Admissible P) (i : Fin k)
    {s : Set (Point m)} (hs : MeasurableSet s) (g : Rest m i → ℝ≥0∞)
    (hg : ∀ y ∈ Y P m i, volume ((fun u => assemble i u y) ⁻¹' s ∩ cube (m i) (W P i y)) =
      (2 : ℝ≥0∞) ^ (m i) * g y) :
    volume (s ∩ body P m) =
      ((2 : ℝ≥0∞) ^ (m i) * volume (Y P m i)) * ∫⁻ y, g y ∂μ₀ P m i := by
  rw [volume_inter_body hP i hs, μ₀, uniform, lintegral_smul_measure, smul_eq_mul, mul_assoc,
    ENNReal.mul_inv_cancel_left (Y_volume_pos hP m i).ne' (Y_compact hP m i).measure_lt_top.ne,
    ← lintegral_const_mul' _ _ (by finiteness)]
  exact lintegral_congr_ae ((ae_restrict_mem (measurableSet_Y hP m i)).mono hg)

/-- For an admissible body, total volume factors through the projected moment. -/
theorem volume_body (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    volume (body P m) =
      ((2 : ℝ≥0∞) ^ (m i) * volume (Y P m i)) * ENNReal.ofReal (mass P m i) := by
  rw [ofReal_mass hP, ← univ_inter (body P m)]
  apply volume_slice hP i MeasurableSet.univ
  intro y _
  rw [preimage_univ, univ_inter]
  exact volume_cube _ (W_nonneg hP i y)

/-- Admissibility ensures strict positivity of the common normalizing moment. -/
theorem mass_pos (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    0 < mass P m i := by
  by_contra! h
  have hv := body_volume_pos hP m
  rw [volume_body hP m i, ENNReal.ofReal_of_nonpos h, mul_zero] at hv
  exact lt_irrefl _ hv

/-- Normalize a measurable event whose cube slices have a specified volume. -/
theorem uniform_slice (hP : Admissible P) (i : Fin k)
    {s : Set (Point m)} (hs : MeasurableSet s) (g : Rest m i → ℝ≥0∞)
    (hg : ∀ y ∈ Y P m i, volume ((fun u => assemble i u y) ⁻¹' s ∩ cube (m i) (W P i y)) =
      (2 : ℝ≥0∞) ^ (m i) * g y) :
    uniform (body P m) s = (ENNReal.ofReal (mass P m i))⁻¹ * ∫⁻ y, g y ∂μ₀ P m i := by
  apply (ENNReal.mul_right_inj (body_volume_pos hP m).ne' (hP.body_compact m).measure_lt_top.ne).mp
  rw [uniform, smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    ENNReal.mul_inv_cancel_left (body_volume_pos hP m).ne' (hP.body_compact m).measure_lt_top.ne,
    volume_slice hP i hs g hg, volume_body hP m i, mul_assoc _ (ENNReal.ofReal (mass P m i)),
    ENNReal.mul_inv_cancel_left (ENNReal.ofReal_pos.mpr (mass_pos hP m i)).ne'
      ENNReal.ofReal_ne_top]

/-- The permitted width under uniform body volume has the power-biased projection law.
Admissibility suffices, including when the selected block is zero-dimensional. -/
theorem map_permitted (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    (uniform (body P m)).map (permitted P i) =
      (ENNReal.ofReal (mass P m i))⁻¹ •
        (widthLaw P m i).withDensity (fun x => ENNReal.ofReal (x ^ (m i))) := by
  ext s hs
  have hp := Independent.measurable_permitted (m := m) hP i
  rw [Measure.map_apply hp hs, smul_apply, smul_eq_mul, withDensity_apply _ hs,
    ← lintegral_indicator hs, widthLaw,
    lintegral_map (Measurable.indicator (by fun_prop) hs) (measurable_W hP i)]
  apply uniform_slice hP i (hs.preimage hp)
  intro y _
  have hp' : (fun u : Block m i => assemble i u y) ⁻¹' (permitted P i ⁻¹' s) =
      {u | W P i y ∈ s} := by
    ext u
    simp only [mem_preimage, mem_ofPred_eq, W, permitted_assemble P i u 0 y]
  rw [hp']
  by_cases hy : W P i y ∈ s
  · simp only [hy, ofPred_true, univ_inter, indicator_of_mem, volume_cube _ (W_nonneg hP i y)]
  · simp [hy]

/-! ### Slicing by the realized radius -/

/-- Unnormalized density of the block radius on the open positive half-line. -/
def radiusDensity (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (x : ℝ) : ℝ :=
  (m i : ℝ) * x ^ (m i - 1) * S P m i x

/-- For admissible radii the unnormalized density is measurable. -/
theorem measurable_radiusDensity (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    Measurable (radiusDensity P m i) :=
  (measurable_const.mul (measurable_id.pow_const _)).mul (measurable_S hP m i)

/-- The radius density is nonnegative on the positive half-line. -/
theorem radiusDensity_nonneg (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ radiusDensity P m i x :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)) (S_nonneg P m i x)

/-- The radial factor in a positive dimension integrates to the corresponding power. -/
private theorem lintegral_radial {d : ℕ} (hd : 0 < d) {w : ℝ} (hw : 0 ≤ w) :
    (∫⁻ x in Ioc 0 w, ENNReal.ofReal ((d : ℝ) * x ^ (d - 1))) = ENNReal.ofReal (w ^ d) := by
  have hc : Continuous (fun x : ℝ => (d : ℝ) * x ^ (d - 1)) := by fun_prop
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 w)] fun x => (d : ℝ) * x ^ (d - 1) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx =>
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal
      (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hn,
    integral_const_mul, ← intervalIntegral.integral_of_le hw, integral_pow,
    ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hd, zero_pow hd.ne', sub_zero]
  have hd' : (d : ℝ) ≠ 0 := by positivity
  congr 1
  field_simp

/-- A lower radius event in a positive-dimensional cube clips its radial integral. -/
private theorem volume_norm_le_cube {d : ℕ} (hd : 0 < d) {w : ℝ} (hw : 0 ≤ w) (t : ℝ) :
    volume ({u : Fin d → ℝ | ‖u‖ ≤ t} ∩ cube d w) =
      (2 : ℝ≥0∞) ^ d * ∫⁻ x in Iic t, (Iic w).indicator
        (fun z => ENNReal.ofReal ((d : ℝ) * z ^ (d - 1))) x ∂volume.restrict (Ioi 0) := by
  rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Measure.restrict_restrict (measurableSet_Iic.inter measurableSet_Iic),
    Iic_inter_Iic, inter_comm (Iic _), Ioi_inter_Iic]
  by_cases ht : 0 ≤ t
  · have hm := le_min hw ht
    have he : {u : Fin d → ℝ | ‖u‖ ≤ t} ∩ cube d w = cube d (min w t) := by
      ext u
      simp only [mem_inter_iff, mem_ofPred_eq, mem_cube_iff hw, mem_cube_iff hm, le_min_iff,
        and_comm]
    rw [he, volume_cube _ hm, lintegral_radial hd hm]
  · have he : {u : Fin d → ℝ | ‖u‖ ≤ t} = ∅ :=
      eq_empty_of_forall_notMem fun u hu => ht ((norm_nonneg u).trans hu)
    rw [he, empty_inter, measure_empty, Ioc_eq_empty_of_le ((min_le_right w t).trans
      (le_of_not_ge ht)), setLIntegral_empty, mul_zero]

/-- Tonelli converts the width cutoff into the survival factor for admissible radii. -/
private theorem lintegral_survival (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k)
    (ν : Measure ℝ) [SFinite ν] :
    (∫⁻ y, ∫⁻ x, (Iic (W P i y)).indicator
      (fun z => ENNReal.ofReal ((m i : ℝ) * z ^ (m i - 1))) x ∂ν ∂μ₀ P m i) =
        ∫⁻ x, ENNReal.ofReal (radiusDensity P m i x) ∂ν := by
  let _ := μ₀_probability hP m i
  let g := fun z : ℝ => ENNReal.ofReal ((m i : ℝ) * z ^ (m i - 1))
  let F := fun (y : Rest m i) (x : ℝ) => (Iic (W P i y)).indicator g x
  have hg : Measurable g := by unfold g; fun_prop
  have hF : Measurable (Function.uncurry F) :=
    (hg.comp measurable_snd).indicator
      (measurableSet_le measurable_snd ((measurable_W hP i).comp measurable_fst))
  rw [lintegral_lintegral_swap (f := F) hF.aemeasurable]
  refine lintegral_congr fun x => ?_
  change (∫⁻ y, {y | x ≤ W P i y}.indicator (fun _ => g x) y ∂μ₀ P m i) = _
  rw [lintegral_indicator_const (measurableSet_le measurable_const (measurable_W hP i)),
    radiusDensity, ENNReal.ofReal_mul' (S_nonneg P m i x), S, ofReal_measureReal]

/-- In an admissible body a positive-dimensional block radius has density
`m i * x ^ (m i - 1) * S P m i x` on `x > 0`, divided by the same moment as the width law. -/
theorem map_radius (hP : Admissible P) {i : Fin k} (hi : 0 < m i) :
    (uniform (body P m)).map (fun x => radius x i) =
      (ENNReal.ofReal (mass P m i))⁻¹ • (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun x => ENNReal.ofReal (radiusDensity P m i x)) := by
  let _ := Independent.uniform_probability hP m
  apply Measure.ext_of_Iic
  intro t
  have hr : Measurable (fun x : Point m => radius x i) :=
    ((continuous_apply i).comp continuous_radius).measurable
  rw [Measure.map_apply hr measurableSet_Iic, smul_apply, smul_eq_mul,
    withDensity_apply _ measurableSet_Iic, ← lintegral_survival hP m i]
  apply uniform_slice hP i (measurableSet_Iic.preimage hr)
  intro y _
  have he : (fun u : Block m i => assemble i u y) ⁻¹'
      ((fun x => radius x i) ⁻¹' Iic t) = {u | ‖u‖ ≤ t} := by
    ext u
    simp only [mem_preimage, radius_assemble_same, mem_Iic, mem_ofPred_eq]
  rw [he]
  exact volume_norm_le_cube hi (W_nonneg hP i y) t

/-- With an empty selected block the radius law of an admissible body is the atom at zero. -/
theorem map_radius_zero (hP : Admissible P) {i : Fin k} (hi : m i = 0) :
    (uniform (body P m)).map (fun x => radius x i) = Measure.dirac 0 := by
  let _ := Independent.uniform_probability hP m
  have he : (fun x : Point m => radius x i) = fun _ => (0 : ℝ) := by
    funext x
    have hz : (fun j : Fin (m i) => x ⟨i, j⟩) = 0 := by
      funext j
      exact False.elim ((Nat.not_lt_zero j.val) (hi ▸ j.isLt))
    rw [radius, hz, norm_zero]
  rw [he, Measure.map_const, measure_univ, one_smul]

/-- The actual permitted width law of an admissible body has nonnegative support. -/
theorem map_permitted_support (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    ((uniform (body P m)).map (permitted P i)).support ⊆ Ici 0 := by
  apply Measure.support_subset_of_isClosed isClosed_Ici
  refine (mem_ae_map_iff (Independent.measurable_permitted hP i).aemeasurable
    measurableSet_Ici).mpr ?_
  filter_upwards [hP.ae_body m] with x hx
  exact (radius_nonneg x i).trans (hP.le_width hx i)

/-- The realized radius law is supported on the closed positive half-line. -/
theorem map_radius_support (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) :
    ((uniform (body P m)).map (fun x => radius x i)).support ⊆ Ici 0 := by
  apply Measure.support_subset_of_isClosed isClosed_Ici
  have hr : Measurable (fun x : Point m => radius x i) :=
    ((continuous_apply i).comp continuous_radius).measurable
  exact (mem_ae_map_iff hr.aemeasurable measurableSet_Ici).mpr
    (Eventually.of_forall fun x => radius_nonneg x i)

/-! ### Normalized density on the real line -/

/-- The normalized positive-dimensional radius density, extended by zero outside `x > 0`. -/
def radiusPDF (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) : ℝ → ℝ :=
  (Ioi (0 : ℝ)).indicator (fun x => radiusDensity P m i x / mass P m i)

/-- The normalized radius density of an admissible body is measurable. -/
theorem measurable_radiusPDF (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    Measurable (radiusPDF P m i) :=
  ((measurable_radiusDensity hP m i).div_const _).indicator measurableSet_Ioi

/-- Under admissibility the zero extension of the normalized density is nonnegative. -/
theorem radiusPDF_nonneg (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) (x : ℝ) :
    0 ≤ radiusPDF P m i x := by
  by_cases hx : 0 < x
  · rw [radiusPDF, indicator_of_mem (mem_Ioi.mpr hx)]
    exact div_nonneg (radiusDensity_nonneg P m i hx.le) (mass_pos hP m i).le
  · rw [radiusPDF, indicator_of_notMem (mt mem_Ioi.mp hx)]

/-- In positive dimension the radius of an admissible body has this Lebesgue density. -/
theorem map_radius_pdf (hP : Admissible P) {i : Fin k} (hi : 0 < m i) :
    (uniform (body P m)).map (fun x => radius x i) =
      volume.withDensity (fun x => ENNReal.ofReal (radiusPDF P m i x)) := by
  rw [map_radius hP hi, ← withDensity_smul _ (measurable_radiusDensity hP m i).ennreal_ofReal,
    ← withDensity_indicator measurableSet_Ioi]
  congr 1
  funext x
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hx, Pi.smul_apply, smul_eq_mul, radiusPDF, indicator_of_mem hx,
      ENNReal.ofReal_div_of_pos (mass_pos hP m i), div_eq_mul_inv, mul_comm]
  · rw [indicator_of_notMem hx, radiusPDF, indicator_of_notMem hx, ENNReal.ofReal_zero]

/-- On the open half-line the density is a constant times a power times survival. -/
theorem radiusPDF_of_pos (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) {x : ℝ}
    (hx : 0 < x) :
    radiusPDF P m i x = ((m i : ℝ) / mass P m i) * x ^ (m i - 1) * S P m i x := by
  rw [radiusPDF, indicator_of_mem (mem_Ioi.mpr hx), radiusDensity]
  ring

/-- For admissible radii the normalized density extended by zero is log-concave.
The power factor uses weighted arithmetic-geometric mean on the positive half-line. -/
theorem radiusPDF_logConcave (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    Survival.LogConcave (radiusPDF P m i) := by
  intro x y a b ha hb hab
  rcases ha.eq_or_lt with ha | ha
  · subst a
    simp only [zero_add] at hab
    simp [hab]
  rcases hb.eq_or_lt with hb | hb
  · subst b
    simp only [add_zero] at hab
    simp [hab]
  by_cases hx : 0 < x
  case neg =>
    have he : radiusPDF P m i x = 0 := indicator_of_notMem (mt mem_Ioi.mp hx) _
    rw [he, Real.zero_rpow ha.ne', zero_mul]
    exact radiusPDF_nonneg hP m i _
  by_cases hy : 0 < y
  case neg =>
    have he : radiusPDF P m i y = 0 := indicator_of_notMem (mt mem_Ioi.mp hy) _
    rw [he, Real.zero_rpow hb.ne', mul_zero]
    exact radiusPDF_nonneg hP m i _
  let c := (m i : ℝ) / mass P m i
  have hc : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) (mass_pos hP m i).le
  have hpow {z : ℝ} (hz : 0 < z) (r : ℝ) :
      radiusPDF P m i z ^ r = c ^ r * (z ^ r) ^ (m i - 1) * S P m i z ^ r := by
    rw [radiusPDF_of_pos P m i hz, Real.mul_rpow (mul_nonneg hc (pow_nonneg hz.le _))
      (S_nonneg P m i z), Real.mul_rpow hc (pow_nonneg hz.le _),
      ← Real.rpow_natCast_mul hz.le, mul_comm ((m i - 1 : ℕ) : ℝ), Real.rpow_mul_natCast hz.le]
  have hg := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le hx.le hy.le hab
  have hn := mul_nonneg (Real.rpow_nonneg hx.le a) (Real.rpow_nonneg hy.le b)
  rw [hpow hx, hpow hy, radiusPDF_of_pos P m i (add_pos (mul_pos ha hx) (mul_pos hb hy)),
    mul_mul_mul_comm, mul_mul_mul_comm (c ^ a), ← Real.rpow_add_of_nonneg hc ha.le hb.le,
    hab, Real.rpow_one, ← mul_pow]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hg _) hc)
    (S_logConcave hP m i x y ha.le hb.le hab)
    (mul_nonneg (Real.rpow_nonneg (S_nonneg P m i x) _)
      (Real.rpow_nonneg (S_nonneg P m i y) _))
    (mul_nonneg hc (pow_nonneg (hn.trans hg) _))

/-- In a positive-dimensional block of an admissible body the radius density integrates to one. -/
theorem integral_radiusPDF (hP : Admissible P) {i : Fin k} (hi : 0 < m i) :
    (∫ x, radiusPDF P m i x) = 1 := by
  let _ := Independent.uniform_probability hP m
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (radiusPDF_nonneg hP m i))
    (measurable_radiusPDF hP m i).aestronglyMeasurable, ← setLIntegral_univ,
    ← withDensity_apply _ MeasurableSet.univ,
    ← map_radius_pdf hP hi, measure_univ, ENNReal.toReal_one]

/-- In positive dimension the normalized radius density of an admissible body is integrable. -/
theorem integrable_radiusPDF (hP : Admissible P) {i : Fin k} (hi : 0 < m i) :
    Integrable (radiusPDF P m i) := by
  by_contra h
  exact one_ne_zero ((integral_radiusPDF hP hi).symm.trans (integral_undef h))

end BlockMax.Projection
