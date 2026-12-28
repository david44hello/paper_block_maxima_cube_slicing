-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Budget

/-! # Conditional cubes and covariance of block bodies
Version 1.00. Split one block from the remaining coordinates and integrate its cube fibers.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BlockMax.ConditionalCube

variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

/-- The coordinates of block `i` with the original within-block indexing. -/
abbrev Block (m : Fin k → ℕ) (i : Fin k) := Fin (m i) → ℝ

/-- All coordinates outside block `i`, still indexed by their original labels. -/
abbrev Rest (m : Fin k → ℕ) (i : Fin k) := {c : Coord m // c.1 ≠ i} → ℝ

/-- Split a point into block `i` and its complement. -/
def splitBlock (m : Fin k → ℕ) (i : Fin k) : Point m ≃ᵐ Block m i × Rest m i :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Coord m => ℝ) (fun c => c.1 = i)).trans
    ((MeasurableEquiv.piCongrLeft (fun _ => ℝ)
      (Equiv.sigmaSubtype (β := fun j => Fin (m j)) i).symm).symm.prodCongr
        (MeasurableEquiv.refl _))

/-- Splitting the sigma index into a full block and the rest preserves Lebesgue volume. -/
theorem volume_preserving_splitBlock (m : Fin k → ℕ) (i : Fin k) :
    MeasurePreserving (splitBlock m i) volume (volume.prod volume) := by
  have h := volume_measurePreserving_piCongrLeft (fun _ => ℝ)
    (Equiv.sigmaSubtype (β := fun j => Fin (m j)) i).symm
  exact (h.symm.prod (MeasurePreserving.id (volume : Measure (Rest m i)))).comp
    (volume_preserving_piEquivPiSubtypeProd (fun _ : Coord m => ℝ) (fun c => c.1 = i))

@[simp] theorem splitBlock_fst (x : Point m) (i : Fin k) (a : Fin (m i)) :
    (splitBlock m i x).1 a = x ⟨i, a⟩ := rfl

@[simp] theorem splitBlock_snd (x : Point m) (i : Fin k) (c : {c : Coord m // c.1 ≠ i}) :
    (splitBlock m i x).2 c = x c.val := rfl

/-- Insert the full block `u` into the complementary coordinates `y`. -/
def assemble (i : Fin k) (u : Block m i) (y : Rest m i) : Point m :=
  (splitBlock m i).symm (u, y)

@[simp] theorem splitBlock_assemble (i : Fin k) (u : Block m i) (y : Rest m i) :
    splitBlock m i (assemble i u y) = (u, y) :=
  (splitBlock m i).apply_symm_apply _

@[simp] theorem assemble_same (i : Fin k) (u : Block m i) (y : Rest m i) (a : Fin (m i)) :
    assemble i u y ⟨i, a⟩ = u a := by
  exact congrArg (fun p => p.1 a) (splitBlock_assemble i u y)

theorem assemble_other (i : Fin k) (u : Block m i) (y : Rest m i) {c : Coord m}
    (hc : c.1 ≠ i) : assemble i u y c = y ⟨c, hc⟩ := by
  exact congrArg (fun p => p.2 ⟨c, hc⟩) (splitBlock_assemble i u y)

/-- Fubini for any integrable function of the full point, with block `i` integrated first. -/
theorem integral_splitBlock (i : Fin k) {f : Point m → ℝ} (hf : Integrable f) :
    (∫ x, f x) = ∫ y : Rest m i, ∫ u : Block m i, f (assemble i u y) := by
  have h := (volume_preserving_splitBlock m i).symm
  rw [← h.integral_comp' f]
  exact integral_prod_symm _ (h.integrable_comp_of_integrable hf)

/-- Fiber of an arbitrary set at fixed complementary coordinates. -/
def fiber (K : Set (Point m)) (i : Fin k) (y : Rest m i) : Set (Block m i) :=
  (fun u => assemble i u y) ⁻¹' K

/-- Fibers of measurable sets are measurable. -/
theorem measurableSet_fiber {K : Set (Point m)} (hK : MeasurableSet K) (i : Fin k)
    (y : Rest m i) : MeasurableSet (fiber K i y) :=
  hK.preimage ((splitBlock m i).symm.measurable.comp (measurable_id.prodMk measurable_const))

/-- Fubini on a measurable set for an integrable function, integrating block `i` first. -/
theorem setIntegral_splitBlock {K : Set (Point m)} (hK : MeasurableSet K) (i : Fin k)
    {f : Point m → ℝ} (hf : IntegrableOn f K) :
    (∫ x in K, f x) = ∫ y : Rest m i, ∫ u in fiber K i y, f (assemble i u y) := by
  rw [← integral_indicator hK, integral_splitBlock i ((integrable_indicator_iff hK).mpr hf)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  exact integral_indicator (measurableSet_fiber hK i y) (f := fun u => f (assemble i u y))

/-- The centered cube of radius `b` in dimension `d`. -/
def cube (d : ℕ) (b : ℝ) : Set (Fin d → ℝ) :=
  Icc (-(fun _ => b)) (fun _ => b)

/-- Membership in a cube of nonnegative radius is a sup norm bound. -/
theorem mem_cube_iff {d : ℕ} {b : ℝ} (hb : 0 ≤ b) (u : Fin d → ℝ) :
    u ∈ cube d b ↔ ‖u‖ ≤ b := by
  rw [pi_norm_le_iff_of_nonneg hb]
  simp only [Real.norm_eq_abs, abs_le, forall_and, cube, mem_Icc, Pi.le_def, Pi.neg_apply]

/-- Replacing the block changes precisely its own radius. -/
theorem radius_assemble (i : Fin k) (u v : Block m i) (y : Rest m i) :
    radius (assemble i u y) = Function.update (radius (assemble i v y)) i ‖u‖ := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [radius]
  · rw [Function.update_of_ne hj]
    unfold radius
    exact congrArg norm (funext fun a => (assemble_other i u y (c := ⟨j, a⟩) hj).trans
      (assemble_other i v y (c := ⟨j, a⟩) hj).symm)

/-- The permitted radius depends only on the complementary coordinates. -/
theorem permitted_assemble (P : Set (Radii k)) (i : Fin k) (u v : Block m i) (y : Rest m i) :
    permitted P i (assemble i u y) = permitted P i (assemble i v y) := by
  simp only [permitted, width, radius_assemble i u v y, Function.update_idem]

/-- With admissible radii, any point of a nonempty fiber determines its whole cube. -/
theorem fiber_eq_cube (hP : Admissible P) (i : Fin k) {y : Rest m i} {v : Block m i}
    (hv : assemble i v y ∈ body P m) :
    fiber (body P m) i y = cube (m i) (permitted P i (assemble i v y)) := by
  have hr : radius (assemble i v y) ∈ P := hv
  have hb : 0 ≤ permitted P i (assemble i v y) :=
    (radius_nonneg _ i).trans (hP.le_width hr i)
  ext u
  change radius (assemble i u y) ∈ P ↔ _
  rw [radius_assemble i u v y, hP.fiber_iff hr, mem_Icc, mem_cube_iff hb,
    and_iff_right (norm_nonneg _)]
  rfl

/-- Projection onto the complementary coordinates. -/
def rest (i : Fin k) (x : Point m) : Rest m i := (splitBlock m i x).2

@[fun_prop] theorem measurable_rest (m : Fin k → ℕ) (i : Fin k) :
    Measurable (rest (m := m) i) :=
  (splitBlock m i).measurable.snd

@[simp] theorem rest_assemble (i : Fin k) (u : Block m i) (y : Rest m i) :
    rest i (assemble i u y) = y := by
  rw [rest, splitBlock_assemble]

/-- For a measurable set, the volume of the fiber varies measurably with the rest. -/
theorem measurable_volume_fiber {K : Set (Point m)} (hK : MeasurableSet K) (i : Fin k) :
    Measurable (fun y => volume (fiber K i y)) :=
  measurable_measure_prodMk_right (μ := volume) (hK.preimage (splitBlock m i).symm.measurable)

/-- Projected Lebesgue measure on a measurable set has density equal to the fiber volume. -/
theorem map_rest_restrict {K : Set (Point m)} (hK : MeasurableSet K) (i : Fin k) :
    (volume.restrict K).map (rest i) =
      volume.withDensity (fun y => volume (fiber K i y)) := by
  ext s hs
  have hr := hs.preimage (measurable_rest m i)
  rw [Measure.map_apply (measurable_rest m i) hs, Measure.restrict_apply hr,
    ← (volume_preserving_splitBlock m i).symm.measure_preimage_equiv,
    Measure.prod_apply_symm ((hr.inter hK).preimage (splitBlock m i).symm.measurable),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun y => ?_
  have he : (fun u => (u, y)) ⁻¹' ((splitBlock m i).symm ⁻¹' (rest i ⁻¹' s ∩ K)) =
      {u | y ∈ s ∧ u ∈ fiber K i y} := by
    ext u
    change (rest i (assemble i u y) ∈ s ∧ assemble i u y ∈ K) ↔ _
    rw [rest_assemble]
    rfl
  rw [he]
  by_cases hy : y ∈ s <;> simp [hy]

/-- Every fiber of an admissible body has finite volume, including empty fibers. -/
theorem volume_fiber_lt_top (hP : Admissible P) (i : Fin k) (y : Rest m i) :
    volume (fiber (body P m) i y) < ∞ := by
  rcases (fiber (body P m) i y).eq_empty_or_nonempty with he | ⟨v, hv⟩
  · simp [he]
  · rw [fiber_eq_cube hP i (v := v) hv]
    exact isCompact_Icc.measure_lt_top

/-- For integrable data on a measurable set, the unnormalized fiber integral is integrable. -/
theorem integrable_fiberIntegral {K : Set (Point m)} (hK : MeasurableSet K) (i : Fin k)
    {f : Point m → ℝ} (hf : IntegrableOn f K) :
    Integrable (fun y => ∫ u in fiber K i y, f (assemble i u y)) := by
  have h := (volume_preserving_splitBlock m i).symm.integrable_comp_of_integrable
    ((integrable_indicator_iff hK).mpr hf)
  refine h.integral_prod_right.congr (ae_of_all _ fun y => ?_)
  exact integral_indicator (measurableSet_fiber hK i y) (f := fun u => f (assemble i u y))

/-- The marginal of the uniform law on a measurable set is weighted by fiber volume. -/
theorem map_rest_uniform {K : Set (Point m)} (hK : MeasurableSet K) (i : Fin k) :
    (uniform K).map (rest i) =
      (volume K)⁻¹ • volume.withDensity (fun y => volume (fiber K i y)) := by
  rw [uniform, Measure.map_smul _ (measurable_rest m i).aemeasurable, map_rest_restrict hK]

/-- Average over a fiber with its own uniform law, zero for a null fiber. -/
def fiberMean (K : Set (Point m)) (i : Fin k) (f : Point m → ℝ) (y : Rest m i) : ℝ :=
  ∫ u, f (assemble i u y) ∂uniform (fiber K i y)

/-- Multiplying by the finite fiber volume recovers the unnormalized integral. -/
theorem volume_mul_fiberMean {K : Set (Point m)} (i : Fin k) (f : Point m → ℝ)
    (y : Rest m i) (ht : volume (fiber K i y) < ∞) :
    (volume (fiber K i y)).toReal • fiberMean K i f y =
      ∫ u in fiber K i y, f (assemble i u y) := by
  by_cases hz : volume (fiber K i y) = 0
  · rw [hz, ENNReal.toReal_zero, zero_smul, Measure.restrict_eq_zero.mpr hz,
      integral_zero_measure]
  · have hp := ENNReal.toReal_pos hz ht.ne
    rw [fiberMean, uniform, integral_smul_measure, ENNReal.toReal_inv, smul_smul,
      mul_inv_cancel₀ hp.ne', one_smul]

/-- Integrability under the uniform law agrees with integrability on the admissible body
when all block sizes are positive. -/
theorem integrable_uniform_iff (hP : Admissible P) (hm : ∀ j, 0 < m j) {f : Point m → ℝ} :
    Integrable f (uniform (body P m)) ↔ IntegrableOn f (body P m) :=
  integrable_inv_smul_measure (hP.volume_pos hm).ne' (hP.body_compact m).measure_lt_top.ne

/-- For an admissible body with positive block sizes, averaging integrable data over a
block gives an integrable function of the remaining coordinates under their marginal. -/
theorem integrable_fiberMean (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    {f : Point m → ℝ} (hf : Integrable f (uniform (body P m))) :
    Integrable (fiberMean (body P m) i f) ((uniform (body P m)).map (rest i)) := by
  have hK := (hP.body_closed m).measurableSet
  rw [map_rest_uniform hK, integrable_inv_smul_measure (hP.volume_pos hm).ne'
    (hP.body_compact m).measure_lt_top.ne, integrable_withDensity_iff_integrable_smul'
      (measurable_volume_fiber hK i) (ae_of_all _ (volume_fiber_lt_top hP i))]
  exact (integrable_fiberIntegral hK i ((integrable_uniform_iff hP hm).mp hf)).congr
    (ae_of_all _ fun y => (volume_mul_fiberMean i f y (volume_fiber_lt_top hP i y)).symm)

/-- Disintegrate the uniform law of an admissible body of positive block sizes
against the marginal on the complementary coordinates. -/
theorem integral_fiberMean (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    {f : Point m → ℝ} (hf : Integrable f (uniform (body P m))) :
    (∫ x, f x ∂uniform (body P m)) =
      ∫ y, fiberMean (body P m) i f y ∂(uniform (body P m)).map (rest i) := by
  have hK := (hP.body_closed m).measurableSet
  rw [map_rest_uniform hK, uniform, integral_smul_measure, integral_smul_measure,
    setIntegral_splitBlock hK i ((integrable_uniform_iff hP hm).mp hf),
    integral_withDensity_eq_integral_toReal_smul (measurable_volume_fiber hK i)
      (ae_of_all _ (volume_fiber_lt_top hP i))]
  exact congrArg (((volume (body P m))⁻¹).toReal • ·) (integral_congr_ae
    (ae_of_all _ fun y => (volume_mul_fiberMean i f y (volume_fiber_lt_top hP i y)).symm))

/-- Restoring a point's original block recovers the point. -/
@[simp] theorem assemble_rest (i : Fin k) (x : Point m) :
    assemble i (splitBlock m i x).1 (rest i x) = x :=
  (splitBlock m i).symm_apply_apply x

/-- The realized radius after resampling is the norm of the new block. -/
@[simp] theorem radius_assemble_same (i : Fin k) (u : Block m i) (y : Rest m i) :
    radius (assemble i u y) i = ‖u‖ := by
  simp [radius]

/-- Resampling a block leaves its own permitted radius unchanged. -/
@[simp] theorem permitted_assemble_rest (P : Set (Radii k)) (i : Fin k)
    (u : Block m i) (x : Point m) :
    permitted P i (assemble i u (rest i x)) = permitted P i x := by
  rw [permitted_assemble P i u (splitBlock m i x).1, assemble_rest]

/-- At a point of the admissible body the complementary coordinates specify its cube. -/
theorem fiber_rest_eq_cube (hP : Admissible P) (i : Fin k) {x : Point m}
    (hx : x ∈ body P m) :
    fiber (body P m) i (rest i x) = cube (m i) (permitted P i x) := by
  rw [fiber_eq_cube hP i (v := (splitBlock m i x).1) (by rwa [assemble_rest]), assemble_rest]

/-- Tonelli's version of conditional cube integration for an admissible body.
Nonnegative measurable data need no prior integrability bound. -/
theorem lintegral_cube (hP : Admissible P) (i : Fin k) {f : Point m → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ x, f x ∂uniform (body P m)) =
      ∫⁻ x, (∫⁻ u, f (assemble i u (rest i x)) ∂uniform (cube (m i) (permitted P i x)))
        ∂uniform (body P m) := by
  have hK := (hP.body_closed m).measurableSet
  let F := (body P m).indicator f ∘ (splitBlock m i).symm
  have hF : Measurable F := (hf.indicator hK).comp (splitBlock m i).symm.measurable
  let g := fun y => (volume (fiber (body P m) i y))⁻¹ * ∫⁻ u, F (u, y)
  have hg : Measurable g :=
    (measurable_volume_fiber hK i).inv.mul hF.lintegral_prod_left'
  have hfiber (y : Rest m i) :
      (∫⁻ u, F (u, y)) = ∫⁻ u in fiber (body P m) i y, f (assemble i u y) :=
    lintegral_indicator (measurableSet_fiber hK i y) (fun u => f (assemble i u y))
  have hsplit : (∫⁻ x in body P m, f x) = ∫⁻ y : Rest m i, ∫⁻ u, F (u, y) := by
    rw [← lintegral_indicator hK, ← lintegral_prod_symm F hF.aemeasurable,
      ← (volume_preserving_splitBlock m i).symm.map_eq,
      lintegral_map (hf.indicator hK) (splitBlock m i).symm.measurable]
    rfl
  calc
    _ = ∫⁻ y, g y ∂(uniform (body P m)).map (rest i) := by
      rw [map_rest_uniform hK, uniform, lintegral_smul_measure, lintegral_smul_measure,
        hsplit, lintegral_withDensity_eq_lintegral_mul _ (measurable_volume_fiber hK i) hg]
      congr 1
      refine lintegral_congr fun y => ?_
      rw [Pi.mul_apply]
      by_cases hz : volume (fiber (body P m) i y) = 0
      · rw [hz, zero_mul, hfiber, Measure.restrict_eq_zero.mpr hz]
        simp
      · dsimp only [g]
        rw [← mul_assoc, ENNReal.mul_inv_cancel hz (volume_fiber_lt_top hP i y).ne, one_mul]
    _ = _ := by
      rw [lintegral_map hg (measurable_rest m i)]
      refine lintegral_congr_ae ?_
      filter_upwards [hP.ae_body m] with x hx
      dsimp only [g]
      rw [hfiber, fiber_rest_eq_cube hP i hx, uniform, lintegral_smul_measure, smul_eq_mul]

/-- Average a function over the permitted cube, keeping every other coordinate fixed. -/
def cubeAverage (P : Set (Radii k)) (i : Fin k) (f : Point m → ℝ) (x : Point m) : ℝ :=
  ∫ u, f (assemble i u (rest i x)) ∂uniform (cube (m i) (permitted P i x))

/-- On an admissible body the cube average agrees almost surely with the fiber mean. -/
theorem cubeAverage_ae (hP : Admissible P) (i : Fin k) (f : Point m → ℝ) :
    cubeAverage P i f =ᵐ[uniform (body P m)] fiberMean (body P m) i f ∘ rest i := by
  filter_upwards [hP.ae_body m] with x hx
  rw [Function.comp_apply, fiberMean, fiber_rest_eq_cube hP i hx, cubeAverage]

/-- With admissible radii and positive block sizes, cube averaging preserves integrability. -/
theorem integrable_cubeAverage (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    {f : Point m → ℝ} (hf : Integrable f (uniform (body P m))) :
    Integrable (cubeAverage P i f) (uniform (body P m)) :=
  ((integrable_fiberMean hP hm i hf).comp_measurable (measurable_rest m i)).congr
    (cubeAverage_ae hP i f).symm

/-- With admissible radii and positive block sizes, resampling one block uniformly
from its permitted cube preserves the integral of any integrable function. -/
theorem integral_cubeAverage (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    {f : Point m → ℝ} (hf : Integrable f (uniform (body P m))) :
    (∫ x, f x ∂uniform (body P m)) = ∫ x, cubeAverage P i f x ∂uniform (body P m) := by
  rw [integral_fiberMean hP hm i hf, integral_map (measurable_rest m i).aemeasurable
    (integrable_fiberMean hP hm i hf).aestronglyMeasurable]
  exact integral_congr_ae (cubeAverage_ae hP i f).symm

/-- Conditional cube integration for integrable functions of the block and the rest
under the uniform law of an admissible body with positive block sizes. -/
theorem integral_block_rest (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    (F : Block m i → Rest m i → ℝ)
    (hF : Integrable (fun x => F (splitBlock m i x).1 (rest i x)) (uniform (body P m))) :
    (∫ x, F (splitBlock m i x).1 (rest i x) ∂uniform (body P m)) =
      ∫ x, (∫ u, F u (rest i x) ∂uniform (cube (m i) (permitted P i x)))
        ∂uniform (body P m) := by
  rw [integral_cubeAverage hP hm i hF]
  simp only [cubeAverage, splitBlock_assemble, rest_assemble]

/-- For admissible radii and positive block sizes, integrate a function of the realized
radius, permitted radius and other coordinates by averaging only the realized radius. -/
theorem integral_radius_permitted (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    (F : ℝ → ℝ → Rest m i → ℝ)
    (hF : Integrable (fun x => F (radius x i) (permitted P i x) (rest i x))
      (uniform (body P m))) :
    (∫ x, F (radius x i) (permitted P i x) (rest i x) ∂uniform (body P m)) =
      ∫ x, (∫ u, F ‖u‖ (permitted P i x) (rest i x) ∂uniform (cube (m i) (permitted P i x)))
        ∂uniform (body P m) := by
  rw [integral_cubeAverage hP hm i hF]
  simp only [cubeAverage, radius_assemble_same, permitted_assemble_rest, rest_assemble]

/-- An integrable function on an admissible body with positive block sizes is
integrable on almost every permitted cube under the corresponding uniform law. -/
theorem integrable_cube_ae (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    {f : Point m → ℝ} (hf : Integrable f (uniform (body P m))) :
    ∀ᵐ x ∂uniform (body P m), Integrable (fun u => f (assemble i u (rest i x)))
      (uniform (cube (m i) (permitted P i x))) := by
  have hK := (hP.body_closed m).measurableSet
  have h := (volume_preserving_splitBlock m i).symm.integrable_comp_of_integrable
    ((integrable_indicator_iff hK).mpr ((integrable_uniform_iff hP hm).mp hf))
  have hint : ∀ᵐ y ∂(uniform (body P m)).map (rest i),
      IntegrableOn (fun u => f (assemble i u y)) (fiber (body P m) i y) := by
    rw [map_rest_uniform hK]
    apply Measure.ae_smul_measure
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [h.prod_left_ae] with y hy
    exact (integrable_indicator_iff (measurableSet_fiber hK i y)).mp hy
  filter_upwards [hP.ae_body m, ae_of_ae_map (measurable_rest m i).aemeasurable hint] with x hx hi
  rw [← fiber_rest_eq_cube hP i hx, uniform]
  by_cases hz : volume (fiber (body P m) i (rest i x)) = 0
  · simp [Measure.restrict_eq_zero.mpr hz]
  · exact Integrable.smul_measure hi (ENNReal.inv_ne_top.mpr hz)

/-- For an integrable function on an admissible body with positive block sizes,
conditioning on all coordinates except block `i` gives its permitted cube average. -/
theorem condExp_eq_cubeAverage (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    {f : Point m → ℝ} (hf : Integrable f (uniform (body P m))) :
    condExp (MeasurableSpace.comap (rest i) inferInstance) (uniform (body P m)) f
      =ᵐ[uniform (body P m)] cubeAverage P i f := by
  let _ := hP.uniform_probability hm
  have hr := measurable_rest m i
  refine (ae_eq_condExp_of_forall_setIntegral_eq hr.comap_le hf
    (fun _ _ _ => (integrable_cubeAverage hP hm i hf).integrableOn) ?_ ?_).symm
  · rintro s ⟨t, ht, rfl⟩ _
    rw [← integral_indicator (hr ht), ← integral_indicator (hr ht),
      integral_cubeAverage hP hm i (hf.indicator (hr ht))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : rest i x ∈ t <;> simp [cubeAverage, indicator, hx]
  · have hg := (integrable_fiberMean hP hm i hf).aestronglyMeasurable
    refine ⟨hg.mk _ ∘ rest i, hg.stronglyMeasurable_mk.comp_measurable
      (Measurable.of_comap_le le_rfl), (cubeAverage_ae hP i f).trans ?_⟩
    exact ae_of_ae_map hr.aemeasurable hg.ae_eq_mk

/-- A coordinate of a point sampled uniformly from a set is almost surely nonzero. -/
theorem coord_ne_zero_ae (K : Set (Point m)) (c : Coord m) :
    ∀ᵐ x ∂uniform K, x c ≠ 0 := by
  apply Measure.ae_smul_measure
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp only [ne_eq, not_not]
  change volume ((Function.eval c : Point m → ℝ) ⁻¹' ({0} : Set ℝ)) = 0
  rw [volume_pi]
  exact Measure.pi_eval_preimage_null (fun _ : Coord m => (volume : Measure ℝ)) (i := c)
    (measure_singleton (0 : ℝ))

/-- With admissible radii and a positive block size, the permitted radius is positive
almost surely, even if some boundary fibers are degenerate. -/
theorem permitted_pos_ae (hP : Admissible P) (i : Fin k) (hi : 0 < m i) :
    ∀ᵐ x ∂uniform (body P m), 0 < permitted P i x := by
  let a : Fin (m i) := ⟨0, hi⟩
  filter_upwards [hP.ae_body m, coord_ne_zero_ae (body P m) ⟨i, a⟩] with x hx hne
  have h : 0 < radius x i := (norm_pos_iff.mpr hne).trans_le
    (norm_le_pi_norm (fun j : Fin (m i) => x ⟨i, j⟩) a)
  exact h.trans_le (hP.le_width (show radius x ∈ P from hx) i)

/-- A continuous function is integrable under the uniform law of an admissible body
with positive block sizes. -/
theorem integrable_of_continuous (hP : Admissible P) (hm : ∀ j, 0 < m j)
    {f : Point m → ℝ} (hf : Continuous f) : Integrable f (uniform (body P m)) :=
  (integrable_uniform_iff hP hm).mpr (hf.continuousOn.integrableOn_compact (hP.body_compact m))

/-- Every coordinate has mean zero for admissible radii and positive block sizes. -/
theorem mean_coord (hP : Admissible P) (hm : ∀ j, 0 < m j) (c : Coord m) :
    (∫ x, x c ∂uniform (body P m)) = 0 := by
  obtain ⟨i, a⟩ := c
  have hf : Integrable (fun x => x ⟨i, a⟩) (uniform (body P m)) :=
    integrable_of_continuous hP hm (continuous_apply _)
  rw [integral_cubeAverage hP hm i hf]
  refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [permitted_pos_ae hP i (hm i)] with x hb
  simp only [cubeAverage, assemble_same]
  exact CubeGap.mean_coord_symm (a := fun _ : Fin (m i) => permitted P i x) (fun _ => hb) a

/-- With admissible radii and positive block sizes, the coordinate second moment is
one third of the second moment of its block's permitted radius. -/
theorem second_moment (hP : Admissible P) (hm : ∀ j, 0 < m j) (c : Coord m) :
    (∫ x, x c ^ 2 ∂uniform (body P m)) = second P m c.1 / 3 := by
  obtain ⟨i, a⟩ := c
  have hf : Integrable (fun x => x ⟨i, a⟩ ^ 2) (uniform (body P m)) :=
    integrable_of_continuous hP hm ((continuous_apply _).pow 2)
  rw [integral_cubeAverage hP hm i hf, second, ← integral_div]
  apply integral_congr_ae
  filter_upwards [permitted_pos_ae hP i (hm i)] with x hb
  simp only [cubeAverage, assemble_same]
  exact CubeGap.second_moment_symm (a := fun _ : Fin (m i) => permitted P i x) (fun _ => hb) a

/-- For admissible radii and positive block sizes, distinct coordinates have zero mixed
moment, whether or not the coordinates lie in the same block. -/
theorem mixed_moment (hP : Admissible P) (hm : ∀ j, 0 < m j) {c d : Coord m} (hcd : c ≠ d) :
    (∫ x, x c * x d ∂uniform (body P m)) = 0 := by
  obtain ⟨i, a⟩ := c
  have hf : Integrable (fun x => x ⟨i, a⟩ * x d) (uniform (body P m)) :=
    integrable_of_continuous hP hm ((continuous_apply _).mul (continuous_apply d))
  rw [integral_cubeAverage hP hm i hf]
  refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [permitted_pos_ae hP i (hm i)] with x hb
  by_cases hd : d.1 = i
  · obtain ⟨j, b⟩ := d
    change j = i at hd
    subst j
    have hab : a ≠ b := fun h => hcd (by rw [h])
    simp only [cubeAverage, assemble_same]
    exact CubeGap.mixed_moment_symm (a := fun _ : Fin (m i) => permitted P i x)
      (fun _ => hb) hab
  · simp only [cubeAverage, assemble_same, assemble_other i _ _ hd]
    rw [integral_mul_const]
    have hz := CubeGap.mean_coord_symm (a := fun _ : Fin (m i) => permitted P i x)
      (fun _ => hb) a
    rw [cube, hz, zero_mul]

/-- For every admissible radius set and positive block sizes, covariance is diagonal
with the entry `second P m i / 3` throughout block `i`. -/
theorem covFormula (hP : Admissible P) (hm : ∀ i, 0 < m i) : CovFormula P m := by
  unfold CovFormula
  ext c d
  simp only [cov, Matrix.of_apply, covariance, mean_coord hP hm, sub_zero]
  by_cases hcd : c = d
  · subst d
    rw [Matrix.diagonal_apply_eq]
    simpa only [sq] using second_moment hP hm c
  · rw [Matrix.diagonal_apply_ne _ hcd, mixed_moment hP hm hcd]

end BlockMax.ConditionalCube
