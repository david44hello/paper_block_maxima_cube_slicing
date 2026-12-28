-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Independent
public import BlockMax.Budget
public import BlockMax.ConditionalCube
public import BlockMax.RadialLaw

/-! Logarithms and inverse moments of block radii and permitted widths. -/

@[expose] public section
noncomputable section
namespace BlockMax.LogWidth

open MeasureTheory Set

variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

/-- On an admissible region, each coordinate logarithm is volume integrable,
including when the region meets the coordinate hyperplane. -/
private theorem integrableOn_log_coord (hP : Admissible P) (i : Fin k) :
    IntegrableOn (fun r : Radii k => Real.log (r i)) P := by
  choose C hC using hP.upper
  let t : Radii k := fun j => max 0 (C j)
  have hbox : P ⊆ Icc 0 t := fun r hr =>
    ⟨hP.nonneg r hr, fun j => (hC j r hr).trans (le_max_right _ _)⟩
  have hlog : IntegrableOn Real.log (Icc 0 (t i)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (le_max_left 0 (C i))).mp
      intervalIntegral.intervalIntegrable_log'
  refine IntegrableOn.mono_set ?_ hbox
  rw [IntegrableOn, ← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  exact integrable_comp_eval (X := fun _ : Fin k => ℝ)
    (μ := fun j => volume.restrict (Icc 0 (t j))) (i := i) hlog

/-- For admissible `P` and positive block sizes, every log radius is integrable. -/
theorem integrable_log_radius (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k) :
    Integrable (fun x => Real.log (radius x i)) (uniform (body P m)) := by
  apply (ConditionalCube.integrable_uniform_iff hP hm).mpr
  apply (RadialLaw.integrableOn_body_iff hm hP
    (f := fun r => Real.log (r i)) (measurable_pi_apply i).log).mpr
  exact IntegrableOn.continuousOn_mul RadialLaw.continuous_density.continuousOn
    (integrableOn_log_coord hP i) hP.compact

/-- For admissible `P` and positive block sizes, the log width lies between the
integrable log radius and the integrable width almost surely. -/
theorem integrable_log_permitted (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k) :
    Integrable (fun x => Real.log (permitted P i x)) (uniform (body P m)) := by
  let _ := hP.uniform_probability hm
  refine integrable_of_le_of_le (Independent.measurable_permitted hP i).log.aestronglyMeasurable
    ?_ ?_ (integrable_log_radius hP hm i) ((hP.permitted_memLp hm i).integrable (by norm_num))
  · filter_upwards [hP.ae_body m, Independent.ae_radius_pos hP (hm i)] with x hx hr
    exact Real.log_le_log hr (hP.le_width hx i)
  · filter_upwards [Independent.ae_permitted_pos hP (hm i)] with x hx
    exact Real.log_le_self hx.le

/-- For positive block sizes and admissible `P`, an inverse power of the radius
is integrable whenever its natural exponent is below the selected block size. -/
theorem integrable_inv_pow_radius (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    {p : ℕ} (hp : p < m i) :
    Integrable (fun x => (radius x i)⁻¹ ^ p) (uniform (body P m)) := by
  apply (ConditionalCube.integrable_uniform_iff hP hm).mpr
  apply (RadialLaw.integrableOn_body_iff hm hP
    (f := fun r => (r i)⁻¹ ^ p) ((measurable_pi_apply i).inv.pow_const p)).mpr
  -- Off the null hyperplane, cancellation leaves a polynomial on the compact region.
  let g : Radii k → ℝ := fun r =>
    (∏ j ∈ Finset.univ.erase i, (2 : ℝ) ^ m j * (m j : ℝ) * r j ^ (m j - 1)) *
      ((2 : ℝ) ^ m i * (m i : ℝ) * r i ^ (m i - 1 - p))
  have hg : Continuous g := by unfold g; fun_prop
  refine (hg.continuousOn.integrableOn_compact hP.compact).congr_fun_ae ?_
  have hne : ∀ᵐ r : Radii k ∂volume, r i ≠ 0 := by
    rw [volume_pi]
    exact Measure.ae_eval_ne _ i 0
  filter_upwards [ae_restrict_of_ae hne] with r hr
  rw [RadialLaw.density, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc,
    show m i - 1 = m i - 1 - p + p by omega, pow_add, ← mul_assoc _ (_ ^ _) (_ ^ _),
    inv_pow, mul_inv_cancel_right₀ (pow_ne_zero p hr)]

/-- For positive block sizes and admissible `P`, the same inverse powers of
the permitted width are integrable by comparison with the radius. -/
theorem integrable_inv_pow_permitted (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    {p : ℕ} (hp : p < m i) :
    Integrable (fun x => (permitted P i x)⁻¹ ^ p) (uniform (body P m)) := by
  refine (integrable_inv_pow_radius hP hm i hp).mono_nonneg
    ((Independent.measurable_permitted hP i).inv.pow_const p).aestronglyMeasurable ?_ ?_
  · filter_upwards [Independent.ae_permitted_pos hP (hm i)] with x hx
    exact pow_nonneg (inv_nonneg.mpr hx.le) _
  · filter_upwards [hP.ae_body m, Independent.ae_radius_pos hP (hm i)] with x hx hr
    have hle : radius x i ≤ permitted P i x := hP.le_width hx i
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hr.le.trans hle)) (inv_anti₀ hr hle) _

/-- For admissible `P` with positive sizes, a block of size above two has
integrable inverse squared radius. -/
theorem integrable_inv_sq_radius (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    (hi : 2 < m i) :
    Integrable (fun x => (radius x i)⁻¹ ^ 2) (uniform (body P m)) :=
  integrable_inv_pow_radius hP hm i hi

/-- For admissible `P` with positive sizes, a block of size above two has
integrable inverse squared permitted width. -/
theorem integrable_inv_sq_permitted (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    (hi : 2 < m i) :
    Integrable (fun x => (permitted P i x)⁻¹ ^ 2) (uniform (body P m)) :=
  integrable_inv_pow_permitted hP hm i hi

/-- For admissible `P` with positive sizes, both width and mean width are
positive almost surely, so the log of their ratio splits. -/
private theorem log_permitted_div_meanWidth_ae (hP : Admissible P)
    (hm : ∀ j, 0 < m j) (i : Fin k) :
    (fun x => Real.log (permitted P i x / meanWidth P m i)) =ᵐ[uniform (body P m)]
      (fun x => Real.log (permitted P i x) - Real.log (meanWidth P m i)) := by
  filter_upwards [Independent.ae_permitted_pos hP (hm i)] with x hx
  exact Real.log_div hx.ne' (hP.meanWidth_pos hm i).ne'

/-- For admissible `P` and positive sizes, the log of the width normalized by
its mean is integrable. -/
theorem integrable_log_permitted_div_meanWidth (hP : Admissible P)
    (hm : ∀ j, 0 < m j) (i : Fin k) :
    Integrable (fun x => Real.log (permitted P i x / meanWidth P m i))
      (uniform (body P m)) := by
  let _ := hP.uniform_probability hm
  exact ((integrable_log_permitted hP hm i).sub (integrable_const _)).congr
    (log_permitted_div_meanWidth_ae hP hm i).symm

/-- For admissible `P` and positive sizes, subtracting the log mean width
from the mean log width gives the mean log of the normalized width. -/
theorem logMean_sub_log_meanWidth (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k) :
    logMean P m i - Real.log (meanWidth P m i) =
      ∫ x, Real.log (permitted P i x / meanWidth P m i) ∂uniform (body P m) := by
  let _ := hP.uniform_probability hm
  rw [integral_congr_ae (log_permitted_div_meanWidth_ae hP hm i),
    integral_sub (integrable_log_permitted hP hm i) (integrable_const _)]
  simp [logMean]

end BlockMax.LogWidth
