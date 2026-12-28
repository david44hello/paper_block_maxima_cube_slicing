-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Translate
public import BlockMax.Projection

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace BlockMax.Projection

variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

/-- Integrate over interval events in a width under the actual body law. The measure on
the right is the width law of uniform projection volume, before size bias. -/
theorem width_interval (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k)
    {f : ℝ → ℝ} (hf : Measurable f) {a b : ℝ} (ha : 0 ≤ a) :
    (∫ x in permitted P i ⁻¹' Ico a b, f (permitted P i x) ∂uniform (body P m)) =
    (mass P m i)⁻¹ * ∫ x in Ico a b, x ^ (m i) * f x ∂widthLaw P m i := by
  rw [← setIntegral_map measurableSet_Ico hf.aestronglyMeasurable
    (Independent.measurable_permitted hP i).aemeasurable, map_permitted hP,
    Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (mass_pos hP m i).le, smul_eq_mul,
    restrict_withDensity measurableSet_Ico,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rw [ENNReal.toReal_ofReal (pow_nonneg (ha.trans hx.1) _), smul_eq_mul]

/-- Translate toward the mean directly using log-concavity of survival. This formulation
does not differentiate survival, so also allows a point mass at the upper endpoint. -/
theorem width_shift (hP : Admissible P) {i : Fin k} (hi : 0 < m i)
    {d t : ℝ} (hd : 0 < d) (hs : 0 < S P m i (t+d))
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Continuous g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ y, 0 ≤ g y)
    (hfg : ∀ x ∈ Ioo 0 t, x ^ (m i) * S P m i x * f x ≤
      g (x+d) * (x+d) ^ (m i) * S P m i (x+d)) :
    (∫ x in permitted P i ⁻¹' Ico 0 t, f (permitted P i x) ∂uniform (body P m)) ≤
     ∫ x in permitted P i ⁻¹' Ico d (t+d), g (permitted P i x) ∂uniform (body P m) := by
  let _ := widthLaw_probability hP m i
  have he : Translate.survival (widthLaw P m i) = S P m i := funext (widthLaw_Ici hP m i)
  have hl : Translate.LogConcave (Translate.survival (widthLaw P m i)) := by
    rw [he]
    exact S_logConcave hP m i
  rw [width_interval hP m i hf le_rfl, width_interval hP m i hg.measurable hd.le]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (mass_pos hP m i).le)
  have htg : Continuous (fun y : ℝ => y ^ (m i) * g y) := (continuous_id.pow _).mul hg
  apply Translate.integral_Ico_le_translate hl hd (he.symm ▸ hs)
    ((measurable_id.pow_const (m i)).mul hf) htg.measurable
    (fun x hx => mul_nonneg (pow_nonneg hx.1 _) (hf₀ x))
    (fun y hy => mul_nonneg (pow_nonneg (hd.le.trans hy.1) _) (hg₀ y))
    (htg.integrableOn_Icc.mono_set Ico_subset_Icc_self)
  intro x hx
  simp only [Pi.mul_apply, id_eq]
  rcases hx.1.eq_or_lt with h | h
  · subst x
    rw [zero_pow hi.ne', zero_mul, zero_mul]
    exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (hg₀ _)) measureReal_nonneg
  · rw [he]
    convert hfg x ⟨h,hx.2⟩ using 1 <;> ring

end BlockMax.Projection
