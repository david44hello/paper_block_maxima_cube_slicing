-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.GaussianPosterior
public import BlockMax.PriorDensity
public import BlockMax.PrefixDefs
import all BlockMax.Leverage

@[expose] public section
noncomputable section

open MeasureTheory Matrix Filter Set
open scoped ENNReal Real
namespace BlockMax.KernelMass
open Gaussian HighLevel PrefixLaw
variable {k d : ℕ} {P : Set (Radii k)}

def factor (k : ℕ) := densityBound k * Real.sqrt (2 * π) ^ k

lemma factor_pos (k : ℕ) : 0 < factor k :=
  mul_pos (densityBound_pos _) (by positivity)

theorem dominated (hP : Admissible P) (h1 : AtOne P) (hd : 0 < d)
    {g : Radii k → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ r, g r ∂radiiLaw P (equal k d)) ≤
      ENNReal.ofReal ((∫ r in P, RadialLaw.weight (equal k d) r)⁻¹) * ∫⁻ r, g r := by
  let W := RadialLaw.weight (equal k d)
  let Z := ∫ r in P, W r
  have hm : ∀ i, 0 < equal k d i := fun _ => hd
  have hz : 0 < Z := RadialLaw.integral_weight_pos hm hP
  have hw : Continuous W := by unfold W RadialLaw.weight; fun_prop
  have hf : Measurable fun r => ENNReal.ofReal (W r / Z) :=
    (hw.measurable.div_const _).ennreal_ofReal
  rw [radiiLaw,RadialLaw.map_radius_uniform_weight hm hP,
    lintegral_withDensity_eq_lintegral_mul _ hf hg,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (lintegral_mono_ae ?_)
    (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl))
  filter_upwards [ae_restrict_mem hP.compact.measurableSet] with r hr
  have h : W r / Z ≤ Z⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (Leverage.weight_le_one hP h1 hr)
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _

theorem bound (hk : 1 ≤ k) (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d)
    {t : ℝ} (ht : 0 < t) (a b : Radii k) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (kernelCost (gamma P d) t a b x))
      ∂radiiLaw P (equal k d)) ≤ ENNReal.ofReal (factor k) := by
  have hd' : 0 < d := by omega
  have hg : Measurable (fun x => ENNReal.ofReal (Real.exp (kernelCost (gamma P d) t a b x))) := by
    unfold kernelCost energy Ridge.quad dotProduct mulVec
    fun_prop
  have hm : ∀ i, 0 < equal k d i := fun _ => hd'
  have hz := RadialLaw.integral_weight_pos hm hP
  refine (dominated hP h1 hd' hg).trans ?_
  refine (mul_le_mul_right (score_le (gamma_positive hP hd') ht a b) _).trans ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hz.le)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((inv_mul_le_iff₀ hz).mpr
    ((volume_cov hk hP h1 hd).trans_eq (mul_comm _ _))) (by positivity)

end BlockMax.KernelMass
