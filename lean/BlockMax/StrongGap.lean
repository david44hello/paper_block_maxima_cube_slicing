-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory

namespace BlockMax.StrongGap

/-- Scalar relative entropy dominates the square error on the positive interval bounded by M. -/
theorem log_gap {x y M : ℝ} (hx : 0 < x) (hy : 0 < y) (hxM : x ≤ M) (hyM : y ≤ M) :
    (x - y)^2 / (2*M) ≤ x * Real.log (x/y) - x + y := by
  have hM : 0 < M := hy.trans_le hyM
  let F : ℝ → ℝ :=
    fun z => z * Real.log (z / y) - z + y - (z - y)^2 / (2 * M)
  have hderiv (z : ℝ) (hz : 0 < z) :
      HasDerivAt F (Real.log (z / y) - (z - y) / M) z := by
    have hlog : HasDerivAt (fun t : ℝ => Real.log (t / y)) (1 / z) z := by
      have hd :
          HasDerivAt (fun t : ℝ => Real.log (t / y))
            ((1 / y) / (z / y)) z :=
        ((hasDerivAt_id z).div_const y).log (div_ne_zero hz.ne' hy.ne')
      have he : (1 / y) / (z / y) = 1 / z := by
        field_simp [hz.ne', hy.ne']
      rw [he] at hd
      exact hd
    convert
      ((((hasDerivAt_id z).mul hlog).sub (hasDerivAt_id z)).add_const y).sub
        ((((hasDerivAt_id z).sub_const y).pow 2).div_const (2 * M)) using 1 <;>
      dsimp [F] <;>
      first
      | rfl
      | (field_simp [hz.ne', hy.ne', hM.ne']; ring)
  have hderiv_nonneg (z : ℝ) (hyz : y ≤ z) (hzM : z ≤ M) :
      0 ≤ Real.log (z / y) - (z - y) / M := by
    have hz : 0 < z := hy.trans_le hyz
    have hlog := Real.log_le_sub_one_of_pos (div_pos hy hz)
    rw [Real.log_div hy.ne' hz.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hz.le
    have hfrac : z * (y / z - 1) = y - z := by
      field_simp [hz.ne']
    rw [hfrac] at hmul
    have hbasic : z - y ≤ z * Real.log (z / y) := by
      rw [Real.log_div hz.ne' hy.ne']
      nlinarith
    have hlog_nonneg : 0 ≤ Real.log (z / y) := by
      by_contra hneg
      have hprod : z * Real.log (z / y) < 0 :=
        mul_neg_of_pos_of_neg hz (lt_of_not_ge hneg)
      linarith
    have hcmp := mul_le_mul_of_nonneg_right hzM hlog_nonneg
    have hbound : (z - y) / M ≤ Real.log (z / y) :=
      (div_le_iff₀ hM).2 (by nlinarith)
    exact sub_nonneg.mpr hbound
  have hderiv_nonpos (z : ℝ) (hz : 0 < z) (hzy : z ≤ y) :
      Real.log (z / y) - (z - y) / M ≤ 0 := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hz hy)
    have hmul := mul_le_mul_of_nonneg_left hlog hy.le
    have hfrac : y * (z / y - 1) = z - y := by
      field_simp [hy.ne']
    rw [hfrac] at hmul
    have hlog_nonpos : Real.log (z / y) ≤ 0 := by
      by_contra hpos
      have hprod : 0 < y * Real.log (z / y) :=
        mul_pos hy (lt_of_not_ge hpos)
      linarith
    have hcmp := mul_le_mul_of_nonpos_right hyM hlog_nonpos
    have hbound : Real.log (z / y) ≤ (z - y) / M :=
      (le_div_iff₀ hM).2 (by nlinarith)
    exact sub_nonpos.mpr hbound
  have hFy : F y = 0 := by
    simp [F, hy.ne']
  by_cases hxy : y ≤ x
  · have hmono : MonotoneOn F (Set.Icc y x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc y x)
      · intro z hz
        exact (hderiv z (hy.trans_le hz.1)).continuousAt.continuousWithinAt
      · intro z hz
        have hz' : z ∈ Set.Icc y x := interior_subset hz
        exact
          (hderiv z (hy.trans_le hz'.1)).differentiableAt.differentiableWithinAt
      · intro z hz
        have hz' : z ∈ Set.Icc y x := interior_subset hz
        rw [(hderiv z (hy.trans_le hz'.1)).deriv]
        exact hderiv_nonneg z hz'.1 (hz'.2.trans hxM)
    have hcomp : F y ≤ F x :=
      hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
    rw [hFy] at hcomp
    dsimp [F] at hcomp
    linarith
  · have hxy' : x ≤ y := le_of_not_ge hxy
    have hanti : AntitoneOn F (Set.Icc x y) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x y)
      · intro z hz
        exact (hderiv z (hx.trans_le hz.1)).continuousAt.continuousWithinAt
      · intro z hz
        have hz' : z ∈ Set.Icc x y := interior_subset hz
        exact
          (hderiv z (hx.trans_le hz'.1)).differentiableAt.differentiableWithinAt
      · intro z hz
        have hz' : z ∈ Set.Icc x y := interior_subset hz
        rw [(hderiv z (hx.trans_le hz'.1)).deriv]
        exact hderiv_nonpos z (hx.trans_le hz'.1) hz'.2
    have hcomp : F y ≤ F x :=
      hanti ⟨le_rfl, hxy'⟩ ⟨hxy', le_rfl⟩ hxy'
    rw [hFy] at hcomp
    dsimp [F] at hcomp
    linarith

/-- Jensen gap for positive bounded symbol probabilities on a probability space. -/
theorem symbol_gain {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → ℝ) (M : ℝ) (hp : ∀ᵐ x ∂μ, 0 < p x ∧ p x ≤ M)
    (h : Integrable p μ) (hlog : Integrable (fun x => p x * Real.log (p x)) μ)
    (hsq : Integrable (fun x => (p x - ∫ y, p y ∂μ)^2) μ) :
    (∫ x, (p x - ∫ y, p y ∂μ)^2 ∂μ) / (2*M) ≤
      (∫ x, p x * Real.log (p x) ∂μ) - (∫ x, p x ∂μ) * Real.log (∫ x, p x ∂μ) := by
  let a : ℝ := ∫ z, p z ∂μ
  have hnonneg : ∀ᵐ z ∂μ, 0 ≤ p z :=
    hp.mono fun _ hz => hz.1.le
  have ha_pos : 0 < a := by
    have ha_nonneg : 0 ≤ a := integral_nonneg_of_ae hnonneg
    by_contra hnot
    have ha_zero : a = 0 :=
      le_antisymm (le_of_not_gt hnot) ha_nonneg
    have hp_zero : ∀ᵐ z ∂μ, p z = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg h).1 ha_zero
    obtain ⟨z, hz, hz_zero⟩ := (hp.and hp_zero).exists
    exact hz.1.ne' hz_zero
  have haM : a ≤ M := by
    calc
      a ≤ ∫ _z, M ∂μ :=
        integral_mono_ae h (integrable_const M) (hp.mono fun _ hz => hz.2)
      _ = M := by simp
  have hpoint : ∀ᵐ z ∂μ,
      (p z - a)^2 / (2 * M) ≤
        p z * Real.log (p z) - p z * Real.log a - p z + a := by
    filter_upwards [hp] with z hz
    have hi := log_gap hz.1 ha_pos hz.2 haM
    rw [Real.log_div hz.1.ne' ha_pos.ne', mul_sub] at hi
    exact hi
  have hR : Integrable
      (fun z => p z * Real.log (p z) - p z * Real.log a - p z + a) μ :=
    ((hlog.sub (h.mul_const (Real.log a))).sub h).add (integrable_const a)
  have hi := integral_mono_ae (hsq.div_const (2 * M)) hR hpoint
  rw [integral_div,
    integral_add
      (f := fun z => p z * Real.log (p z) - p z * Real.log a - p z)
      (g := fun _ : Ω => a)
      ((hlog.sub (h.mul_const (Real.log a))).sub h) (integrable_const a),
    integral_sub
      (f := fun z => p z * Real.log (p z) - p z * Real.log a)
      (g := p)
      (hlog.sub (h.mul_const (Real.log a))) h,
    integral_sub
      (f := fun z => p z * Real.log (p z))
      (g := fun z => p z * Real.log a)
      hlog (h.mul_const (Real.log a)),
    integral_mul_const] at hi
  simpa [a] using hi

end BlockMax.StrongGap
