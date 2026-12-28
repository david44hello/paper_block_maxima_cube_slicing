-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.CompactMean
public import BlockMax.SmoothChannel

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace BlockMax.UniformAverage
open Symbols Channel

def U : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1:ℝ) 1)

instance prob : IsProbabilityMeasure U := by
  constructor
  rw [U,smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)

theorem support : ∀ᵐ y ∂U, y ∈ Icc (-1:ℝ) 1 :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

theorem integrable {f : ℝ → ℝ} (hf : Continuous f) : Integrable f U :=
  CompactMean.integrable isCompact_Icc support hf

theorem integral (f : ℝ → ℝ) :
    (∫ y, f y ∂U) = (∫ y in (-1:ℝ)..1, f y) / 2 := by
  rw [U,integral_smul_measure,intervalIntegral.integral_of_le (by norm_num),
    integral_Icc_eq_integral_Ioc,smul_eq_mul]
  norm_num
  ring

def avg (f : ℝ → ℝ) (r : ℝ) := ∫ y, f (r*y) ∂U

theorem scaled (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    avg f r = (∫ x in -r..r, f x) / (2*r) := by
  rw [avg,integral,intervalIntegral.integral_comp_mul_left f hr.ne',mul_neg_one,mul_one,
    smul_eq_mul]
  ring

/-- Varying the interval length exchanges the average for the two endpoint values. -/
theorem derivative {f : ℝ → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    r * deriv (avg f) r = (f r + f (-r))/2 - avg f r := by
  let F := fun t : ℝ => ∫ x in (0:ℝ)..t, f x
  have hF (t) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have he (t) (ht : 0 < t) : avg f t = (F t - F (-t)) / (2*t) := by
    rw [scaled f ht]
    unfold F
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
  have hd := ((hF r).sub ((hF (-r)).comp r (hasDerivAt_id' r).neg)).div
    ((hasDerivAt_id' r).const_mul 2) (by dsimp; positivity)
  rw [(hd.congr_of_eventuallyEq (show avg f =ᶠ[𝓝 r] _ from
    (lt_mem_nhds hr).mono fun t ht => he t ht)).deriv, he r hr]
  simp only [Pi.sub_apply,Function.comp_apply]
  field_simp
  ring

lemma avg_mem {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (h : ∀ x, f x ∈ Icc a b) (r : ℝ) : avg f r ∈ Icc a b := by
  have hi : Integrable (fun y : ℝ => f (r*y)) U :=
    integrable (hf.comp (continuous_const.mul continuous_id))
  unfold avg
  constructor
  · simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (integrable_const a) hi (fun x => (h _).1)
  · simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono hi (integrable_const b) (fun x => (h _).2)

theorem derivative_le {f : ℝ → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r)
    {a b : ℝ} (h : ∀ x, f x ∈ Icc a b) :
    |r * deriv (avg f) r| ≤ b - a := by
  rw [derivative hf hr]
  obtain ⟨h₁,h₂⟩ := avg_mem hf h r
  exact abs_le.mpr ⟨by linarith [(h r).1,(h (-r)).1], by linarith [(h r).2,(h (-r)).2]⟩

/-- The second uniform input contributes at most one mesh length divided by
its radius, uniformly over the shift from the first input. -/
theorem shifted_bump (j : ℕ) (x : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ y, bump ((1 - (x + s*y)/2) / mesh j) ∂U) ≤ mesh j / s := by
  let A := Icc ((2-4*mesh j-x)/s) ((2-2*mesh j-x)/s)
  have hh := mesh_pos j
  have ha : MeasurableSet A := measurableSet_Icc
  have hb (y : ℝ) : bump ((1 - (x + s*y)/2) / mesh j) ≤ A.indicator (fun _ => (1:ℝ)) y := by
    by_cases h : y ∈ A
    · rw [indicator_of_mem h]
      exact bump_le_one _
    rw [indicator_of_notMem h]
    by_contra! h'
    have hc := scaled_bump_mem h'.ne'
    apply h
    exact ⟨(div_le_iff₀ hs).mpr (by linarith [hc.2]),(le_div_iff₀ hs).mpr (by linarith [hc.1])⟩
  have hi : Integrable (fun y : ℝ => bump ((1 - (x + s*y)/2) / mesh j)) U :=
    integrable (bump_continuous.comp (by fun_prop))
  refine (integral_mono hi ((integrable_const (1:ℝ)).indicator ha) hb).trans ?_
  rw [integral_indicator_const _ ha,smul_eq_mul,mul_one,measureReal_def,U,
    smul_apply,smul_eq_mul,ENNReal.toReal_mul,Measure.restrict_apply ha]
  have hle : volume.real (A ∩ Icc (-1:ℝ) 1) ≤ volume.real A :=
    measureReal_mono inter_subset_left (by unfold A; finiteness)
  refine (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ ((2:ℝ≥0∞)⁻¹).toReal)).trans ?_
  rw [Real.volume_real_Icc_of_le (div_le_div_of_nonneg_right (by linarith) hs.le)]
  norm_num
  exact le_of_eq (by ring)

end BlockMax.UniformAverage
