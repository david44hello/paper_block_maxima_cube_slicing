-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Survival
public import BlockMax.LogWidth
public import BlockMax.ExpStep

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace BlockMax
open Survival
variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

def widthBad (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) : Set (Point m) :=
  {x | Exponential.centralRadius (m i) < |relativeWidth P m i x - 1|}

def weightedTail (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) :=
  ∫ x in widthBad P m i,
    ((relativeWidth P m i x - 1)^2 + |Real.log (relativeWidth P m i x)|) ∂uniform (body P m)

lemma relwidth_pos (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    ∀ᵐ x ∂uniform (body P m), 0 < relativeWidth P m i x :=
  (Independent.ae_permitted_pos hP (hm i)).mono fun _ hx =>
    div_pos hx (hP.meanWidth_pos hm i)

lemma relwidth_mem (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    MemLp (relativeWidth P m i) 2 (uniform (body P m)) := by
  unfold relativeWidth
  simpa only [div_eq_inv_mul, Pi.smul_def, smul_eq_mul] using
    (hP.permitted_memLp hm i).const_smul (meanWidth P m i)⁻¹

lemma relwidth_mean (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    (∫ x, relativeWidth P m i x ∂uniform (body P m)) = 1 := by
  unfold relativeWidth
  rw [integral_div]
  exact div_self (hP.meanWidth_pos hm i).ne'

lemma relwidth_square (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    (∫ x, (relativeWidth P m i x - 1)^2 ∂uniform (body P m)) = v P m i := by
  simp only [relativeWidth, div_sub_one (hP.meanWidth_pos hm i).ne', div_pow, integral_div]
  rfl

lemma relwidth_square_integrable (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    Integrable (fun x => (relativeWidth P m i x - 1)^2) (uniform (body P m)) := by
  let _ := hP.uniform_probability hm
  exact ((relwidth_mem hP hm i).sub (memLp_const (1 : ℝ))).integrable_sq

lemma weightedTail_integrable (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    Integrable (fun x => (relativeWidth P m i x - 1)^2 + |Real.log (relativeWidth P m i x)|)
      (uniform (body P m)) :=
  (relwidth_square_integrable hP hm i).add
    (LogWidth.integrable_log_permitted_div_meanWidth hP hm i).abs

lemma widthBad_measurable (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    MeasurableSet (widthBad P m i) :=
  measurableSet_lt measurable_const
    ((((Independent.measurable_permitted hP i).div_const _).sub_const _).abs)

/-- Bound the logarithmic remainder directly using the tangent at the reciprocal. -/
lemma log_local {x : ℝ} (hx : 1/2 ≤ x) : x - 1 - Real.log x ≤ 2 * (x - 1)^2 := by
  have hp : 0 < x := by linarith
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at he
  have ht := mul_le_mul_of_nonneg_left he hp.le
  rw [mul_sub, mul_inv_cancel₀ hp.ne'] at ht
  apply le_of_mul_le_mul_left _ hp
  linarith only [ht,mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (x-1))]

/-- A relative bound on the two-sided weighted tail controls the entire log cost.
No lower bound for the width on its support is used. -/
theorem log_cost_from_tail (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k)
    (hδ : Exponential.centralRadius (m i) ≤ 1/2) :
    Real.log (meanWidth P m i) - logMean P m i ≤ 2 * v P m i + weightedTail P m i := by
  let _ := hP.uniform_probability hm
  let b := relativeWidth P m i
  let μ := uniform (body P m)
  let s := widthBad P m i
  let w := fun x => (b x - 1)^2 + |Real.log (b x)|
  have hw : Integrable w μ := weightedTail_integrable hP hm i
  have hs : MeasurableSet s := widthBad_measurable hP m i
  have ht : Integrable (fun x => Real.log (b x)) μ :=
    LogWidth.integrable_log_permitted_div_meanWidth hP hm i
  have hb : Integrable (fun x => b x - 1) μ :=
    ((relwidth_mem hP hm i).integrable (by norm_num)).sub (integrable_const _)
  have hsq : Integrable (fun x => (b x - 1)^2) μ := relwidth_square_integrable hP hm i
  have hcomp : (∫ x, b x - 1 - Real.log (b x) ∂μ) ≤
      ∫ x, 2 * (b x - 1)^2 + s.indicator w x ∂μ := by
    apply integral_mono (hb.sub ht) ((hsq.const_mul 2).add (hw.indicator hs))
    intro x
    change b x - 1 - Real.log (b x) ≤ 2 * (b x - 1)^2 + s.indicator w x
    by_cases h : x ∈ s
    · rw [Set.indicator_of_mem h]
      dsimp [w]
      rcases le_total (1/2:ℝ) (b x) with hx | hx
      · linarith [log_local hx,sq_nonneg (b x - 1),abs_nonneg (Real.log (b x))]
      · linarith [neg_le_abs (Real.log (b x)),sq_nonneg (b x - 1)]
    · rw [Set.indicator_of_notMem h, add_zero]
      apply log_local
      have hx : |b x - 1| ≤ Exponential.centralRadius (m i) := not_lt.mp h
      linarith [(abs_le.mp hx).1]
  rw [integral_sub hb ht,integral_sub ((relwidth_mem hP hm i).integrable (by norm_num))
    (integrable_const _),integral_const,probReal_univ,one_smul,relwidth_mean hP hm,
    integral_add (hsq.const_mul 2) (hw.indicator hs),integral_const_mul,integral_indicator hs] at hcomp
  change 1 - 1 - (∫ x, Real.log (permitted P i x / meanWidth P m i) ∂uniform (body P m)) ≤
    2 * (∫ x, (relativeWidth P m i x - 1)^2 ∂uniform (body P m)) + weightedTail P m i at hcomp
  rw [← LogWidth.logMean_sub_log_meanWidth hP hm, relwidth_square hP hm] at hcomp
  linarith

end BlockMax
