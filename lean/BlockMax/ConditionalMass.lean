-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace BlockMax.Budget

variable {Ω : Type} {F mΩ : MeasurableSpace Ω} {Q P : Measure Ω}
  [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {A : Set Ω}

/-- Conditioning Q on a positive-probability event A gives P. -/
structure Conditioning (Q P : Measure Ω) (A : Set Ω) : Prop where
  measurable : MeasurableSet A
  pos : 0 < Q A
  restrict : Q.restrict A = (Q A) • P

/-- A bounded version of the probability of A given the observations F. -/
def z (Q : Measure Ω) (A : Set Ω) (F : MeasurableSpace Ω) (x : Ω) : ℝ :=
  max 0 (min 1 ((Q⟦A | F⟧) x))

lemma z_range (Q : Measure Ω) (A : Set Ω) (F : MeasurableSpace Ω) (x : Ω) :
    z Q A F x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma z_meas (Q : Measure Ω) (A : Set Ω) (F : MeasurableSpace Ω) :
    Measurable[F] (z Q A F) :=
  measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)

lemma z_int (Q : Measure Ω) [IsProbabilityMeasure Q] (A : Set Ω) (hF : F ≤ mΩ) : Integrable (z Q A F) Q := by
  refine (integrable_const (1:ℝ)).mono' ((z_meas Q A F).mono hF le_rfl).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (z_range Q A F x).1]
    exact (z_range Q A F x).2

lemma z_eq (hA : MeasurableSet A) (hF : F ≤ mΩ) :
    z Q A F =ᵐ[Q] Q⟦A | F⟧ := by
  have hi : Integrable (A.indicator (fun _ => (1:ℝ))) Q := (integrable_const _).indicator hA
  have h₀ : 0 ≤ᵐ[Q] Q⟦A | F⟧ :=
    condExp_nonneg (ae_of_all _ fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
  have h₁ := condExp_mono (m := F) hi (integrable_const (1:ℝ)) (ae_of_all _ fun x => by
    by_cases hx : x ∈ A <;> simp [hx])
  rw [condExp_const hF] at h₁
  filter_upwards [h₀,h₁] with x hx hx'
  rw [z, min_eq_right (show (Q⟦A | F⟧) x ≤ 1 from hx'), max_eq_right (show 0 ≤ (Q⟦A | F⟧) x from hx)]

/-- Restricting to A and then retaining just F is multiplication by the forecast on F. -/
lemma trim_restrict (Q : Measure Ω) [IsProbabilityMeasure Q] (hA : MeasurableSet A) (hF : F ≤ mΩ) :
    (Q.restrict A).trim hF =
      (Q.withDensity fun x => ENNReal.ofReal (z Q A F x)).trim hF := by
  apply @Measure.ext _ F
  intro s hs
  rw [trim_measurableSet_eq _ hs,trim_measurableSet_eq _ hs,
    withDensity_apply _ (hF _ hs),
    ← ofReal_integral_eq_lintegral_ofReal (z_int Q A hF).integrableOn
      (ae_of_all _ fun x => (z_range Q A F x).1)]
  have he : z Q A F =ᵐ[Q.restrict s] Q⟦A | F⟧ := ae_restrict_of_ae (z_eq hA hF)
  rw [integral_congr_ae he, setIntegral_condExp hF ((integrable_const (1:ℝ)).indicator hA) hs,
    integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, ofReal_measureReal
      (measure_ne_top _ _), Measure.restrict_apply (hF _ hs),
    Measure.restrict_apply hA, inter_comm]

lemma integral_restrict (Q : Measure Ω) [IsProbabilityMeasure Q] (hA : MeasurableSet A) (hF : F ≤ mΩ)
    {f : Ω → ℝ} (hf : Measurable[F] f) :
    (∫ x in A, f x ∂Q) = ∫ x, z Q A F x * f x ∂Q := by
  rw [integral_trim hF hf.stronglyMeasurable, trim_restrict Q hA hF,
    ← integral_trim hF hf.stronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      ((z_meas Q A F).mono hF le_rfl).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (z_range Q A F _).1, smul_eq_mul]

lemma integrable_restrict_iff (Q : Measure Ω) [IsProbabilityMeasure Q] (hA : MeasurableSet A) (hF : F ≤ mΩ)
    {f : Ω → ℝ} (hf : Measurable[F] f) :
    Integrable f (Q.restrict A) ↔ Integrable (fun x => z Q A F x * f x) Q := by
  have he : Integrable f (Q.restrict A) ↔
      Integrable f (Q.withDensity fun x => ENNReal.ofReal (z Q A F x)) := by
    constructor
    · intro hi
      apply integrable_of_integrable_trim hF
      rw [← trim_restrict Q hA hF]
      exact hi.trim hF hf.stronglyMeasurable
    · intro hi
      apply integrable_of_integrable_trim hF
      rw [trim_restrict Q hA hF]
      exact hi.trim hF hf.stronglyMeasurable
  rw [he,integrable_withDensity_iff_integrable_smul'
    ((z_meas Q A F).mono hF le_rfl).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (z_range Q A F _).1, smul_eq_mul]

namespace Conditioning
variable (h : Conditioning Q P A)
include h

omit [IsProbabilityMeasure Q] [IsProbabilityMeasure P] in
lemma ac : P ≪ Q := by
  intro s hs
  have hr : Q.restrict A s = 0 := nonpos_iff_eq_zero.mp ((Measure.restrict_le_self (s := A) (μ := Q) s).trans_eq hs)
  rw [h.restrict, smul_apply, smul_eq_mul] at hr
  exact (mul_eq_zero.mp hr).resolve_left h.pos.ne'

omit [IsProbabilityMeasure P] in
lemma z_pos (hF : F ≤ mΩ) : ∀ᵐ x ∂P, 0 < z Q A F x := by
  let s := {x | ¬0 < z Q A F x}
  have hs : MeasurableSet[F] s := (measurableSet_lt measurable_const (z_meas Q A F)).compl
  have hm := trim_restrict Q h.measurable hF
  have he := congrArg (fun ν : Measure[F] Ω => ν s) hm
  simp only [trim_measurableSet_eq hF hs,h.restrict,smul_apply,smul_eq_mul,
    withDensity_apply _ (hF _ hs)] at he
  have hz : (∫⁻ x in s, ENNReal.ofReal (z Q A F x) ∂Q) = 0 := by
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
    filter_upwards [ae_restrict_mem (hF _ hs)] with x hx
    exact ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hx)
  rw [hz] at he
  exact (mul_eq_zero.mp he).resolve_left h.pos.ne'

omit [IsProbabilityMeasure P] in
lemma log_integrable (hF : F ≤ mΩ) : Integrable (fun x => Real.log (z Q A F x)) P := by
  have hi : Integrable (fun x => Real.log (z Q A F x)) (Q.restrict A) := by
    rw [integrable_restrict_iff Q h.measurable hF (z_meas Q A F).log]
    obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      Real.continuous_mul_log.continuousOn
    exact (integrable_const M).mono' (by
      have hz := (z_meas Q A F).mono hF le_rfl
      exact (hz.mul hz.log).aestronglyMeasurable) (ae_of_all _ fun x => hM _ (z_range Q A F x))
  rw [h.restrict] at hi
  have hh := hi.smul_measure (ENNReal.inv_ne_top.mpr h.pos.ne')
  rw [smul_smul, ENNReal.inv_mul_cancel h.pos.ne' (measure_ne_top _ _),one_smul] at hh
  exact hh

end Conditioning

def H (Q P : Measure Ω) (A : Set Ω) (F : MeasurableSpace Ω) : ℝ :=
  ∫ x, Real.log (z Q A F x) ∂P

end BlockMax.Budget
