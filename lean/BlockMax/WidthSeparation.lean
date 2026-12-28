-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Independent
public import BlockMax.FaceDensity

/-! # Averaging two-point prediction bounds at bounded signal

Version 1.00. Integrate over a shared second radius and two independent first
radii, keeping the variance of the width on a central event.
-/

@[expose] public section
noncomputable section
namespace BlockMax.WidthSeparation

open MeasureTheory ProbabilityTheory Set Filter
open PrefixLaw

section Averaging

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Set Ω} {X : Ω → ℝ}

/-- For a centered square-integrable variable, half the mass and a small tail
second moment suffice to retain the indicated fraction of the variance. -/
private theorem retained_moment [IsProbabilityMeasure μ] {V : ℝ}
    (hX : MemLp X 2 μ) (hzero : (∫ r, X r ∂μ) = 0) (hV : (∫ r, X r ^ 2 ∂μ) = V)
    (hS : MeasurableSet S) (hmass : 1 / 2 ≤ μ.real S)
    (htail : (∫ r in Sᶜ, X r ^ 2 ∂μ) ≤ 1 / 16 * V) :
    V / 16 ≤ μ.real S * (∫ r in S, X r ^ 2 ∂μ) - (∫ r in S, X r ∂μ) ^ 2 := by
  have hmean : (∫ r in S, X r ∂μ) = -(∫ r in Sᶜ, X r ∂μ) :=
    eq_neg_of_add_eq_zero_left ((integral_add_compl hS (hX.integrable one_le_two)).trans hzero)
  have hsquare : (∫ r in Sᶜ, X r ∂μ) ^ 2 ≤ ∫ r in Sᶜ, X r ^ 2 ∂μ := by
    have h := variance_nonneg (Sᶜ.indicator X) μ
    rw [variance_eq_sub (hX.indicator hS.compl.nullMeasurableSet)] at h
    change 0 ≤ (∫ r, (Sᶜ.indicator X r) ^ 2 ∂μ) - (∫ r, Sᶜ.indicator X r ∂μ) ^ 2 at h
    simpa only [sq, ← Set.indicator_mul, integral_indicator hS.compl] using
      (sub_nonneg.mp h)
  have hsplit := (integral_add_compl hS hX.integrable_sq).trans hV
  have hpos : 0 ≤ ∫ r in S, X r ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hVpos : 0 ≤ V := hV ▸ integral_nonneg fun _ => sq_nonneg _
  rw [hmean, neg_sq]
  linarith only [hsplit, htail, hsquare, hVpos, mul_le_mul_of_nonneg_right hmass hpos]

/-- Under a finite measure, integrate the pair bound and factor the cross term
using the product law. The mass factors keep the restricted law unnormalized. -/
private theorem pair_average {ν : Measure Ω} [IsFiniteMeasure ν] {R : Ω → ℝ} {C : ℝ}
    (hX : MemLp X 2 ν) (hR : Integrable R ν)
    (hpair : ∀ᵐ z ∂ν.prod ν, C * (X z.1 - X z.2) ^ 2 ≤ R z.1 + R z.2) :
    C * (ν.real univ * (∫ r, X r ^ 2 ∂ν) - (∫ r, X r ∂ν) ^ 2) ≤
      ν.real univ * ∫ r, R r ∂ν := by
  have hi := hX.integrable one_le_two
  have h₁ := hX.integrable_sq.comp_fst ν
  have h₂ := hX.integrable_sq.comp_snd ν
  have hcross := (hi.mul_prod hi).const_mul (2 : ℝ)
  have h := integral_mono_ae (((h₁.add h₂).sub hcross).const_mul C)
    ((hR.comp_fst ν).add (hR.comp_snd ν)) (by
      filter_upwards [hpair] with z hz
      rw [show (X z.1 - X z.2) ^ 2 = X z.1 ^ 2 + X z.2 ^ 2 - 2 * (X z.1 * X z.2)
        by ring] at hz
      exact hz)
  rw [integral_const_mul, integral_sub' (h₁.add h₂) hcross, integral_add' h₁ h₂,
    integral_const_mul, integral_prod_mul, integral_add' (hR.comp_fst ν) (hR.comp_snd ν),
    integral_fun_fst (fun r => X r ^ 2), integral_fun_snd (fun r => X r ^ 2),
    integral_fun_fst R, integral_fun_snd R] at h
  simp only [smul_eq_mul] at h
  linarith only [h]

/-- A measurable risk in the unit interval almost surely can be averaged first
over the shared draw, then over the two draws restricted to the central set. -/
private theorem average_pair_risk [IsProbabilityMeasure μ] {V K : ℝ} {F : Ω → Ω → ℝ}
    (hX : MemLp X 2 μ) (hzero : (∫ r, X r ∂μ) = 0) (hV : (∫ r, X r ^ 2 ∂μ) = V)
    (hS : MeasurableSet S) (hmass : 1 / 2 ≤ μ.real S)
    (htail : (∫ r in Sᶜ, X r ^ 2 ∂μ) ≤ 1 / 16 * V)
    (hK : 0 ≤ K) (hF : Measurable (Function.uncurry F))
    (hb : ∀ᵐ r ∂μ, ∀ᵐ s ∂μ, F r s ∈ Icc 0 1)
    (hpair : ∀ r ∈ S, ∀ r' ∈ S, ∀ s ∈ S, K * (X r - X r') ^ 2 ≤ F r s + F r' s) :
    K / 16 * V ≤ ∫ r, ∫ s, F r s ∂μ ∂μ := by
  have hFi : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine Integrable.of_bound hF.aestronglyMeasurable 1 ?_
    have hb' : ∀ᵐ z ∂μ.prod μ, Function.uncurry F z ∈ Icc 0 1 :=
      (Measure.ae_prod_iff_ae_ae (hF measurableSet_Icc)).mpr hb
    filter_upwards [hb'] with z hz
    exact (Real.norm_of_nonneg hz.1).trans_le hz.2
  let R (r : Ω) := ∫ s, F r s ∂μ
  have hR : Integrable R μ := hFi.integral_prod_left
  have hnn : ∀ᵐ r ∂μ, 0 ≤ᵐ[μ] F r := hb.mono fun _ hr => hr.mono fun _ hs => hs.1
  have hgood : ∀ᵐ r ∂μ.restrict S, r ∈ S ∧ Integrable (F r) μ ∧ 0 ≤ᵐ[μ] F r :=
    (ae_restrict_mem hS).and (ae_restrict_of_ae (hFi.prod_right_ae.and hnn))
  have havg : ∀ᵐ z ∂(μ.restrict S).prod (μ.restrict S),
      μ.real S * K * (X z.1 - X z.2) ^ 2 ≤ R z.1 + R z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgood,
      Measure.quasiMeasurePreserving_snd.ae hgood] with z hr hr'
    have hi := hr.2.1.add hr'.2.1
    rw [mul_assoc, ← smul_eq_mul, ← setIntegral_const]
    refine (integral_mono_ae (integrable_const _) hi.integrableOn ?_).trans ?_
    · filter_upwards [ae_restrict_mem hS] with s hs
      exact hpair _ hr.1 _ hr'.1 s hs
    · refine (setIntegral_le_integral hi ?_).trans_eq (integral_add' hr.2.1 hr'.2.1)
      filter_upwards [hr.2.2, hr'.2.2] with s hs hs'
      exact add_nonneg hs hs'
  have h := pair_average (hX.restrict S) hR.integrableOn havg
  rw [measureReal_restrict_apply_univ, mul_assoc] at h
  have hp : 0 < μ.real S := lt_of_lt_of_le (by norm_num) hmass
  calc
    K / 16 * V = K * (V / 16) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (retained_moment hX hzero hV hS hmass htail) hK
    _ ≤ ∫ r in S, R r ∂μ := le_of_mul_le_mul_left h hp
    _ ≤ ∫ r, R r ∂μ := setIntegral_le_integral hR (hnn.mono fun _ hr => integral_nonneg_of_ae hr)

end Averaging

variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ} {S : Set (Radii k)}
    {K : ℝ} {F : Radii k → Radii k → ℝ}

/-- For admissible radii with positive block sizes, a two-point bound on a set
of mass at least half losing at most one sixteenth of the variance gives a
prediction lower bound. The measurable risk need only lie in [0,1] almost surely. -/
theorem widthVar_le_integral_of_ae (hP : Admissible P) (hm : ∀ i, 0 < m i) (j : Fin k)
    (hS : MeasurableSet S) (hmass : 1 / 2 ≤ (radiiLaw P m).real S)
    (htail : (∫ r in Sᶜ, (width P j r - meanWidth P m j) ^ 2 ∂radiiLaw P m) ≤
      1 / 16 * widthVar P m j)
    (hK : 0 ≤ K) (hF : Measurable (Function.uncurry F))
    (hb : ∀ᵐ r ∂radiiLaw P m, ∀ᵐ s ∂radiiLaw P m, F r s ∈ Icc 0 1)
    (hpair : ∀ r ∈ S, ∀ r' ∈ S, ∀ s ∈ S,
      K * (width P j r - width P j r') ^ 2 ≤ F r s + F r' s) :
    K / 16 * widthVar P m j ≤ ∫ r, ∫ s, F r s ∂radiiLaw P m ∂radiiLaw P m := by
  let _ := radii_probability hP hm
  let X (r : Radii k) := width P j r - meanWidth P m j
  have hw : Measurable (width P j) := by
    rw [Independent.width_eq_sectionWidth hP]
    exact (Independent.compactDownSet hP).measurable_width j
  have hrad : AEMeasurable radius (uniform (body P m)) := continuous_radius.measurable.aemeasurable
  have hw₂ : MemLp (width P j) 2 (radiiLaw P m) := by
    rw [radiiLaw, memLp_map_measure_iff hw.aestronglyMeasurable hrad]
    exact hP.permitted_memLp hm j
  have hX : MemLp X 2 (radiiLaw P m) := hw₂.sub (memLp_const (meanWidth P m j))
  have hmean : (∫ r, width P j r ∂radiiLaw P m) = meanWidth P m j :=
    integral_map hrad hw.aestronglyMeasurable
  have hzero : (∫ r, X r ∂radiiLaw P m) = 0 := by
    unfold X
    rw [integral_sub (hw₂.integrable one_le_two) (integrable_const _), hmean,
      integral_const, probReal_univ, one_smul, sub_self]
  have hV : (∫ r, X r ^ 2 ∂radiiLaw P m) = widthVar P m j :=
    integral_map hrad ((hw.sub_const (meanWidth P m j)).pow_const 2).aestronglyMeasurable
  refine average_pair_risk hX hzero hV hS hmass htail hK hF hb ?_
  intro r hr r' hr' s hs
  simpa only [X, sub_sub_sub_cancel_right] using hpair r hr r' hr' s hs

/-- The same central-set estimate for a measurable risk bounded in [0,1]
on positive radii. Admissibility and positive block sizes suffice for the law. -/
theorem widthVar_le_integral (hP : Admissible P) (hm : ∀ i, 0 < m i) (j : Fin k)
    (hS : MeasurableSet S) (hmass : 1 / 2 ≤ (radiiLaw P m).real S)
    (htail : (∫ r in Sᶜ, (width P j r - meanWidth P m j) ^ 2 ∂radiiLaw P m) ≤
      1 / 16 * widthVar P m j)
    (hK : 0 ≤ K) (hF : Measurable (Function.uncurry F))
    (hb : ∀ r s, (∀ i, 0 < r i) → (∀ i, 0 < s i) → F r s ∈ Icc 0 1)
    (hpair : ∀ r ∈ S, ∀ r' ∈ S, ∀ s ∈ S,
      K * (width P j r - width P j r') ^ 2 ≤ F r s + F r' s) :
    K / 16 * widthVar P m j ≤ ∫ r, ∫ s, F r s ∂radiiLaw P m ∂radiiLaw P m := by
  refine widthVar_le_integral_of_ae hP hm j hS hmass htail hK hF ?_ hpair
  have hpos := FaceDensity.radii_pos_ae P hm
  exact hpos.mono fun r hr => hpos.mono fun s hs => hb r s hr hs

end BlockMax.WidthSeparation
