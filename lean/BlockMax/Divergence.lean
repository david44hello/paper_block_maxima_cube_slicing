-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.ConditionalMass

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace BlockMax.Budget

variable {Ω : Type} {F U V D mΩ : MeasurableSpace Ω} {Q P : Measure Ω}
  [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {A : Set Ω}

/-- A denominator that vanishes only reduces the product in the mass calculation. -/
lemma mul_ratio_le {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : b * (a / b) ≤ a := by
  by_cases hb : b = 0
  · simpa [hb] using ha
  · exact (mul_div_cancel₀ _ hb).le

lemma z_mass (Q : Measure Ω) [IsProbabilityMeasure Q] (hA : MeasurableSet A) (hF : F ≤ mΩ) :
    ∫⁻ x, ENNReal.ofReal (z Q A F x) ∂Q = Q A := by
  rw [← ofReal_integral_eq_lintegral_ofReal (z_int Q A hF)
      (ae_of_all _ fun x => (z_range Q A F x).1), integral_congr_ae (z_eq hA hF),
    integral_condExp hF, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one,
    ofReal_measureReal (measure_ne_top _ _)]

omit [IsProbabilityMeasure Q] in
/-- Equality of set integrals on V suffices to test by every nonnegative weight on V. -/
lemma integrate_weight {f g w : Ω → ℝ}
    (hV : V ≤ mΩ) (hf : Measurable f) (hg : Measurable g) (hw : Measurable[V] w)
    (hfi : Integrable f Q) (hgi : Integrable g Q)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (ht : ∀ s, MeasurableSet[V] s → (∫ x in s, f x ∂Q) = ∫ x in s, g x ∂Q) :
    (∫⁻ x, ENNReal.ofReal (f x * w x) ∂Q) =
      ∫⁻ x, ENNReal.ofReal (g x * w x) ∂Q := by
  have he : (Q.withDensity fun x => ENNReal.ofReal (f x)).trim hV =
      (Q.withDensity fun x => ENNReal.ofReal (g x)).trim hV := by
    apply @Measure.ext _ V
    intro s hs
    rw [trim_measurableSet_eq _ hs, trim_measurableSet_eq _ hs,
      withDensity_apply _ (hV _ hs), withDensity_apply _ (hV _ hs),
      ← ofReal_integral_eq_lintegral_ofReal hfi.integrableOn (ae_of_all _ hf₀),
      ← ofReal_integral_eq_lintegral_ofReal hgi.integrableOn (ae_of_all _ hg₀), ht _ hs]
  have hj := congrArg (fun ν : Measure[V] Ω => ∫⁻ x, ENNReal.ofReal (w x) ∂ν) he
  have hw' := (hw.mono hV le_rfl).ennreal_ofReal
  simp only [lintegral_trim hV hw.ennreal_ofReal,
    lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hw',
    lintegral_withDensity_eq_lintegral_mul _ hg.ennreal_ofReal hw', Pi.mul_apply] at hj
  simpa only [ENNReal.ofReal_mul (hf₀ _), ENNReal.ofReal_mul (hg₀ _)] using hj

/-- If a nonnegative D-measurable candidate has total Q-mass at most Q(A), its log
score under P cannot exceed that of Q(A|D). -/
theorem Conditioning.log_score (h : Conditioning Q P A) (hD : D ≤ mΩ)
    {f : Ω → ℝ} (hf : Measurable[D] f) (h₀ : ∀ x, 0 ≤ f x)
    (hp : ∀ᵐ x ∂P, 0 < f x) (hi : Integrable (fun x => Real.log (f x)) P)
    (hm : ∫⁻ x, ENNReal.ofReal (f x) ∂Q ≤ Q A) :
    (∫ x, Real.log (f x) ∂P) ≤ H Q P A D := by
  let r := fun x => f x / z Q A D x
  have hr : Measurable[D] r := hf.div (z_meas _ _ _)
  have hz := h.z_pos hD
  have hnum : (∫⁻ x in A, ENNReal.ofReal (r x) ∂Q) ≤ Q A := by
    rw [← lintegral_trim hD hr.ennreal_ofReal, trim_restrict Q h.measurable hD,
      lintegral_trim hD hr.ennreal_ofReal,
      lintegral_withDensity_eq_lintegral_mul _ ((z_meas Q A D).mono hD le_rfl).ennreal_ofReal
        ((hr.mono hD le_rfl).ennreal_ofReal)]
    exact (lintegral_mono fun x => by
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (z_range Q A D x).1]
      exact ENNReal.ofReal_le_ofReal (mul_ratio_le (h₀ x) _)).trans hm
  rw [h.restrict, lintegral_smul_measure, smul_eq_mul] at hnum
  have hle : (∫⁻ x, ENNReal.ofReal (r x) ∂P) ≤ 1 := by
    apply (ENNReal.mul_le_mul_iff_right h.pos.ne' (measure_ne_top _ _)).mp
    simpa only [mul_one] using hnum
  have hrpos : ∀ᵐ x ∂P, 0 < r x :=
    (hp.and hz).mono fun _ hx => div_pos hx.1 hx.2
  have hr₀ : 0 ≤ᵐ[P] r := hrpos.mono fun _ hx => hx.le
  have hir : Integrable r P :=
    ⟨(hr.mono hD le_rfl).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hr₀).mpr (hle.trans_lt ENNReal.one_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hir hr₀, ENNReal.ofReal_le_one] at hle
  have hmul := integral_mono_ae (hi.sub (h.log_integrable hD)) (hir.sub (integrable_const 1))
    (by
      filter_upwards [hp,hz] with x hx hxx
      rw [Pi.sub_apply, Pi.sub_apply, ← Real.log_div hx.ne' hxx.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hx hxx))
  simp only [Pi.sub_apply] at hmul
  rw [integral_sub hi (h.log_integrable hD), integral_sub hir (integrable_const _),
    integral_const, probReal_univ, one_smul] at hmul
  unfold H
  linarith only [hmul, hle]

/-- The entropy mixed difference bounds the gain of any positive bounded log test
with the indicated conditional normalization under the reference law. -/
theorem Conditioning.test (h : Conditioning Q P A)
    (hFU : F ≤ U) (hFV : F ≤ V) (hU : U ≤ mΩ) (hV : V ≤ mΩ)
    {r : Ω → ℝ} (hr : Measurable[U ⊔ V] r) (hpos : ∀ x, 0 < r x)
    (hri : Integrable r Q) (hli : Integrable (fun x => Real.log (r x)) P)
    (ht : ∀ s, MeasurableSet[V] s →
      (∫ x in s, z Q A U x * r x ∂Q) = ∫ x in s, z Q A F x ∂Q) :
    (∫ x, Real.log (r x) ∂P) ≤ H Q P A (U ⊔ V) + H Q P A F - H Q P A U - H Q P A V := by
  let f := fun x => z Q A U x * r x
  let w := fun x => z Q A V x / z Q A F x
  have hD := sup_le hU hV
  have hF := hFU.trans hU
  have hf : Measurable[U ⊔ V] f := ((z_meas _ _ U).mono le_sup_left le_rfl).mul hr
  have hw : Measurable[V] w := (z_meas _ _ V).div ((z_meas _ _ F).mono hFV le_rfl)
  have hf₀ (x : Ω) : 0 ≤ f x := mul_nonneg (z_range _ _ _ _).1 (hpos x).le
  have hw₀ (x : Ω) : 0 ≤ w x := div_nonneg (z_range _ _ _ _).1 (z_range _ _ _ _).1
  have hfi : Integrable f Q :=
    hri.mono_nonneg (hf.mono hD le_rfl).aestronglyMeasurable (ae_of_all _ hf₀)
      (ae_of_all _ fun x => mul_le_of_le_one_left (hpos x).le (z_range _ _ _ _).2)
  have he := integrate_weight hV (hf.mono hD le_rfl) ((z_meas Q A F).mono hF le_rfl) hw
    hfi (z_int Q A hF) hf₀ (fun x => (z_range _ _ _ x).1) ht
  have hmass : (∫⁻ x, ENNReal.ofReal (f x * w x) ∂Q) ≤ Q A := by
    rw [he, ← z_mass Q h.measurable hV]
    exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (mul_ratio_le (z_range Q A V x).1 _)
  have hlog : (fun x => Real.log (f x * w x)) =ᵐ[P]
      (fun x => Real.log (z Q A U x) + Real.log (r x) +
        (Real.log (z Q A V x) - Real.log (z Q A F x))) := by
    filter_upwards [h.z_pos hU,h.z_pos hV,h.z_pos hF] with x hu hv hfx
    unfold f w
    rw [Real.log_mul (mul_pos hu (hpos x)).ne' (div_pos hv hfx).ne',
      Real.log_mul hu.ne' (hpos x).ne', Real.log_div hv.ne' hfx.ne']
  have hleft := (h.log_integrable hU).add hli
  have hright := (h.log_integrable hV).sub (h.log_integrable hF)
  have htest := h.log_score hD (hf.mul (hw.mono le_sup_right le_rfl))
    (fun x => mul_nonneg (hf₀ x) (hw₀ x))
    (by
      filter_upwards [h.z_pos hU,h.z_pos hV,h.z_pos hF] with x hu hv hfx
      exact mul_pos (mul_pos hu (hpos x)) (div_pos hv hfx))
    ((hleft.add hright).congr hlog.symm) hmass
  simp only [Pi.mul_apply] at htest
  simp only [Pi.add_def, Pi.sub_def] at hleft hright
  rw [integral_congr_ae hlog,integral_add hleft hright,integral_add (h.log_integrable hU) hli,
    integral_sub (h.log_integrable hV) (h.log_integrable hF)] at htest
  unfold H at *
  linarith only [htest]

end BlockMax.Budget
