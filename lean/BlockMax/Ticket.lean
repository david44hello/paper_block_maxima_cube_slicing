-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.ConditionalMass

@[expose] public section
noncomputable section
namespace BlockMax.Ticket

open MeasureTheory ProbabilityTheory Filter Set
open BlockMax.Budget

/-- Under conditioning `h` and the projection identity `hswap`, the ticket for the
`U`-event `E` preserves the mass on every `V`-event. Its price `q` is the bounded
`F`-forecast under `P` (`hq`, `hqr`, `hqe`) and its stake `a` is bounded and
`V`-measurable (`ha`, `hab`). -/
theorem setIntegral_ticket
    {Ω : Type} {F U V mΩ : MeasurableSpace Ω} {Q P : Measure Ω}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {A E : Set Ω}
    (h : Conditioning Q P A) (hFU : F ≤ U) (hFV : F ≤ V) (hU : U ≤ mΩ) (hV : V ≤ mΩ)
    (hswap : ∀ f : Ω → ℝ, Integrable f Q → Measurable[U] f →
      Q[f | V] =ᵐ[Q] Q[f | F])
    (hE : MeasurableSet[U] E) (q a : Ω → ℝ) (hq : Measurable[F] q)
    (hqr : ∀ x, q x ∈ Set.Icc (0 : ℝ) 1) (hqe : q =ᵐ[P] P⟦E | F⟧)
    (ha : Measurable[V] a) (hab : ∃ C : ℝ, ∀ x, |a x| ≤ C)
    {s : Set Ω} (hs : MeasurableSet[V] s) :
    (∫ x in s, z Q A U x * (1 + a x * (E.indicator (fun _ => (1 : ℝ)) x - q x)) ∂Q) =
      ∫ x in s, z Q A F x ∂Q := by
  have hF := hFV.trans hV
  have hz := z_int Q A hU
  have hzV : Q[z Q A U | V] =ᵐ[Q] z Q A F := by
    refine (hswap _ hz (z_meas Q A U)).trans ?_
    refine (condExp_congr_ae (z_eq h.measurable hU)).trans ?_
    exact (condExp_condExp_of_le hFU hU).trans (z_eq h.measurable hF).symm
  let d := fun x => E.indicator (fun _ => (1 : ℝ)) x - q x
  have hd : Measurable[U] d :=
    (measurable_const.indicator hE).sub (hq.mono hFU le_rfl)
  have hi : Integrable (E.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const _).indicator (hU _ hE)
  have hqi : Integrable q P := by
    refine (integrable_const (1 : ℝ)).mono' ((hq.mono hF le_rfl).aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hqr x).1]
      exact (hqr x).2
  let g := fun x => z Q A U x * d x
  have hg : Integrable g Q := by
    apply (integrable_restrict_iff Q h.measurable hU hd).mp
    rw [h.restrict]
    exact (hi.sub hqi).smul_measure (measure_ne_top _ _)
  -- On each F-event the weighted difference integrates to Q(A) times its P-integral.
  have hgF : Q[g | F] =ᵐ[Q] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hF hg
      (fun _ _ _ => (integrable_const (0 : ℝ)).integrableOn) ?_
      stronglyMeasurable_const.aestronglyMeasurable).symm
    intro t ht _
    have hdt : (∫ x in t, d x ∂P) = 0 := by
      unfold d
      rw [integral_sub hi.integrableOn hqi.integrableOn,
        integral_congr_ae (ae_restrict_of_ae hqe), setIntegral_condExp hF hi ht, sub_self]
    have hind : t.indicator g = fun x => z Q A U x * t.indicator d x :=
      funext fun _ => indicator_mul_right t (z Q A U) d
    rw [← integral_indicator (hF _ ht) (f := g), hind,
      ← integral_restrict Q h.measurable hU (hd.indicator (hFU _ ht)),
      h.restrict, integral_smul_measure, integral_indicator (hF _ ht), hdt, smul_zero]
    exact integral_zero' _ _
  have hgV : Q[g | V] =ᵐ[Q] 0 :=
    (hswap g hg ((z_meas Q A U).mul hd)).trans hgF
  obtain ⟨C, hC⟩ := hab
  have hag : Integrable (a * g) Q :=
    hg.bdd_mul ((ha.mono hV le_rfl).aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  have hagV : Q[a * g | V] =ᵐ[Q] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left ha.stronglyMeasurable hag hg).trans ?_
    filter_upwards [hgV] with x hx
    rw [Pi.mul_apply, hx, Pi.zero_apply, mul_zero]
  calc
    _ = ∫ x in s, z Q A U x + (a * g) x ∂Q := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change z Q A U x * (1 + a x * d x) = z Q A U x + a x * (z Q A U x * d x)
        rw [mul_add, mul_one, mul_left_comm (z Q A U x)]
    _ = _ := by
      rw [integral_add hz.integrableOn hag.integrableOn, ← setIntegral_condExp hV hz hs,
        ← setIntegral_condExp hV hag hs, integral_congr_ae (ae_restrict_of_ae hzV),
        integral_congr_ae (ae_restrict_of_ae hagV), integral_zero', add_zero]

end BlockMax.Ticket
