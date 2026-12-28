-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.FaceTest

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal
namespace BlockMax.EntropyTest
open PrefixLaw FaceDensity PairLaw
variable {k d : ℕ} {P : Set (Radii k)} {L C : ℝ}
local notation "m" => equal k d
local notation "ρ" => radiiLaw P (equal k d)

def charge (P : Set (Radii k)) {n : Fin k → ℕ} (c : Input n → ℝ) (A : Labels n) :=
  ∫⁻ r, ∫⁻ s, ∫⁻ x, ENNReal.ofReal (dens A r s x) * price P c (r,s,x) ∂volume
    ∂radiiLaw P n ∂radiiLaw P n

theorem label_bound (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d)
    {c : Input m → ℝ} (hc : Measurable c) (hv : Valid P c L C)
    {A : Labels m} (hA : distinct A) :
    ENNReal.ofReal (L + (k:ℝ)*d/2 - budget k) ≤ charge P c A + ENNReal.ofReal C := by
  have hm : ∀ i, 0 < m i := fun _ => show 0 < d by omega
  let _ := radii_probability hP hm
  let F := fun r s => ∫⁻ x, ENNReal.ofReal (dens A r s x) * price P c (r,s,x) ∂volume
  have hs := meas_refMass hP hc L
  refine (integrated_base hP h1 hd L).trans ?_
  refine le_trans ?_ (add_le_add le_rfl (ref_bound hP hm hc hv))
  unfold charge
  have hS : Measurable (fun r => ∫⁻ s, refMass P c L r s ∂ρ) := hs.lintegral_prod_right'
  rw [← lintegral_add_right _ hS]
  apply lintegral_mono_ae
  filter_upwards [radii_pos_ae P hm] with r hr
  have hs' : Measurable (refMass P c L r) :=
    hs.comp (measurable_const.prodMk measurable_id)
  change _ ≤ (∫⁻ s, F r s ∂ρ) + (∫⁻ s, refMass P c L r s ∂ρ)
  rw [← lintegral_add_right _ hs']
  apply lintegral_mono_ae
  filter_upwards [radii_pos_ae P hm] with s hs₀
  obtain ⟨hi,he⟩ := conditional_entropy hA hr hs₀
  exact layer (integrable_dens A hr hs₀) (integral_dens hA hr hs₀)
    (dens_nonneg A hr hs₀) hi he (midDensity (body P m)) (fun x => c (r,s,x))
    (MidpointLaw.measurable_midDensity (hP.body_compact m).measurableSet)
    (hc.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) L

theorem actual_bound (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d)
    {c : Input m → ℝ} (hc : Measurable c) (hv : Valid P c L C)
    (hn : ∀ᵐ z ∂pairs (body P m), 0 ≤ c (run z))
    (hi : Integrable (fun z => c (run z)) (pairs (body P m))) (hC : 0 ≤ C) :
    (labelsLaw m).real {A | distinct A} * (L + (k:ℝ)*d/2 - budget k) ≤
      midEntropy (body P m) + (∫ z, c (run z) ∂pairs (body P m)) + C := by
  have hm : ∀ i, 0 < m i := fun _ => show 0 < d by omega
  let _ := labels_probability hm
  let S := {A : Labels m | distinct A}
  let a := L + (k:ℝ)*d/2 - budget k
  let Z := midEntropy (body P m) + (∫ z, c (run z) ∂pairs (body P m))
  have hs : MeasurableSet S := (Set.to_countable _).measurableSet
  have he : (∫⁻ A in S, charge P c A ∂labelsLaw m) ≤ ENNReal.ofReal Z :=
    (lintegral_distinct_le hP hm (meas_price hP hc)).trans_eq (price_eq hP h1 hm hn hi)
  have hb : (labelsLaw m) S * ENNReal.ofReal a ≤ ENNReal.ofReal Z + ENNReal.ofReal C := by
    rw [mul_comm,← setLIntegral_const]
    refine le_trans (b := ∫⁻ A in S, charge P c A + ENNReal.ofReal C ∂labelsLaw m)
      (lintegral_mono_ae ?_) ?_
    · filter_upwards [ae_restrict_mem hs] with A hA
      exact label_bound hP h1 hd hc hv hA
    rw [lintegral_add_right _ measurable_const,setLIntegral_const]
    exact add_le_add he (mul_le_of_le_one_right' (prob_le_one (μ := labelsLaw m)))
  have hz : 0 ≤ Z := by
    have h : 0 ≤ midEntropy (body P m) := by
      apply neg_nonneg.mpr
      apply integral_nonpos
      intro x
      exact mul_nonpos_of_nonneg_of_nonpos (MidpointLaw.midDensity_nonneg _ _)
        (Real.log_nonpos (MidpointLaw.midDensity_nonneg _ _) (density_at_most_one hP h1 hm x))
    exact add_nonneg h (integral_nonneg_of_ae hn)
  have hbb := ENNReal.toReal_mono (by finiteness) hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hz,ENNReal.toReal_ofReal hC] at hbb
  have h : a ≤ (ENNReal.ofReal a).toReal := by
    rw [ENNReal.toReal_ofReal']
    exact le_max_left _ _
  exact (mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg).trans hbb

end BlockMax.EntropyTest
