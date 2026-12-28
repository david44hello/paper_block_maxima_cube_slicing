-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.ChannelEnergy

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace BlockMax.PredictionRisk
open PrefixLaw Symbols PrefixMoment PrefixCount PriorMoments SecantTaylor ChannelEnergy
variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)}

private theorem jensen (P : Set (Radii k)) (t : Coord m) (f : Code t → ℝ)
    (A : Labels m) (r s : Radii k) (z : ℝ) :
    2*z * (forecast P t f A r s - PrefixLaw.signal P m t.1 r s) - z^2 ≤
      PrefixLaw.loss P t f A r s := by
  let q := FiniteFisher.joint (pmf P t A r s)
  let b := PrefixLaw.signal P m t.1 r s
  have ht : ∑ i, q i = 1 := FiniteFisher.total (total P t A r s)
  calc
    _ = ∑ i, q i * (2*z*(f i - b) - z^2) := by
      have he (i) : q i * (2*z*(f i - b) - z^2) =
          2*z * (q i * f i) - q i * (2*z*b+z^2) := by ring
      simp_rw [he]
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,ht]
      change 2*z*((∑ i, q i * f i)-b)-z^2 = _
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (nn _ _ _ _ _ _)
      change _ ≤ (f i - b)^2
      linarith only [sq_nonneg (f i - b - z)]

theorem squared_error (hP : Admissible P) (hm : ∀ i, 0 < m i) (t : Coord m)
    (f : Code t → ℝ) (A : Labels m) {r : Radii k} (hr : r ∈ P) :
    (prediction P t f A r - deviation P m t.1 r)^2 ≤ risk P t f A r := by
  let _ := probability hP hm
  let z := prediction P t f A r - deviation P m t.1 r
  have hct := (smooth_forecast P t f A).continuous.comp
    (show Continuous (fun s : Radii k => (r,s)) from continuous_const.prodMk continuous_id)
  have hi : Integrable (forecast P t f A r) (law P m) :=
    CompactMean.integrable hP.compact (support hP m) hct
  have hj := (deviation_mem hP hm t.1).integrable one_le_two
  have hl : Integrable (PrefixLaw.signal P m t.1 r) (law P m) := by
    simp_rw [show PrefixLaw.signal P m t.1 r =
      fun s => deviation P m t.1 r + deviation P m t.1 s from funext (signal_eq _ _ _ _)]
    exact (integrable_const _).add hj
  have he := integral_mono (((hi.sub hl).const_mul (2*z)).sub (integrable_const (z^2)))
    (loss_int hP hm t f A hr) (fun s => jensen P t f A r s z)
  have hs : (∫ s, PrefixLaw.signal P m t.1 r s ∂law P m) = deviation P m t.1 r := by
    simp_rw [signal_eq]
    rw [integral_add (integrable_const _) hj,integral_const,probReal_univ,one_smul,mean hP hm,
      add_zero]
  change (∫ s, 2*z*(forecast P t f A r s - PrefixLaw.signal P m t.1 r s) - z^2 ∂law P m) ≤ _ at he
  rw [integral_sub ((hi.sub' hl).const_mul (2*z)) (integrable_const (z^2)),
    integral_const_mul,integral_sub hi hl,hs,integral_const,probReal_univ,one_smul] at he
  change z^2 ≤ _
  change 2*z*z - z^2 ≤ risk P t f A r at he
  linarith only [he]

/-- A smooth forecast has variance controlled by its integrated prediction loss,
uniformly over the signed maximizing labels. -/
theorem variance_le (hP : Admissible P) (hm : ∀ i, 4 ≤ m i)
    (t : Coord m) (f : Code t → ℝ) (A : Labels m) :
    variance (prediction P t f A) (law P m) ≤
      cost (clock t) * ∫ r, risk P t f A r ∂law P m := by
  have hm' : ∀ i, 0 < m i := fun i => by have := hm i; omega
  let _ := probability hP hm'
  let g := prediction P t f A
  let E := Tilt.energy (power m 0) (D g)
  have hg : ContDiff ℝ 2 g := smooth_prediction hP hm' _ _ _
  have hE : Continuous E := by
    have hd := hg.continuous_fderiv (by norm_num)
    unfold E Tilt.energy D
    exact continuous_finsetSum _ fun i _ => (((continuous_apply i).mul
      (hd.clm_apply continuous_const)).pow 2).div_const _
  have hw := weight_continuous m 0 0
  have hv := posterior_variance hP (m := m) (fun i => by have := hm i; omega)
    0 0 hg.contDiffOn hg.continuous.measurable
    ((hw.mul (hg.continuous.pow 2)).continuousOn.integrableOn_compact hP.compact)
    ((hw.mul hE).continuousOn.integrableOn_compact hP.compact)
  rw [← Prior.map_radius_prior hP hm'] at hv
  refine hv.trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae (CompactMean.integrable hP.compact (support hP m) hE)
    ((risk_int hP hm' t f A).const_mul _) ?_
  filter_upwards [support hP m,positive hP hm'] with r hr hp
  exact energy_bound hP hm t f A hr hp

end BlockMax.PredictionRisk
