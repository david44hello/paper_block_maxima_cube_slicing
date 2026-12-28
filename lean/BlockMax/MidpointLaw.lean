-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Definitions

/-! # Midpoint law and the decomposition of the combined gap
Version 1.00. Section 1 for compact sets of positive volume, including null slices.

* `map_midpoint` identifies the density and `integral_midDensity` gives its mass.
* `midEntropy_add_integral_log_volume_slice` gives the entropy identity.
* `combined_eq_entropyGain_add_covarianceGain` splits the gap under explicit
  determinant hypotheses. `combined_eq_of_compact` proves these hypotheses as well.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace BlockMax.MidpointLaw

variable {ι : Type} {K : Set (ι → ℝ)}

/-! ## Midpoint slices and their volumes -/

private theorem half_sum (s t : ι → ℝ) : (2 : ℝ)⁻¹ • (s + t + (s - t)) = s := by
  rw [show s + t + (s - t) = (2 : ℝ) • s by rw [two_smul]; abel,
    inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem measurableSet_slice_graph (hK : MeasurableSet K) :
    MeasurableSet {p : (ι → ℝ) × (ι → ℝ) | p.1 + p.2 ∈ K ∧ p.1 - p.2 ∈ K} :=
  (hK.preimage (measurable_fst.add measurable_snd)).inter
    (hK.preimage (measurable_fst.sub measurable_snd))

/-- Each slice of a measurable set is measurable. -/
theorem measurableSet_slice (hK : MeasurableSet K) (s : ι → ℝ) :
    MeasurableSet (slice K s) :=
  (hK.preimage (measurable_const.add measurable_id)).inter
    (hK.preimage (measurable_const.sub measurable_id))

/-- For compact K, each slice is a closed subset of a translate of K. -/
theorem isCompact_slice (hK : IsCompact K) (s : ι → ℝ) : IsCompact (slice K s) := by
  have hc : IsClosed (slice K s) :=
    (hK.isClosed.preimage (continuous_const.add continuous_id)).inter
      (hK.isClosed.preimage (continuous_const.sub continuous_id))
  refine (hK.image (continuous_id.sub (continuous_const (y := s)))).of_isClosed_subset hc ?_
  intro t ht
  exact ⟨s + t, ht.1, by simp⟩

variable [Fintype ι]

/-- The midpoint measure with density relative to Lebesgue measure. -/
def midLaw (K : Set (ι → ℝ)) : Measure (ι → ℝ) :=
  volume.withDensity fun s => ENNReal.ofReal (midDensity K s)

/-- Translation invariance bounds the volume of every slice by the body volume. -/
theorem volume_slice_le (K : Set (ι → ℝ)) (s : ι → ℝ) : volume (slice K s) ≤ volume K :=
  (measure_mono (show slice K s ⊆ (fun t => s + t) ⁻¹' K from fun _ ht => ht.1)).trans_eq
    (measure_preimage_add volume s K)

/-- For measurable K the volume of the slice is measurable in the midpoint. -/
theorem measurable_volume_slice (hK : MeasurableSet K) :
    Measurable (fun s => volume (slice K s)) :=
  measurable_measure_prodMk_left (measurableSet_slice_graph hK)

/-- Measurability of K suffices for a measurable midpoint density. -/
theorem measurable_midDensity (hK : MeasurableSet K) : Measurable (midDensity K) :=
  (measurable_const.mul (measurable_volume_slice hK).ennreal_toReal).div_const _

/-- The density is everywhere nonnegative, including null slices. -/
theorem midDensity_nonneg (K : Set (ι → ℝ)) (s : ι → ℝ) : 0 ≤ midDensity K s := by
  unfold midDensity Measure.real
  positivity

/-- Compactness and positive volume imply strictly positive real volume. -/
theorem volumeReal_pos (hK : IsCompact K) (hV : 0 < volume K) : 0 < volume.real K :=
  ENNReal.toReal_pos hV.ne' hK.measure_lt_top.ne

/-- The pointwise density bound for compact K of positive volume. -/
theorem midDensity_le (hK : IsCompact K) (hV : 0 < volume K) (s : ι → ℝ) :
    midDensity K s ≤ (2 : ℝ) ^ Fintype.card ι / volume.real K := by
  have hv := volumeReal_pos hK hV
  have hs : volume.real (slice K s) ≤ volume.real K :=
    ENNReal.toReal_mono hK.measure_lt_top.ne (volume_slice_le K s)
  unfold midDensity
  calc
    _ ≤ (2 : ℝ) ^ Fintype.card ι * volume.real K / (volume.real K)^2 := by gcongr
    _ = _ := by field_simp

/-- For compact K of positive volume, the density is positive exactly on slices
of positive volume. -/
theorem midDensity_pos_iff (hK : IsCompact K) (hV : 0 < volume K) (s : ι → ℝ) :
    0 < midDensity K s ↔ 0 < volume (slice K s) := by
  constructor
  · intro h
    by_contra! hs
    simp [midDensity, Measure.real, nonpos_iff_eq_zero.mp hs] at h
  · intro hs
    have hv := volumeReal_pos hK hV
    have ht := volumeReal_pos (isCompact_slice hK s) hs
    unfold midDensity
    positivity

/-! ## Change of variables and the law of the midpoint -/

/-- Half-scaling in the sum variable contributes the absolute Jacobian 2^card. -/
theorem lintegral_half {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u, F ((2 : ℝ)⁻¹ • u)) =
      ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι) * ∫⁻ s, F s := by
  rw [← lintegral_map hF (measurable_const_smul _),
    Measure.map_addHaar_smul _ (by norm_num), lintegral_smul_measure, smul_eq_mul,
    Module.finrank_pi, inv_pow, inv_inv, abs_of_pos (by positivity)]

/-- Tonelli and two translations give the midpoint change of variables for measurable F. -/
theorem lintegral_midpoint_change {F : (ι → ℝ) × (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂volume.prod volume) =
      ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι) * ∫⁻ s, ∫⁻ t, F (s + t, s - t) := by
  rw [lintegral_prod F hF.aemeasurable]
  calc
    _ = ∫⁻ x, ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι) *
          ∫⁻ s, F (x, (2 : ℝ) • s - x) := by
      apply lintegral_congr
      intro x
      have hm : Measurable (fun s => F (x, (2 : ℝ) • s - x)) := by fun_prop
      rw [← lintegral_half hm]
      simp only [smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact (lintegral_sub_right_eq_self (fun y => F (x, y)) x).symm
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
      congr 1
      apply lintegral_congr
      intro s
      rw [← lintegral_add_left_eq_self (fun x => F (x, (2 : ℝ) • s - x)) s]
      simp only [two_smul, add_sub_add_left_eq_sub]

/-- Restricting both sample points to measurable K restricts t to the given slice. -/
theorem lintegral_prod_restrict (hK : MeasurableSet K)
    {F : (ι → ℝ) × (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p in K ×ˢ K, F p ∂volume.prod volume) =
      ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι) *
        ∫⁻ s, ∫⁻ t in slice K s, F (s + t, s - t) := by
  rw [← lintegral_indicator (hK.prod hK),
    lintegral_midpoint_change (hF.indicator (hK.prod hK))]
  congr 1
  apply lintegral_congr
  intro s
  rw [← lintegral_indicator (measurableSet_slice hK s)]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ slice K s
  · rw [Set.indicator_of_mem (show (s + t, s - t) ∈ K ×ˢ K from ht),
      Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem (show (s + t, s - t) ∉ K ×ˢ K from ht),
      Set.indicator_of_notMem ht]

/-- For compact K of positive volume, the conversion to extended reals is exact. -/
theorem ofReal_midDensity (hK : IsCompact K) (hV : 0 < volume K) (s : ι → ℝ) :
    ENNReal.ofReal (midDensity K s) =
      (volume K)⁻¹ * ((volume K)⁻¹ *
        (ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι) * volume (slice K s))) := by
  have hv := volumeReal_pos hK hV
  rw [midDensity, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hv.le,
    Measure.real, Measure.real, ENNReal.ofReal_toReal (isCompact_slice hK s).measure_lt_top.ne,
    ENNReal.ofReal_toReal hK.measure_lt_top.ne, div_eq_mul_inv, ENNReal.inv_pow, sq]
  ac_rfl

/-- Under the midpoint law of measurable K, almost every slice has positive finite volume. -/
theorem ae_slice_volume (hK : MeasurableSet K) :
    ∀ᵐ s ∂midLaw K, 0 < volume (slice K s) ∧ volume (slice K s) < ∞ := by
  rw [midLaw, ae_withDensity_iff (measurable_midDensity hK).ennreal_ofReal]
  filter_upwards with s hs
  have hv : (volume (slice K s)).toReal ≠ 0 := by
    intro hz
    apply hs
    simp [midDensity, Measure.real, hz]
  exact ⟨pos_iff_ne_zero.mpr (fun h => hv (by rw [h, ENNReal.toReal_zero])),
    lt_top_iff_ne_top.mpr (fun h => hv (by rw [h, ENNReal.toReal_top]))⟩

/-- Normalized restriction is a probability for positive finite volume. -/
theorem uniform_probability (hV : 0 < volume K) (hfin : volume K < ∞) :
    IsProbabilityMeasure (uniform K) := by
  refine ⟨?_⟩
  rw [uniform, _root_.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hV.ne' hfin.ne

/-- The conditional uniform measures for measurable K have mass one almost surely. -/
theorem ae_uniform_slice_probability (hK : MeasurableSet K) :
    ∀ᵐ s ∂midLaw K, IsProbabilityMeasure (uniform (slice K s)) :=
  (ae_slice_volume hK).mono fun _ hs => uniform_probability hs.1 hs.2

/-- Independent uniform points in compact K of positive volume disintegrate over
the midpoint, with uniform conditional half-difference on the slice. -/
theorem lintegral_uniform_prod (hK : IsCompact K) (hV : 0 < volume K)
    {F : (ι → ℝ) × (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂(uniform K).prod (uniform K)) =
      ∫⁻ s, ∫⁻ t, F (s + t, s - t) ∂uniform (slice K s) ∂midLaw K := by
  have hinv := ENNReal.inv_ne_top.mpr hV.ne'
  rw [uniform, Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict,
    lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
    lintegral_prod_restrict hK.measurableSet hF,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ hinv, ← lintegral_const_mul' _ _ hinv,
    midLaw, lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (measurable_midDensity hK.measurableSet).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply lintegral_congr
  intro s
  rw [Pi.mul_apply, ofReal_midDensity hK hV, uniform, lintegral_smul_measure, smul_eq_mul]
  simp only [mul_assoc]
  rw [ENNReal.mul_inv_cancel_left' (fun hz => by rw [Measure.restrict_eq_zero.mpr hz]; simp)
    (fun ht => ((isCompact_slice hK s).measure_lt_top.ne ht).elim)]

/-- The average of independent uniforms on compact K of positive volume has law midLaw K. -/
theorem map_midpoint (hK : IsCompact K) (hV : 0 < volume K) :
    ((uniform K).prod (uniform K)).map
      (fun p => (2 : ℝ)⁻¹ • (p.1 + p.2)) = midLaw K := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg (by fun_prop), lintegral_uniform_prod hK hV (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_uniform_slice_probability hK.measurableSet] with s hs
  simp only [half_sum, lintegral_const, measure_univ, mul_one]

/-- For compact K of positive volume, the midpoint law has total mass one. -/
theorem midLaw_probability (hK : IsCompact K) (hV : 0 < volume K) :
    IsProbabilityMeasure (midLaw K) := by
  let := uniform_probability hV hK.measure_lt_top
  rw [← map_midpoint hK hV]
  infer_instance

/-- Integration against the midpoint law of measurable K uses the real density. -/
theorem integral_midLaw (hK : MeasurableSet K) (g : (ι → ℝ) → ℝ) :
    (∫ s, g s ∂midLaw K) = ∫ s, midDensity K s * g s := by
  rw [midLaw, integral_withDensity_eq_integral_toReal_smul
    (measurable_midDensity hK).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (midDensity_nonneg K _), smul_eq_mul]

/-- The midpoint density integrates to one for compact K of positive volume. -/
theorem integral_midDensity (hK : IsCompact K) (hV : 0 < volume K) :
    (∫ s, midDensity K s) = 1 := by
  let := midLaw_probability hK hV
  simpa using (integral_midLaw hK.measurableSet (fun _ => 1)).symm

/-- The normalized midpoint density of compact K of positive volume is integrable. -/
theorem integrable_midDensity (hK : IsCompact K) (hV : 0 < volume K) :
    Integrable (midDensity K) :=
  Integrable.of_integral_ne_zero ((integral_midDensity hK hV).trans_ne one_ne_zero)

/-! ## Entropy and the combined gap -/

/-- The density can only be nonzero at midpoints of pairs in K. -/
theorem support_midDensity_subset (K : Set (ι → ℝ)) :
    Function.support (midDensity K) ⊆
      (fun p : (ι → ℝ) × (ι → ℝ) => (2 : ℝ)⁻¹ • (p.1 + p.2)) '' (K ×ˢ K) := by
  intro s hs
  have hn : (slice K s).Nonempty := by
    by_contra h
    exact hs (by simp [midDensity, Set.not_nonempty_iff_eq_empty.mp h])
  obtain ⟨t, ht⟩ := hn
  exact ⟨(s + t, s - t), ht, half_sum s t⟩

/-- Compact K gives compact support even without convexity. -/
theorem hasCompactSupport_midDensity (hK : IsCompact K) :
    HasCompactSupport (midDensity K) :=
  HasCompactSupport.of_support_subset_isCompact ((hK.prod hK).image (by fun_prop))
    (support_midDensity_subset K)

/-- Continuous functions vanishing at zero are integrable after composition with
the midpoint density of compact K of positive volume. -/
theorem integrable_comp_midDensity (hK : IsCompact K) (hV : 0 < volume K)
    {g : ℝ → ℝ} (hg : Continuous g) (hzero : g 0 = 0) :
    Integrable (fun s => g (midDensity K s)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ))
    (b := 2 ^ Fintype.card ι / volume.real K)).exists_bound_of_continuousOn hg.continuousOn
  have hi : IntegrableOn (fun s => g (midDensity K s)) (tsupport (midDensity K)) :=
    Measure.integrableOn_of_bounded (hasCompactSupport_midDensity hK).measure_lt_top.ne
      (hg.measurable.comp (measurable_midDensity hK.measurableSet)).aestronglyMeasurable
      (Eventually.of_forall fun s => hC _ ⟨midDensity_nonneg K s, midDensity_le hK hV s⟩)
  apply hi.integrable_of_forall_notMem_eq_zero
  intro s hs
  rw [image_eq_zero_of_notMem_tsupport hs, hzero]

/-- The entropy integrand is integrable for compact K of positive volume. -/
theorem integrable_midDensity_mul_log (hK : IsCompact K) (hV : 0 < volume K) :
    Integrable (fun s => midDensity K s * Real.log (midDensity K s)) :=
  integrable_comp_midDensity hK hV Real.continuous_mul_log (by simp)

/-- Multiplying by the density extends the logarithmic identity across null slices
of compact K of positive volume. -/
theorem midDensity_mul_log_volume_slice (hK : IsCompact K) (hV : 0 < volume K) (s : ι → ℝ) :
    midDensity K s * Real.log (volume.real (slice K s)) =
      midDensity K s * Real.log (midDensity K s) +
        midDensity K s * (2 * Real.log (volume.real K) - Fintype.card ι * Real.log 2) := by
  by_cases hs : volume.real (slice K s) = 0
  · simp [midDensity, hs]
  have hv := volumeReal_pos hK hV
  have he : Real.log (midDensity K s) =
      Fintype.card ι * Real.log 2 + Real.log (volume.real (slice K s)) -
        2 * Real.log (volume.real K) := by
    rw [midDensity, Real.log_div (mul_ne_zero (by positivity) hs) (by positivity),
      Real.log_mul (by positivity) hs, Real.log_pow, Real.log_pow, Nat.cast_ofNat]
  rw [he]
  ring

/-- The weighted conditional entropy is integrable for compact K of positive volume. -/
theorem integrable_midDensity_mul_log_volume_slice (hK : IsCompact K) (hV : 0 < volume K) :
    Integrable (fun s => midDensity K s * Real.log (volume.real (slice K s))) := by
  simp_rw [midDensity_mul_log_volume_slice hK hV]
  exact (integrable_midDensity_mul_log hK hV).add ((integrable_midDensity hK hV).mul_const _)

/-- For compact K of positive volume, the two entropies sum to the joint entropy. -/
theorem midEntropy_add_integral_log_volume_slice (hK : IsCompact K) (hV : 0 < volume K) :
    midEntropy K + (∫ s, midDensity K s * Real.log (volume.real (slice K s))) =
      2 * Real.log (volume.real K) - Fintype.card ι * Real.log 2 := by
  simp_rw [midDensity_mul_log_volume_slice hK hV]
  rw [integral_add (integrable_midDensity_mul_log hK hV)
    ((integrable_midDensity hK hV).mul_const _), integral_mul_const, integral_midDensity hK hV,
    one_mul, midEntropy, neg_add_cancel_left]

section Decomposition

variable [DecidableEq ι]

private theorem weighted_gap_eq (K : Set (ι → ℝ)) (s : ι → ℝ) :
    midDensity K s * gap (slice K s) =
      2 * (midDensity K s * Real.log (volume.real (slice K s))) -
        midDensity K s * (Fintype.card ι * Real.log 12) -
        midDensity K s * Real.log (cov (slice K s)).det := by
  unfold gap
  ring

/-- For compact K of positive volume, integrability of the weighted slice
log-determinant suffices for integrability of the weighted slice gap. -/
theorem integrable_midDensity_mul_gap (hK : IsCompact K) (hV : 0 < volume K)
    (hlog : Integrable (fun s => midDensity K s * Real.log (cov (slice K s)).det)) :
    Integrable (fun s => midDensity K s * gap (slice K s)) := by
  simp_rw [weighted_gap_eq]
  exact (((integrable_midDensity_mul_log_volume_slice hK hV).const_mul _).sub
    ((integrable_midDensity hK hV).mul_const _)).sub hlog

/-- Section 1 decomposition for compact K of positive volume, positive covariance
determinant and integrable density-weighted slice log-determinant. -/
theorem combined_eq_entropyGain_add_covarianceGain (hK : IsCompact K) (hV : 0 < volume K)
    (hdet : 0 < (cov K).det)
    (hlog : Integrable (fun s => midDensity K s * Real.log (cov (slice K s)).det)) :
    combined K = entropyGain K + covarianceGain K := by
  have hi := (integrable_midDensity_mul_log_volume_slice hK hV).const_mul (2 : ℝ)
  have hj := (integrable_midDensity hK hV).mul_const (Fintype.card ι * Real.log 12)
  have h12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Nat.cast_ofNat]
  unfold combined entropyGain covarianceGain
  simp_rw [weighted_gap_eq]
  rw [integral_sub (hi.sub' hj) hlog, integral_sub hi hj, integral_const_mul,
    integral_mul_const, integral_midDensity hK hV, gap, Matrix.det_smul,
    Real.log_mul (by positivity) hdet.ne', Real.log_pow, h12]
  linarith only [midEntropy_add_integral_log_volume_slice hK hV]

end Decomposition

/-! ## Covariance on a compact set -/

open ProbabilityTheory
open scoped Matrix

/-- Continuous scalar functions on compact K of positive volume have finite second moment. -/
theorem memLp_uniform (hK : IsCompact K) (hV : 0 < volume K)
    {f : (ι → ℝ) → ℝ} (hf : Continuous f) : MemLp f 2 (uniform K) := by
  let := uniform_probability hV hK.measure_lt_top
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (Measure.ae_smul_measure ((ae_restrict_mem hK.measurableSet).mono hC) _)

/-- For compact K of positive volume, the covariance quadratic form is the
variance of the associated linear functional. -/
theorem variance_dotProduct (hK : IsCompact K) (hV : 0 < volume K) (w : ι → ℝ) :
    variance (fun x => w ⬝ᵥ x) (uniform K) = w ⬝ᵥ (cov K *ᵥ w) := by
  let := uniform_probability hV hK.measure_lt_top
  exact variance_fun_sum_mul (μ := uniform K) (Z := fun (i : ι) (x : ι → ℝ) => x i)
    (fun i => memLp_uniform hK hV (continuous_apply i)) w

/-- On compact K of positive volume, no nonzero linear functional can be
almost surely constant since affine hyperplanes are Lebesgue null. -/
theorem cov_posDef (hK : IsCompact K) (hV : 0 < volume K) : (cov K).PosDef := by
  let := uniform_probability hV hK.measure_lt_top
  have hps : (cov K).PosSemidef :=
    posSemidef_covariance (μ := uniform K) (Z := fun (i : ι) (x : ι → ℝ) => x i)
      (fun i => memLp_uniform hK hV (continuous_apply i))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hps.isHermitian fun w hw => ?_
  rw [star_trivial, ← variance_dotProduct hK hV]
  refine lt_of_le_of_ne' (variance_nonneg _ _) fun hz => ?_
  let L : (ι → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ w
  have hker : L.ker ≠ ⊤ := by
    intro he
    have h : w ∈ L.ker := he.symm ▸ Submodule.mem_top
    exact hw (dotProduct_self_eq_zero.mp (show w ⬝ᵥ w = 0 from h))
  have ha := ae_eq_integral_of_variance_eq_zero (memLp_uniform hK hV
    L.continuous_of_finiteDimensional) hz
  obtain ⟨y, hy⟩ := ha.exists
  have hn : ∀ᵐ x ∂(volume : Measure (ι → ℝ)), x + -y ∉ L.ker :=
    measure_eq_zero_iff_ae_notMem.mp
      ((measure_preimage_add_right volume (-y) (L.ker : Set (ι → ℝ))).trans
        (Measure.addHaar_submodule volume _ hker))
  have hn' : ∀ᵐ x ∂uniform K, x + -y ∉ L.ker := Measure.ae_smul_measure (ae_restrict_of_ae hn) _
  obtain ⟨x, hx, hnx⟩ := (ha.and hn').exists
  exact hnx (LinearMap.mem_ker.mpr (by rw [map_add, map_neg, hx, hy, add_neg_cancel]))

/-- Under the midpoint law of compact K, slice covariances are positive definite a.e. -/
theorem ae_cov_slice_posDef (hK : IsCompact K) :
    ∀ᵐ s ∂midLaw K, (cov (slice K s)).PosDef :=
  (ae_slice_volume hK.measurableSet).mono fun s hs => cov_posDef (isCompact_slice hK s) hs.1

/-- Jointly measurable functions have measurable averages over the slices of measurable K. -/
theorem measurable_uniform_slice_integral (hK : MeasurableSet K)
    {g : (ι → ℝ) × (ι → ℝ) → ℝ} (hg : Measurable g) :
    Measurable (fun s => ∫ t, g (s, t) ∂uniform (slice K s)) := by
  let A := {p : (ι → ℝ) × (ι → ℝ) | p.1 + p.2 ∈ K ∧ p.1 - p.2 ∈ K}
  have hm : MeasurableSet A := measurableSet_slice_graph hK
  have hv := measurable_volume_slice hK
  have he (s : ι → ℝ) : (∫ t, g (s, t) ∂uniform (slice K s)) =
      ((volume (slice K s))⁻¹).toReal * ∫ t, A.indicator g (s, t) := by
    rw [uniform, integral_smul_measure, smul_eq_mul,
      ← integral_indicator (measurableSet_slice hK s)]
    congr 1
  simp_rw [he]
  exact hv.inv.ennreal_toReal.mul (hg.indicator hm).stronglyMeasurable.integral_prod_right'.measurable

/-- For measurable K the whole covariance matrix of the slice is measurable in s. -/
theorem measurable_cov_slice (hK : MeasurableSet K) :
    Measurable (fun s => cov (slice K s)) := by
  have hm (i : ι) : Measurable (fun s => ∫ t, t i ∂uniform (slice K s)) :=
    measurable_uniform_slice_integral hK (g := fun p => p.2 i) (by fun_prop)
  have hc (i : ι) : Measurable (fun p : (ι → ℝ) × (ι → ℝ) =>
      p.2 i - ∫ t, t i ∂uniform (slice K p.1)) :=
    ((measurable_pi_apply i).comp measurable_snd).sub ((hm i).comp measurable_fst)
  exact Measurable.of_eval_matrix _ fun i j =>
    measurable_uniform_slice_integral hK ((hc i).mul (hc j))

variable [DecidableEq ι]

/-- Slice determinants have a uniform upper bound on the positive-volume slices
of any compact K. -/
theorem exists_det_cov_slice_le (hK : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧ ∀ s, 0 < volume (slice K s) → (cov (slice K s)).det ≤ D := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  have hd : Continuous (fun A : ι → ι → ℝ => (Matrix.of A).det) :=
    continuous_id.matrixOf.matrix_det
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ι → ι → ℝ) ((R + R) ^ 2)).exists_bound_of_continuousOn
    hd.continuousOn
  refine ⟨max 1 C, lt_max_of_lt_left zero_lt_one, fun s hs => ?_⟩
  let := uniform_probability hs (isCompact_slice hK s).measure_lt_top
  have ht : ∀ᵐ t ∂uniform (slice K s), ∀ i, ‖t i‖ ≤ R := by
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem (measurableSet_slice hK.measurableSet s)] with t h i
    have ha := abs_le.mp (show |s i + t i| ≤ R from
      (norm_le_pi_norm (s + t) i).trans (hR _ h.1))
    have hb := abs_le.mp (show |s i - t i| ≤ R from
      (norm_le_pi_norm (s - t) i).trans (hR _ h.2))
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hm (i : ι) : ‖∫ t, t i ∂uniform (slice K s)‖ ≤ R := by
    simpa using norm_integral_le_of_norm_le_const
      (f := fun t : ι → ℝ => t i) (ht.mono fun _ h => h i)
  refine (le_abs_self _).trans
    ((hC (fun i j => cov (slice K s) i j) ?_).trans (le_max_right _ _))
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (sq_nonneg _)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (sq_nonneg _)]
  intro j
  rw [cov, Matrix.of_apply, covariance]
  refine (norm_integral_le_of_norm_le_const (C := (R + R) ^ 2) ?_).trans (by simp)
  filter_upwards [ht] with t h
  rw [norm_mul, sq]
  exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add (h i) (hm i)))
    ((norm_sub_le _ _).trans (add_le_add (h j) (hm j))) (norm_nonneg _)
    (add_nonneg ((norm_nonneg _).trans (h i)) ((norm_nonneg _).trans (hm i)))

/-! ## The lower determinant bound and integrability -/

open scoped MatrixOrder in
/-- A positive definite matrix can be transformed to the identity. -/
private theorem exists_whitening {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ W : Matrix ι ι ℝ, W * (A * Wᵀ) = 1 := by
  let B := CFC.sqrt A
  have hB : B * B = A := CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg
  have hu : IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have hd := congrArg Matrix.det hB
    rw [Matrix.det_mul, h, zero_mul] at hd
    exact hA.det_pos.ne hd
  have hp : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hs : (B⁻¹)ᵀ = B⁻¹ := hp.isHermitian.inv.isSymm.eq
  refine ⟨B⁻¹, ?_⟩
  rw [hs, ← hB, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
    Matrix.mul_one, Matrix.nonsing_inv_mul _ hu]

/-- The sum of squared centered, whitened coordinates has expectation equal to
the dimension for compact K of positive volume. -/
private theorem whitened_second_moment (hK : IsCompact K) (hV : 0 < volume K)
    {W : Matrix ι ι ℝ} (hW : W * (cov K * Wᵀ) = 1) :
    ∃ b : ι → ℝ, (∫ x, ∑ i, ((W *ᵥ x) i - b i) ^ 2 ∂uniform K) = Fintype.card ι ∧
      Integrable (fun x => ∑ i, ((W *ᵥ x) i - b i) ^ 2) (uniform K) := by
  let b := fun i => ∫ x, (W *ᵥ x) i ∂uniform K
  have hc (i : ι) : Continuous (fun x => (W *ᵥ x) i) :=
    (continuous_apply i).comp W.toLin'.continuous_of_finiteDimensional
  have hi (i : ι) : Integrable (fun x => ((W *ᵥ x) i - b i) ^ 2) (uniform K) :=
    (memLp_uniform hK hV ((hc i).sub continuous_const)).integrable_sq
  refine ⟨b, ?_, integrable_finsetSum _ (fun i _ => hi i)⟩
  have he (i : ι) : (∫ x, ((W *ᵥ x) i - b i) ^ 2 ∂uniform K) = 1 := by
    rw [← variance_eq_integral (hc i).aemeasurable]
    change variance (fun x => W i ⬝ᵥ x) (uniform K) = 1
    rw [variance_dotProduct hK hV]
    change (W * (cov K * Wᵀ)) i i = 1
    rw [hW, Matrix.one_apply_eq]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [he]

omit [DecidableEq ι] in
/-- A centered second moment equal to the dimension forces mass in a fixed ball. -/
private theorem mass_closedBall_of_second_moment {μ : Measure (ι → ℝ)}
    [IsProbabilityMeasure μ] {g : (ι → ℝ) → ι → ℝ} (hg : Continuous g)
    (he : (∫ x, ∑ i, g x i ^ 2 ∂μ) = Fintype.card ι)
    (hi : Integrable (fun x => ∑ i, g x i ^ 2) μ) :
    1 ≤ μ.real (g ⁻¹' Metric.closedBall 0 ((Fintype.card ι : ℝ) + 1)) *
      ((Fintype.card ι : ℝ) + 1) := by
  let N := (Fintype.card ι : ℝ) + 1
  let S := g ⁻¹' Metric.closedBall 0 N
  have hs : MeasurableSet S := hg.measurable Metric.isClosed_closedBall.measurableSet
  have hp : 0 ≤ N := by unfold N; positivity
  have hpt (x) : N - ∑ i, g x i ^ 2 ≤ S.indicator (fun _ => N) x := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Set.indicator_of_notMem hx, sub_nonpos]
    have hn : ¬∀ i, ‖g x i‖ ≤ N := by
      intro h
      exact hx (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hp).mpr h))
    obtain ⟨i, hi'⟩ := not_forall.mp hn
    rw [Real.norm_eq_abs, not_le] at hi'
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => g x j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have h1 : 1 ≤ N := by unfold N; simp
    exact hi'.le.trans (by nlinarith [sq_abs (g x i)])
  have h := integral_mono ((integrable_const N).sub' hi) ((integrable_const N).indicator hs) hpt
  rw [integral_sub (integrable_const N) hi, he, integral_const, probReal_univ, one_smul,
    integral_indicator_const N hs, smul_eq_mul] at h
  simpa [N, S] using h

omit [DecidableEq ι] in
/-- A set of finite volume capturing at least 1/N of the uniform law bounds the body volume. -/
private theorem volume_le_of_uniform_mass (hK : IsCompact K) (hV : 0 < volume K)
    {S : Set (ι → ℝ)} (hS : volume S < ∞) {N : ℝ} (hN : 0 ≤ N)
    (hm : 1 ≤ (uniform K).real S * N) : volume.real K ≤ volume.real S * N := by
  have he : (uniform K).real S = (volume.real K)⁻¹ * volume.real (S ∩ K) := by
    simp only [uniform, Measure.real, _root_.smul_apply, smul_eq_mul,
      Measure.restrict_apply' hK.measurableSet, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hv := volumeReal_pos hK hV
  have h := mul_le_mul_of_nonneg_left hm hv.le
  rw [mul_one, he, ← mul_assoc, mul_inv_cancel_left₀ hv.ne'] at h
  exact h.trans (mul_le_mul_of_nonneg_right (measureReal_mono Set.inter_subset_left hS.ne) hN)

/-- For compact K of positive volume, a ball in whitened coordinates gives a
dimension-only bound on volume divided by the square root of the covariance determinant. -/
theorem volume_le_sqrt_det_cov (hK : IsCompact K) (hV : 0 < volume K) :
    volume.real K ≤ Real.sqrt (cov K).det *
      (volume.real (Metric.closedBall (0 : ι → ℝ) ((Fintype.card ι : ℝ) + 1)) *
        ((Fintype.card ι : ℝ) + 1)) := by
  let := uniform_probability hV hK.measure_lt_top
  obtain ⟨W, hW⟩ := exists_whitening (cov_posDef hK hV)
  obtain ⟨b, he, hi⟩ := whitened_second_moment hK hV hW
  have hd : W.det ^ 2 * (cov K).det = 1 := by
    have h := congrArg Matrix.det hW
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    linarith only [h]
  have hn : W.det ≠ 0 := by
    intro hz
    simp [hz] at hd
  have hs : Real.sqrt (cov K).det = |W.det⁻¹| := by
    have h : (cov K).det = (W.det⁻¹) ^ 2 := by
      rw [inv_pow]
      exact eq_inv_of_mul_eq_one_right hd
    rw [h, Real.sqrt_sq_eq_abs]
  let g := fun x => W.mulVecLin x + -b
  let N := (Fintype.card ι : ℝ) + 1
  let B := Metric.closedBall (0 : ι → ℝ) N
  have hg : Continuous g := W.mulVecLin.continuous_of_finiteDimensional.add continuous_const
  have hm : 1 ≤ (uniform K).real (g ⁻¹' B) * N := by
    apply mass_closedBall_of_second_moment hg
    · simpa only [g, Pi.add_apply, Pi.neg_apply, Matrix.mulVecLin_apply, sub_eq_add_neg] using he
    · simpa only [g, Pi.add_apply, Pi.neg_apply, Matrix.mulVecLin_apply, sub_eq_add_neg] using hi
  have hp : volume (g ⁻¹' B) = ENNReal.ofReal |W.det⁻¹| * volume B := by
    change volume (W.mulVecLin ⁻¹' ((fun z => z + -b) ⁻¹' B)) = _
    rw [Measure.addHaar_preimage_linearMap _ (by rwa [Matrix.det_mulVecLin]),
      Matrix.det_mulVecLin, measure_preimage_add_right]
  have hfin : volume (g ⁻¹' B) < ∞ := by
    rw [hp]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall _ _).measure_lt_top
  have h := volume_le_of_uniform_mass hK hV hfin (by unfold N; positivity) hm
  rw [hs, ← mul_assoc]
  simpa only [Measure.real, hp, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    using h

/-- For compact K of positive volume the weighted slice log-determinant is
integrable. The lower bound uses the slice volume and the upper bound uses bounded support. -/
theorem integrable_midDensity_mul_log_det_cov_slice (hK : IsCompact K) (hV : 0 < volume K) :
    Integrable (fun s => midDensity K s * Real.log (cov (slice K s)).det) := by
  let N := (Fintype.card ι : ℝ) + 1
  let D := volume.real (Metric.closedBall (0 : ι → ℝ) N) * N
  have hN : 0 < N := by unfold N; positivity
  have hD : 0 < D := mul_pos (volumeReal_pos (isCompact_closedBall _ _)
    (Metric.measure_closedBall_pos volume _ hN)) hN
  obtain ⟨U, _, hU⟩ := exists_det_cov_slice_le hK
  have hm : Measurable (fun s => (cov (slice K s)).det) :=
    (continuous_id.matrix_det (n := ι) (R := ℝ)).measurable.comp
      (measurable_cov_slice hK.measurableSet)
  have hi := integrable_midDensity hK hV
  refine integrable_of_le_of_le
    ((measurable_midDensity hK.measurableSet).mul hm.log).aestronglyMeasurable ?_ ?_
    (((integrable_midDensity_mul_log_volume_slice hK hV).const_mul (2 : ℝ)).sub'
      (hi.mul_const (2 * Real.log D))) (hi.mul_const (Real.log U))
  · filter_upwards with s
    by_cases hs : 0 < volume (slice K s)
    · have hc := isCompact_slice hK s
      have hd := (cov_posDef hc hs).det_pos
      have hl : Real.log (volume.real (slice K s)) ≤
          Real.log (Real.sqrt (cov (slice K s)).det * D) :=
        Real.log_le_log (volumeReal_pos hc hs) (volume_le_sqrt_det_cov hc hs)
      rw [Real.log_mul (Real.sqrt_pos.mpr hd).ne' hD.ne', Real.log_sqrt hd.le] at hl
      linarith only [mul_le_mul_of_nonneg_left hl (midDensity_nonneg K s)]
    · simp [midDensity, Measure.real, nonpos_iff_eq_zero.mp (not_lt.mp hs)]
  · filter_upwards with s
    by_cases hs : 0 < volume (slice K s)
    · exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (cov_posDef (isCompact_slice hK s) hs).det_pos (hU s hs))
        (midDensity_nonneg K s)
    · simp [midDensity, Measure.real, nonpos_iff_eq_zero.mp (not_lt.mp hs)]

/-- The expected slice gap is absolutely integrable for compact K of positive volume. -/
theorem integrable_midDensity_mul_gap_of_compact (hK : IsCompact K) (hV : 0 < volume K) :
    Integrable (fun s => midDensity K s * gap (slice K s)) :=
  integrable_midDensity_mul_gap hK hV (integrable_midDensity_mul_log_det_cov_slice hK hV)

/-- The Section 1 combined identity requires only compactness and positive volume. -/
theorem combined_eq_of_compact (hK : IsCompact K) (hV : 0 < volume K) :
    combined K = entropyGain K + covarianceGain K :=
  combined_eq_entropyGain_add_covarianceGain hK hV (cov_posDef hK hV).det_pos
    (integrable_midDensity_mul_log_det_cov_slice hK hV)

end BlockMax.MidpointLaw
