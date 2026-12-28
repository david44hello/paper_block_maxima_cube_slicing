-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.PairLaw

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal
namespace BlockMax.LocationMix
open MidpointLaw PairLaw
variable {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {k : ℕ}

def offsets (k : ℕ) : Measure (Radii k) :=
  volume.restrict (Icc (1 : Radii k) (fun _ => 2))

instance offsets_prob (k : ℕ) : IsProbabilityMeasure (offsets k) := by
  constructor
  norm_num [offsets,Real.volume_Icc_pi]

lemma support (k : ℕ) : ∀ᵐ u ∂offsets k, u ∈ Icc (1 : Radii k) (fun _ => 2) :=
  ae_restrict_mem measurableSet_Icc

theorem exp_test {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hi : Integrable f μ)
    (h : (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ) ≤ 1) : (∫ x, f x ∂μ) ≤ 0 := by
  have hj := hi.add (integrable_const (1:ℝ))
  have hk := hj.sup (integrable_zero _ _ _)
  have hl : (∫ x, f x + 1 ∂μ) ≤ 1 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [ENNReal.ofReal_one]
    refine (ENNReal.ofReal_le_ofReal (integral_mono hj hk (fun _ => le_max_left _ _))).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hk (ae_of_all _ fun _ => le_max_right _ _)]
    exact (lintegral_mono fun x => ENNReal.ofReal_le_ofReal
      (max_le (Real.add_one_le_exp (f x)) (Real.exp_pos _).le)).trans h
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul] at hl
  linarith only [hl]

lemma log_integrable (hK : IsCompact K) (hV : 0 < volume K) :
    Integrable (fun s => Real.log (midDensity K s)) (midLaw K) := by
  rw [midLaw,integrable_withDensity_iff_integrable_smul'
    (measurable_midDensity hK.measurableSet).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (midDensity_nonneg K _),smul_eq_mul]
  exact integrable_midDensity_mul_log hK hV

lemma midpoint (hK : IsCompact K) (hV : 0 < volume K) :
    MeasurePreserving mid (pairs K) (midLaw K) :=
  ⟨meas_split.fst,map_midpoint hK hV⟩

lemma reference (hK : IsCompact K) (hV : 0 < volume K)
    {G : (ι → ℝ) → ℝ≥0∞} (hm : Measurable G) :
    (∫⁻ p, G (mid p) / ENNReal.ofReal (midDensity K (mid p)) ∂pairs K) ≤ ∫⁻ s, G s := by
  have hd := (measurable_midDensity hK.measurableSet).ennreal_ofReal
  have hf : Measurable (fun s => G s / ENNReal.ofReal (midDensity K s)) := hm.div hd
  rw [(midpoint hK hV).lintegral_comp hf,midLaw,
    lintegral_withDensity_eq_lintegral_mul _ hd hf]
  refine lintegral_mono fun s => ?_
  by_cases h : ENNReal.ofReal (midDensity K s) = 0
  · simp [h]
  · exact (ENNReal.mul_div_cancel h ENNReal.ofReal_ne_top).le

/-- Integrating the translated reference over just the selected unit box
can only reduce its full mass. The shift may depend on both original points. -/
lemma test_mass (hK : IsCompact K) (hV : 0 < volume K)
    (G : (ι → ℝ) → Radii k → ℝ≥0∞) (hm : Measurable (Function.uncurry G))
    (hn : (∫⁻ y, ∫⁻ s, G s y) ≤ 1) (shift : Pair ι → Radii k) (hs : Measurable shift) :
    (∫⁻ z, G (mid z.1) (shift z.1 + z.2) /
      ENNReal.ofReal (midDensity K (mid z.1)) ∂(pairs K).prod (offsets k)) ≤ 1 := by
  let _ := uniform_probability hV hK.measure_lt_top
  let _ : IsProbabilityMeasure (pairs K) := by unfold pairs; infer_instance
  let F := fun p : Pair ι => fun y => G (mid p) y / ENNReal.ofReal (midDensity K (mid p))
  have hF : Measurable (Function.uncurry F) := by
    have h : Measurable (fun z : Pair ι × Radii k => mid z.1) := meas_split.fst.comp measurable_fst
    exact (hm.comp (h.prodMk measurable_snd)).div
      (((measurable_midDensity hK.measurableSet).comp h).ennreal_ofReal)
  have hm' : Measurable (fun z : Pair ι × Radii k => F z.1 (shift z.1 + z.2)) :=
    hF.comp (measurable_fst.prodMk ((hs.comp measurable_fst).add measurable_snd))
  change (∫⁻ z, F z.1 (shift z.1 + z.2) ∂(pairs K).prod (offsets k)) ≤ 1
  rw [lintegral_prod _ hm'.aemeasurable]
  refine le_trans (b := ∫⁻ p, ∫⁻ y, F p y ∂volume ∂pairs K) ?_ ?_
  · refine lintegral_mono fun p => ?_
    rw [← lintegral_add_left_eq_self (F p) (shift p)]
    exact lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
  · rw [lintegral_lintegral_swap hF.aemeasurable]
    exact (lintegral_mono (fun y => reference hK hV (G := fun s => G s y)
      (hm.comp (measurable_id.prodMk measurable_const)))).trans hn

/-- Continuous mixture version of the entropy bound by coding with rounded radii. -/
theorem entropy_upper (hK : IsCompact K) (hV : 0 < volume K)
    (G : (ι → ℝ) → Radii k → ℝ≥0∞) (hm : Measurable (Function.uncurry G))
    (hn : (∫⁻ y, ∫⁻ s, G s y) ≤ 1) (shift : Pair ι → Radii k) (hs : Measurable shift)
    {A : Pair ι × Radii k → ℝ} (hi : Integrable A ((pairs K).prod (offsets k)))
    (hb : ∀ᵐ z ∂(pairs K).prod (offsets k),
      ENNReal.ofReal (Real.exp (-A z)) ≤ G (mid z.1) (shift z.1+z.2)) :
    midEntropy K ≤ ∫ z, A z ∂(pairs K).prod (offsets k) := by
  let _ := uniform_probability hV hK.measure_lt_top
  let _ : IsProbabilityMeasure (pairs K) := by unfold pairs; infer_instance
  let ν := (pairs K).prod (offsets k)
  have hM : MeasurePreserving (fun z : Pair ι × Radii k => mid z.1) ν (midLaw K) :=
    (midpoint hK hV).comp measurePreserving_fst
  let B := fun s => Real.log (midDensity K s)
  have hB : Integrable (fun z : Pair ι × Radii k => B (mid z.1)) ν :=
    hM.integrable_comp_of_integrable (log_integrable hK hV)
  have he : (∫ z, -A z - B (mid z.1) ∂ν) ≤ 0 := by
    apply exp_test (hi.neg.sub hB)
    refine le_trans (lintegral_mono_ae ?_) (test_mass hK hV G hm hn shift hs)
    filter_upwards [hb,hM.quasiMeasurePreserving.ae (ae_slice_volume hK.measurableSet)]
      with z hz hv
    have hp := (midDensity_pos_iff hK hV _).mpr hv.1
    change ENNReal.ofReal (Real.exp (-A z - Real.log (midDensity K (mid z.1)))) ≤ _
    rw [Real.exp_sub,Real.exp_log hp,ENNReal.ofReal_div_of_pos hp]
    exact ENNReal.div_le_div_right hz _
  have hm' : (∫ z : Pair ι × Radii k, B (mid z.1) ∂ν) = ∫ s, B s ∂midLaw K := by
    have hi' : Measurable B := (measurable_midDensity hK.measurableSet).log
    rw [← hM.map_eq,integral_map hM.aemeasurable hi'.aestronglyMeasurable]
  have hn' : Integrable (fun z => -A z) ν := hi.neg
  rw [integral_sub hn' hB,integral_neg,hm',integral_midLaw hK.measurableSet] at he
  unfold midEntropy
  unfold B ν at he
  linarith only [he]

end BlockMax.LocationMix
