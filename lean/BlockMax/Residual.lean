-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Observation
public import BlockMax.PredictionRisk
public import BlockMax.PrefixLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace BlockMax
namespace PredictionRisk
open PrefixLaw Symbols PrefixMoment PrefixCount PriorMoments ChannelEnergy

variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)}

/-- The lower bound is uniform in the two signed face labels. -/
theorem fixed_labels (hP : Admissible P) (hm : ∀ i, 4 ≤ m i)
    (t : Coord m) (f : Code t → ℝ) (A : Labels m) :
    (1/500000000:ℝ) * (v P m t.1 / (1 + clock t)) ≤
      ∫ r, risk P t f A r ∂law P m := by
  have hm' : ∀ i, 0 < m i := fun i => by have := hm i; omega
  let _ := probability hP hm'
  let μ := law P m
  let g := prediction P t f A
  let w := deviation P m t.1
  let b := ∫ r, g r ∂μ
  let L := ∫ r, risk P t f A r ∂μ
  have hw : MemLp w 2 μ := deviation_mem hP hm' _
  have hc : Continuous g := (smooth_prediction hP hm' t f A).continuous
  have hg : Integrable (fun r => (g r - b)^2) μ :=
    CompactMean.integrable hP.compact (support hP m) ((hc.sub continuous_const).pow 2)
  have hi := risk_int hP hm' t f A
  have hv : v P m t.1 = variance w μ := by
    rw [variance_eq_integral hw.aemeasurable]
    unfold w μ
    simp only [mean hP hm',sub_zero,PriorMoments.second hP hm']
  have hv' : (∫ r, (g r - b)^2 ∂μ) ≤ cost (clock t) * L := by
    have he := variance_le hP hm t f A
    rw [variance_eq_integral hc.aemeasurable] at he
    exact he
  have he : v P m t.1 ≤ 2 * L + 2 * (∫ r, (g r - b)^2 ∂μ) := by
    calc
      _ = variance (fun r => b - w r) μ := by
        rw [variance_const_sub hw.aestronglyMeasurable,hv]
      _ ≤ ∫ r, (b - w r)^2 ∂μ := variance_le_expectation_sq
        (aestronglyMeasurable_const.sub hw.aestronglyMeasurable)
      _ ≤ ∫ r, 2 * risk P t f A r + 2 * (g r - b)^2 ∂μ := by
        refine integral_mono_ae ((memLp_const b).sub hw).integrable_sq
          ((hi.const_mul 2).add (hg.const_mul 2)) ?_
        filter_upwards [support hP m] with r hr
        have hl : (g r - w r)^2 ≤ risk P t f A r := squared_error hP hm' t f A hr
        linarith only [hl,sq_nonneg (2*g r - w r - b)]
      _ = _ := by rw [integral_add (hi.const_mul 2) (hg.const_mul 2),integral_const_mul,
                    integral_const_mul]
  have hL : 0 ≤ L := integral_nonneg fun r => integral_nonneg fun s => loss_nn _ _ _ _ _ _
  have hu : 0 ≤ clock t := time_nonneg _ _
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  change _ ≤ L * _
  unfold cost at hv'
  linarith only [he,hv',hL,mul_nonneg hL hu]

private theorem average_labels {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype Y] [MeasurableSingletonClass Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure ν] {F : Y → X → ℝ} {c : ℝ}
    (hi : ∀ y, Integrable (F y) μ) (hb : ∀ y, c ≤ ∫ x, F y x ∂μ) :
    c ≤ ∫ x, ∫ y, F y x ∂ν ∂μ := by
  have he (x) : (∫ y, F y x ∂ν) = ∑ y, ν.real {y} * F y x := by
    rw [integral_fintype (Integrable.of_finite)]
    simp only [smul_eq_mul]
  simp_rw [he]
  rw [integral_finsetSum _ (fun y _ => (hi y).const_mul (ν.real {y}))]
  simp_rw [integral_const_mul]
  have h := integral_mono (μ := ν) (integrable_const c)
    (show Integrable (fun y => ∫ x, F y x ∂μ) ν from Integrable.of_finite) hb
  rw [integral_const,probReal_univ,one_smul,integral_fintype Integrable.of_finite] at h
  exact h

/-- Averaging the bound over the labels proves the statement on the original
two independent bodies with their auxiliary uniform channel noises. -/
theorem all_prefixes (hP : Admissible P) (hm : ∀ i, 4 ≤ m i) :
    Residual P m (1/500000000) := by
  intro t V hV hB
  have hm' : ∀ i, 0 < m i := fun i => by have := hm i; omega
  let _ := labels_probability hm'
  obtain ⟨f,he⟩ := disintegrate hP hm' t V hV hB
  rw [he]
  exact average_labels (ν := labelsLaw m) (F := fun A => risk P t f A)
    (risk_int hP hm' t f) (fixed_labels hP hm t f)

end PredictionRisk

theorem prediction_bound : PredictionBound :=
  ⟨1/500000000,by norm_num,4,fun _ _ _ hP _ hm => PredictionRisk.all_prefixes hP hm⟩

theorem symbol_gain : SymbolGain := gain_of_prediction prediction_bound

/-- Theorem 5.1. Both midpoint lower bounds and the strict signs hold
uniformly in the number of blocks and their size ratios. -/
theorem midpoint_gain : ExtraClaim := extra_from_prediction prediction_bound

end BlockMax
