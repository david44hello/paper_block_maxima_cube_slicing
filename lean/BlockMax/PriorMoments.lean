-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Prior
public import BlockMax.LogCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
namespace BlockMax.PriorMoments
open Survival
variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

abbrev law (P : Set (Radii k)) (m : Fin k → ℕ) := (uniform (body P m)).map radius

def ratio (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (r : Radii k) :=
  r i / meanWidth P m i

def deviation (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (r : Radii k) :=
  width P i r / meanWidth P m i - 1

theorem probability (hP : Admissible P) (hm : ∀ i, 0 < m i) : IsProbabilityMeasure (law P m) := by
  let _ := hP.uniform_probability hm
  exact ⟨by rw [law, Measure.map_apply continuous_radius.measurable MeasurableSet.univ,
    preimage_univ,measure_univ]⟩

theorem support (hP : Admissible P) (m : Fin k → ℕ) :
    ∀ᵐ r ∂law P m, r ∈ P := by
  exact (ae_map_iff (continuous_radius (m := m)).measurable.aemeasurable
    hP.compact.measurableSet).mpr (hP.ae_body m)

theorem positive (hP : Admissible P) (hm : ∀ i, 0 < m i) :
    ∀ᵐ r ∂law P m, ∀ i, 0 < r i := by
  apply ae_all_iff.mpr
  intro i
  rw [law,ae_map_iff continuous_radius.measurable.aemeasurable
    (measurableSet_lt measurable_const (measurable_pi_apply i))]
  exact Independent.ae_radius_pos hP (hm i)

theorem measurable_deviation (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    Measurable (deviation P m i) := by
  unfold deviation
  rw [Independent.width_eq_sectionWidth hP]
  exact (((Independent.compactDownSet hP).measurable_width i).div_const _).sub_const _

theorem deviation_mem (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    MemLp (deviation P m i) 2 (law P m) := by
  let _ := hP.uniform_probability hm
  rw [law,memLp_map_measure_iff (measurable_deviation hP m i).aestronglyMeasurable
    continuous_radius.measurable.aemeasurable]
  exact (relwidth_mem hP hm i).sub (memLp_const (1:ℝ))

theorem mean (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    (∫ r, deviation P m i r ∂law P m) = 0 := by
  let _ := hP.uniform_probability hm
  rw [law,integral_map continuous_radius.measurable.aemeasurable
    (measurable_deviation hP m i).aestronglyMeasurable]
  change (∫ x, relativeWidth P m i x - 1 ∂uniform (body P m)) = 0
  rw [integral_sub ((relwidth_mem hP hm i).integrable (by norm_num)) (integrable_const _),
    relwidth_mean hP hm,integral_const,probReal_univ,one_smul,sub_self]

theorem second (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    (∫ r, deviation P m i r ^ 2 ∂law P m) = v P m i := by
  rw [law,integral_map continuous_radius.measurable.aemeasurable
    ((measurable_deviation hP m i).pow_const _).aestronglyMeasurable]
  exact relwidth_square hP hm i

/-- The inverse-square cost of an ordinary coordinate. -/
theorem inverse (hP : Admissible P) (hm : ∀ i, 4 ≤ m i) (i : Fin k) :
    Integrable (fun r => (ratio P m i r)⁻¹ ^ 2) (law P m) ∧
    (∫ r, (ratio P m i r)⁻¹ ^ 2 ∂law P m) ≤ 10 := by
  have hr : AEMeasurable radius (uniform (body P m)) := continuous_radius.measurable.aemeasurable
  have h := (Prior.inv_radius_estimate (m := m) hP (fun j => by have := hm j; omega)
    (i := i) (by have := hm i; omega)).1.integrable_sq
  simp only [ratio,inv_div,law]
  have hf : Measurable (fun r : Radii k => (meanWidth P m i / r i)^2) := by fun_prop
  rw [integrable_map_measure hf.aestronglyMeasurable hr,integral_map hr hf.aestronglyMeasurable]
  constructor
  · simpa only [Function.comp_def,div_eq_mul_inv,mul_pow] using
      h.const_mul (meanWidth P m i ^ 2)
  · exact (Prior.integral_meanWidth_div_radius_sq_le hP hm i).trans (by norm_num)

/-- The shifted-square cost of an endpoint is bounded by the permitted width. -/
theorem shifted (hP : Admissible P) (hm : ∀ i, 4 ≤ m i) (i : Fin k) :
    Integrable (fun r => (2 + ratio P m i r)^2) (law P m) ∧
    (∫ r, (2 + ratio P m i r)^2 ∂law P m) ≤ 32 := by
  have hm' : ∀ i, 0 < m i := fun i => by have := hm i; omega
  let _ := probability hP hm'
  have hi := ((deviation_mem hP hm' i).integrable_sq).const_mul (2:ℝ)
  have hh := (integrable_const (μ := law P m) (18:ℝ)).add hi
  have hle : ∀ᵐ r ∂law P m, (2 + ratio P m i r)^2 ≤ 18 + 2 * deviation P m i r^2 := by
    filter_upwards [support hP m] with r hr
    have hp := hP.meanWidth_pos hm' i
    have ha : 0 ≤ ratio P m i r := div_nonneg (hP.nonneg _ hr i) hp.le
    have hb : ratio P m i r ≤ deviation P m i r + 1 := by
      rw [deviation,sub_add_cancel]
      exact div_le_div_of_nonneg_right (hP.le_width hr i) hp.le
    have ht := pow_le_pow_left₀ (by positivity : 0 ≤ 2 + ratio P m i r)
      (add_le_add_right hb (2:ℝ)) 2
    linarith only [ht,sq_nonneg (3 - deviation P m i r)]
  have hq : Integrable (fun r => (2 + ratio P m i r)^2) (law P m) := by
    refine hh.mono' (by apply Measurable.aestronglyMeasurable; unfold ratio; fun_prop) ?_
    filter_upwards [hle] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨hq,(integral_mono_ae hq hh hle).trans ?_⟩
  simp only [Pi.add_apply, integral_add (integrable_const _) hi,integral_const_mul,
    integral_const,probReal_univ,one_smul,second hP hm']
  have hm4 : (4:ℝ) ≤ m i := by exact_mod_cast hm i
  have hv := (Prior.v_le hP hm i).trans (show 8/(m i:ℝ) ≤ 2 from
    (div_le_iff₀ (by linarith)).mpr (by linarith))
  linarith

end BlockMax.PriorMoments
