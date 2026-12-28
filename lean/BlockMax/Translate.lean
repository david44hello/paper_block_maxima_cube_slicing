-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
namespace BlockMax.Translate

open Set MeasureTheory
open scoped ENNReal symmDiff

/-! ### Extending interval comparisons to Borel measures -/

/-- For finite Borel measures on the line, comparison on half-open intervals suffices. -/
theorem measure_le_of_Ico {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b : ℝ, a ≤ b → μ (Ico a b) ≤ ν (Ico a b)) : μ ≤ ν := by
  let C := {s : Set ℝ | ∃ a b, a ≤ b ∧ s = Ico a b}
  -- Mathlib supplies the semiring of Ioc intervals. Reverse the order to obtain Ico.
  have hC : IsSetSemiring C := by
    have heq : C = {s : Set ℝᵒᵈ | ∃ a b, a ≤ b ∧ s = Ioc a b} := by
      ext s
      constructor
      · rintro ⟨a, b, hab, rfl⟩
        exact ⟨b, a, hab, Set.ext fun _ => and_comm⟩
      · rintro ⟨a, b, hab, rfl⟩
        exact ⟨b, a, hab, Set.ext fun _ => and_comm⟩
    rw [heq]
    exact IsSetSemiring.Ioc (α := ℝᵒᵈ)
  have hmeas : ∀ s ∈ C, MeasurableSet s := by
    rintro _ ⟨a, b, _, rfl⟩
    exact measurableSet_Ico
  have hgen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le hmeas)
    refine (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ico ℝ)).le.trans ?_
    apply MeasurableSpace.generateFrom_mono
    rintro _ ⟨a, b, hab, rfl⟩
    exact ⟨a, b, hab.le, rfl⟩
  have hcover : ∃ D : Set (Set ℝ), D.Countable ∧ D ⊆ C ∧ (μ + ν) (⋃₀ D)ᶜ = 0 := by
    let D := range fun n : ℕ => Ico (-(n : ℝ)) (n : ℝ)
    refine ⟨D, countable_range _, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact ⟨_, _, neg_le_self (by positivity), rfl⟩
    · have hD : ⋃₀ D = univ := by
        refine sUnion_eq_univ_iff.mpr fun x => ?_
        obtain ⟨n, hn⟩ := exists_nat_gt |x|
        exact ⟨_, ⟨n, rfl⟩, (abs_lt.mp hn).1.le, (abs_lt.mp hn).2⟩
      simp [hD]
  refine Measure.le_iff.mpr fun s hs => ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  -- Approximate once for the sum so both errors together cost at most ε.
  obtain ⟨u, hu, hdiff⟩ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring hC hcover hgen hs
      (ENNReal.coe_pos.mpr hε)
  obtain ⟨P, hP⟩ := hC.mem_supClosure_iff.mp hu
  have hu_le : μ u ≤ ν u := by
    have hm := fun b hb => hmeas b (hP hb)
    rw [← P.sup_parts, Finset.sup_set_eq_biUnion,
      measure_biUnion_finset P.disjoint hm, measure_biUnion_finset P.disjoint hm]
    refine Finset.sum_le_sum fun b hb => ?_
    obtain ⟨x, y, hxy, rfl⟩ := hP hb
    exact h x y hxy
  have hs' : s ⊆ u ∪ (u ∆ s) := by grind
  have hu' : u ⊆ s ∪ (u ∆ s) := by grind
  calc
    μ s ≤ μ u + μ (u ∆ s) := (measure_mono hs').trans (measure_union_le _ _)
    _ ≤ ν s + ν (u ∆ s) + μ (u ∆ s) :=
      add_le_add_left (hu_le.trans ((measure_mono hu').trans (measure_union_le _ _))) _
    _ = ν s + (μ + ν) (u ∆ s) := by
      rw [add_apply, add_assoc, add_comm (ν (u ∆ s))]
    _ ≤ ν s + ε := by gcongr

/-! ### Log-concavity and the survival ratio -/

/-- Multiplicative log-concavity, including zero values and the segment endpoints. -/
def LogConcave (S : ℝ → ℝ) : Prop :=
  ∀ (s t : ℝ) {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
    S s ^ a * S t ^ b ≤ S (a * s + b * t)

/-- Log-concavity of a nonnegative function compares products across a positive shift. -/
theorem LogConcave.mul_le_mul_shift {S : ℝ → ℝ} (hS : LogConcave S)
    (h₀ : ∀ x, 0 ≤ S x) {a b d : ℝ} (hab : a ≤ b) (hd : 0 < d) :
    S a * S (b + d) ≤ S b * S (a + d) := by
  have hlen : 0 < b + d - a := by linarith
  -- Swapping the interpolation weights gives the two inner points b and a + d.
  let u := d / (b + d - a)
  let v := (b - a) / (b + d - a)
  have hu : 0 ≤ u := div_nonneg hd.le hlen.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hab) hlen.le
  have huv : u + v = 1 := by unfold u v; field_simp; ring
  have hb : u * a + v * (b + d) = b := by unfold u v; field_simp; ring
  have ha : v * a + u * (b + d) = a + d := by unfold u v; field_simp; ring
  have h₁ := hS a (b + d) hu hv huv
  have h₂ := hS a (b + d) hv hu ((add_comm v u).trans huv)
  rw [hb] at h₁
  rw [ha] at h₂
  have hp := mul_le_mul h₁ h₂
    (mul_nonneg (Real.rpow_nonneg (h₀ a) _) (Real.rpow_nonneg (h₀ (b + d)) _)) (h₀ b)
  rw [mul_mul_mul_comm, ← Real.rpow_add_of_nonneg (h₀ a) hu hv,
    ← Real.rpow_add_of_nonneg (h₀ (b + d)) hv hu, add_comm v u, huv,
    Real.rpow_one, Real.rpow_one] at hp
  exact hp

/-- Survival for the closed upper ray, counting any atom at the threshold. -/
def survival (μ : Measure ℝ) (x : ℝ) : ℝ := μ.real (Ici x)

/-- The survival ratio for a right shift by `d`. -/
def ratio (μ : Measure ℝ) (d x : ℝ) : ℝ := survival μ x / survival μ (x + d)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a b d t : ℝ}

/-- A finite measure has nonincreasing survival. -/
theorem survival_antitone (μ : Measure ℝ) [IsFiniteMeasure μ] : Antitone (survival μ) :=
  fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)

/-- Positive survival at the shifted endpoint ensures positive denominators to its left. -/
theorem survival_shift_pos (hpos : 0 < survival μ (t + d)) (ha : a ≤ t) :
    0 < survival μ (a + d) :=
  hpos.trans_le (survival_antitone μ (by gcongr))

/-- Under log-concavity, the ratio for a positive shift is increasing up to a
threshold whose translated survival is positive. -/
theorem ratio_monotoneOn (hS : LogConcave (survival μ)) (hd : 0 < d)
    (hpos : 0 < survival μ (t + d)) : MonotoneOn (ratio μ d) (Iic t) := by
  intro x hx y hy hxy
  exact (div_le_div_iff₀ (survival_shift_pos hpos hx) (survival_shift_pos hpos hy)).mpr
    (hS.mul_le_mul_shift (fun _ => measureReal_nonneg) hxy hd)

/-- The density obtained from a finite measure's survival ratio is Borel. -/
theorem measurable_density (μ : Measure ℝ) [IsFiniteMeasure μ] (d : ℝ) :
    Measurable (fun x => ENNReal.ofReal (ratio μ d x)) :=
  let hm := (survival_antitone μ).measurable
  (hm.div (hm.comp (measurable_id.add_const d))).ennreal_ofReal

/-! ### Translation of intervals -/

/-- The mass of a half-open interval is a difference of survivals for a finite measure. -/
theorem mass_Ico (μ : Measure ℝ) [IsFiniteMeasure μ] (hab : a ≤ b) :
    μ (Ico a b) = ENNReal.ofReal (survival μ a - survival μ b) := by
  rw [← Ici_sdiff_Ici, ← ofReal_measureReal, measureReal_sdiff
    (Ici_subset_Ici.mpr hab) measurableSet_Ici]
  rfl

private theorem preimage_sub_Ico (a b d : ℝ) :
    (fun y => y - d) ⁻¹' Ico a b = Ico (a + d) (b + d) := by
  ext y
  simp only [mem_preimage, mem_Ico, le_sub_iff_add_le, sub_lt_iff_lt_add]

private theorem survival_sub_le (hS : LogConcave (survival μ)) (hd : 0 < d)
    (hpos : 0 < survival μ (t + d)) (hab : a ≤ b) (hbt : b ≤ t) :
    survival μ a - survival μ b ≤
      ratio μ d a * (survival μ (a + d) - survival μ (b + d)) := by
  have ha := survival_shift_pos hpos (hab.trans hbt)
  have hb := survival_shift_pos hpos hbt
  have hm := ratio_monotoneOn hS hd hpos (show a ∈ Iic t from hab.trans hbt) hbt hab
  calc
    _ = ratio μ d a * survival μ (a + d) - ratio μ d b * survival μ (b + d) := by
      unfold ratio
      rw [div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hb.ne']
    _ ≤ _ := by rw [mul_sub]; gcongr

/-- With log-concave survival positive at `t + d`, an interval ending at or before
`t` has mass bounded by its right translate's mass times the left endpoint ratio. -/
theorem measure_Ico_le_ratio_mul (hS : LogConcave (survival μ)) (hd : 0 < d)
    (hpos : 0 < survival μ (t + d)) (hab : a ≤ b) (hbt : b ≤ t) :
    μ (Ico a b) ≤ ENNReal.ofReal (ratio μ d a) * μ (Ico (a + d) (b + d)) := by
  have hr : 0 ≤ ratio μ d a := div_nonneg measureReal_nonneg measureReal_nonneg
  rw [mass_Ico μ hab, mass_Ico μ (show a + d ≤ b + d by gcongr),
    ← ENNReal.ofReal_mul hr]
  exact ENNReal.ofReal_le_ofReal (survival_sub_le hS hd hpos hab hbt)

/-- On any half-open interval up to the cutoff, log-concave survival and positivity
at the shifted cutoff give domination by the shifted measure with the ratio density. -/
theorem measure_Ico_le_withDensity (hS : LogConcave (survival μ)) (hd : 0 < d)
    (hpos : 0 < survival μ (t + d)) (hbt : b ≤ t) :
    μ (Ico a b) ≤
      (μ.map (fun y => y - d)).withDensity (fun x => ENNReal.ofReal (ratio μ d x))
        (Ico a b) := by
  by_cases hab : a ≤ b
  · have hmap : (μ.map (fun y => y - d)) (Ico a b) = μ (Ico (a + d) (b + d)) := by
      have hsub : Measurable (fun y : ℝ => y - d) := measurable_id.sub_const d
      rw [Measure.map_apply hsub measurableSet_Ico, preimage_sub_Ico]
    refine (measure_Ico_le_ratio_mul hS hd hpos hab hbt).trans ?_
    rw [← hmap, ← setLIntegral_const, withDensity_apply _ measurableSet_Ico]
    refine setLIntegral_mono' measurableSet_Ico fun x hx => ENNReal.ofReal_le_ofReal ?_
    exact ratio_monotoneOn hS hd hpos (show a ∈ Iic t from hab.trans hbt)
      (hx.2.le.trans hbt) hx.1
  · simp [Ico_eq_empty_of_le (le_of_not_ge hab)]

/-- For a finite measure with log-concave survival, shift left by `d > 0` and
weight by the survival ratio. This dominates the original measure on `[0,t)`
provided the survival at `t + d` is positive. -/
theorem restrict_le_withDensity (hS : LogConcave (survival μ)) (hd : 0 < d)
    (hpos : 0 < survival μ (t + d)) :
    μ.restrict (Ico 0 t) ≤
      ((μ.map (fun y => y - d)).withDensity
        (fun x => ENNReal.ofReal (ratio μ d x))).restrict (Ico 0 t) := by
  let ν := μ.map (fun y => y - d)
  let R := fun x => ENNReal.ofReal (ratio μ d x)
  -- Only the restriction needs to be finite. There the ratio is bounded by R t.
  have hfin : IsFiniteMeasure ((ν.withDensity R).restrict (Ico 0 t)) := by
    constructor
    rw [Measure.restrict_apply_univ, withDensity_apply _ measurableSet_Ico]
    refine lt_of_le_of_lt ?_ (setLIntegral_const_lt_top (μ := ν) (Ico 0 t)
      (c := R t) ENNReal.ofReal_ne_top)
    refine setLIntegral_mono' measurableSet_Ico fun x hx => ENNReal.ofReal_le_ofReal ?_
    exact ratio_monotoneOn hS hd hpos hx.2.le le_rfl hx.2.le
  apply measure_le_of_Ico
  intro a b _
  rw [Measure.restrict_apply measurableSet_Ico, Measure.restrict_apply measurableSet_Ico,
    Ico_inter_Ico]
  exact measure_Ico_le_withDensity hS hd hpos inf_le_right

/-! ### Translation of nonnegative integrals -/

/-- Under log-concavity and positivity at the shifted cutoff, a pointwise
survival-weighted comparison transfers to integrals for any nonnegative
extended-real functions with a Borel majorant `g`. -/
theorem lintegral_Ico_le_translate (hS : LogConcave (survival μ)) (hd : 0 < d)
    (hpos : 0 < survival μ (t + d)) {f g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (hfg : ∀ x ∈ Ico 0 t, f x * ENNReal.ofReal (survival μ x) ≤
      g (x + d) * ENNReal.ofReal (survival μ (x + d))) :
    ∫⁻ x in Ico 0 t, f x ∂μ ≤ ∫⁻ y in Ico d (t + d), g y ∂μ := by
  let ν := μ.map (fun y => y - d)
  have hsub : Measurable (fun y : ℝ => y - d) := measurable_id.sub_const d
  have hg' : Measurable (fun x => g (x + d)) := hg.comp (measurable_id.add_const d)
  refine (lintegral_mono' (restrict_le_withDensity hS hd hpos) (le_refl f)).trans ?_
  rw [restrict_withDensity measurableSet_Ico]
  refine (lintegral_withDensity_le_lintegral_mul _ (measurable_density μ d) f).trans ?_
  calc
    _ ≤ ∫⁻ x in Ico 0 t, g (x + d) ∂ν := by
      refine setLIntegral_mono' measurableSet_Ico fun x hx => ?_
      have hxpos := survival_shift_pos hpos hx.2.le
      have hr : 0 ≤ ratio μ d x := div_nonneg measureReal_nonneg hxpos.le
      have he : ENNReal.ofReal (ratio μ d x) * ENNReal.ofReal (survival μ (x + d)) =
          ENNReal.ofReal (survival μ x) := by
        rw [← ENNReal.ofReal_mul hr, ratio, div_mul_cancel₀ _ hxpos.ne']
      apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hxpos).ne'
        ENNReal.ofReal_ne_top).mp
      rw [Pi.mul_apply, mul_comm _ (f x), mul_assoc, he]
      exact hfg x hx
    _ = ∫⁻ y in Ico d (t + d), g y ∂μ := by
      unfold ν
      rw [setLIntegral_map measurableSet_Ico hg' hsub, preimage_sub_Ico, zero_add]
      simp only [sub_add_cancel]

/-- A real survival-weighted bound gives a comparison of nonnegative integrals
without requiring either integral to be finite. -/
theorem lintegral_ofReal_Ico_le_translate (hS : LogConcave (survival μ)) (hd : 0 < d)
    (hpos : 0 < survival μ (t + d)) {f g : ℝ → ℝ} (hg : Measurable g)
    (hfg : ∀ x ∈ Ico 0 t, f x * survival μ x ≤ g (x + d) * survival μ (x + d)) :
    ∫⁻ x in Ico 0 t, ENNReal.ofReal (f x) ∂μ ≤
      ∫⁻ y in Ico d (t + d), ENNReal.ofReal (g y) ∂μ := by
  refine lintegral_Ico_le_translate hS hd hpos hg.ennreal_ofReal fun x hx => ?_
  have h₀ : ∀ u, 0 ≤ survival μ u := fun _ => measureReal_nonneg
  rw [← ENNReal.ofReal_mul' (h₀ x), ← ENNReal.ofReal_mul' (h₀ (x + d))]
  exact ENNReal.ofReal_le_ofReal (hfg x hx)

/-- For nonnegative Borel functions under the survival-weighted bound,
integrability on the shifted interval implies integrability on the lower tail. -/
theorem integrableOn_Ico_of_translate (hS : LogConcave (survival μ)) (hd : 0 < d)
    (hpos : 0 < survival μ (t + d)) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ x ∈ Ico 0 t, 0 ≤ f x) (hg₀ : ∀ y ∈ Ico d (t + d), 0 ≤ g y)
    (hgi : IntegrableOn g (Ico d (t + d)) μ)
    (hfg : ∀ x ∈ Ico 0 t, f x * survival μ x ≤ g (x + d) * survival μ (x + d)) :
    IntegrableOn f (Ico 0 t) μ := by
  have hfa : 0 ≤ᵐ[μ.restrict (Ico 0 t)] f :=
    (ae_restrict_mem measurableSet_Ico).mono hf₀
  have hga : 0 ≤ᵐ[μ.restrict (Ico d (t + d))] g :=
    (ae_restrict_mem measurableSet_Ico).mono hg₀
  refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hfa).mpr ?_⟩
  exact (lintegral_ofReal_Ico_le_translate hS hd hpos hg hfg).trans_lt
    ((hasFiniteIntegral_iff_ofReal hga).mp hgi.2)

/-- For log-concave survival positive at the shifted cutoff, compare nonnegative
Borel integrands by their survival weights. Only the shifted integral needs
an integrability hypothesis. -/
theorem integral_Ico_le_translate (hS : LogConcave (survival μ)) (hd : 0 < d)
    (hpos : 0 < survival μ (t + d)) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ x ∈ Ico 0 t, 0 ≤ f x) (hg₀ : ∀ y ∈ Ico d (t + d), 0 ≤ g y)
    (hgi : IntegrableOn g (Ico d (t + d)) μ)
    (hfg : ∀ x ∈ Ico 0 t, f x * survival μ x ≤ g (x + d) * survival μ (x + d)) :
    ∫ x in Ico 0 t, f x ∂μ ≤ ∫ y in Ico d (t + d), g y ∂μ := by
  have hfi := integrableOn_Ico_of_translate hS hd hpos hf hg hf₀ hg₀ hgi hfg
  apply (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Ico hg₀)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hfi ((ae_restrict_mem measurableSet_Ico).mono hf₀),
    ofReal_integral_eq_lintegral_ofReal hgi ((ae_restrict_mem measurableSet_Ico).mono hg₀)]
  exact lintegral_ofReal_Ico_le_translate hS hd hpos hg hfg

end BlockMax.Translate
