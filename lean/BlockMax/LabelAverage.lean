-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.FaceComparison

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Classical ENNReal
namespace BlockMax.PivotGain
open FaceDensity PrefixLaw PairLaw
variable {k d : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}
local notation "ρ" => radiiLaw P m
local notation "λ₀" => labelsLaw m

def freePrice (a : Coord m) (B : ℝ) (A : Labels m) :=
  if label A.1 a = none ∧ label A.2 a = none then B else 0

lemma freePrice_nn (a : Coord m) {B : ℝ} (hB : 0 ≤ B) (A : Labels m) :
    0 ≤ freePrice a B A := by unfold freePrice; split <;> simp [hB]

lemma freePrice_int (hm : ∀ i, 0 < m i) (a : Coord m) (B : ℝ) :
    Integrable (freePrice a B) (Measure.restrict λ₀ {A | distinct A}) := by
  let _ := labels_probability hm
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable |B|
  exact ae_of_all _ fun A => by unfold freePrice; split <;> simp

lemma mean_le_lintegral {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases h : Integrable f μ
  · exact EntropyTest.compare h (ae_of_all _ fun _ => le_rfl)
  · simp [integral_undef h]

lemma label_transfer (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (a : Coord m) {B : ℝ} (hB : 0 ≤ B)
    (he : ∀ A : Labels m, distinct A → label A.1 a = none ∧ label A.2 a = none →
      B ≤ ∫ r, ∫ s, riskAt P A a r s ∂ρ ∂ρ) :
    (∫ A in {A | distinct A}, freePrice a B A ∂λ₀) ≤
      ∫ p, error P a p ∂pairs (body P m) := by
  let _ := radii_probability hP hm
  let _ := labels_probability hm
  have hl := lintegral_distinct_le hP hm (term_meas hP a).ennreal_ofReal
  have hn : 0 ≤ᵐ[pairs (body P m)] error P a := ae_of_all _ fun _ => risk_nn _ _
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hn)).mp
  rw [ofReal_integral_eq_lintegral_ofReal (freePrice_int hm a B) (ae_of_all _ (freePrice_nn a hB)),
    ofReal_integral_eq_lintegral_ofReal (int_error hP hm a) hn]
  refine le_trans ?_ hl
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet {A : Labels m | distinct A}
    from (Set.to_countable _).measurableSet)] with A hA
  dsimp only [freePrice]
  split
  · rename_i hi
    refine (ENNReal.ofReal_le_ofReal (he A hA hi)).trans (mean_le_lintegral.trans ?_)
    apply lintegral_mono_ae
    filter_upwards [radii_pos_ae P hm] with r hr
    refine mean_le_lintegral.trans ?_
    apply lintegral_mono_ae
    filter_upwards [radii_pos_ae P hm] with s hs
    unfold riskAt
    refine mean_le_lintegral.trans ?_
    apply lintegral_mono
    intro x
    exact (ENNReal.ofReal_mul (dens_nonneg A hr hs x)).le
  · simp

lemma free_sum {B : ℝ} (hB : 0 ≤ B) (j : Fin k) (A : Labels m) :
    ((m j:ℝ) - 2)*B ≤ ∑ i : Fin (m j), freePrice ⟨j,i⟩ B A := by
  have he (i : Fin (m j)) :
      B - (if i = (A.1 j).1 then B else 0) - (if i = (A.2 j).1 then B else 0) ≤
        freePrice ⟨j,i⟩ B A := by
    by_cases h : i = (A.1 j).1 <;> by_cases h' : i = (A.2 j).1 <;>
      simp [freePrice,label,h,h'] <;> split <;> linarith
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) fun i _ => he i)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Fintype.sum_ite_eq',Fintype.sum_ite_eq']
  linarith


lemma block_gain (hP : Admissible P) (hm : ∀ i, 0 < m i) (j : Fin k)
    {B : ℝ} (hB : 0 ≤ B)
    (he : ∀ A : Labels m, distinct A → ∀ i : Fin (m j),
      label A.1 ⟨j,i⟩ = none ∧ label A.2 ⟨j,i⟩ = none →
      B ≤ ∫ r, ∫ s, riskAt P A ⟨j,i⟩ r s ∂ρ ∂ρ) :
    (∏ i, (1 - 1 / (m i:ℝ))) * (((m j:ℝ) - 2)*B) ≤
      (∑ a, ∫ p, error P a p ∂pairs (body P m)) := by
  let _ := labels_probability hm
  let S := {A : Labels m | distinct A}
  have hi (i : Fin (m j)) (_ : i ∈ Finset.univ) := freePrice_int hm (⟨j,i⟩ : Coord m) B
  rw [Fintype.sum_sigma]
  refine le_trans ?_ (Finset.single_le_sum
    (fun i _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => risk_nn _ _)
    (Finset.mem_univ j))
  refine le_trans ?_ (Finset.sum_le_sum fun i _ =>
    label_transfer hP hm (⟨j,i⟩ : Coord m) hB (fun A hA => he A hA i))
  rw [← integral_finsetSum _ hi, ← labelsLaw_real_distinct hm,← smul_eq_mul,← setIntegral_const]
  exact integral_mono (integrable_const _) (integrable_finsetSum _ hi) (free_sum hB j)

theorem from_labels (hP : Admissible P) (hd : 4 ≤ d) (j : Fin k)
    {B : ℝ} (hB : 0 ≤ B)
    (he : ∀ A : Labels (equal k d), distinct A → ∀ i : Fin (equal k d j),
      label A.1 ⟨j,i⟩ = none ∧ label A.2 ⟨j,i⟩ = none →
      B ≤ ∫ r, ∫ s, riskAt P A ⟨j,i⟩ r s ∂radiiLaw P (equal k d) ∂radiiLaw P (equal k d)) :
    (1/2:ℝ)^k * (((d:ℝ)/2)*B) ≤ ∑ a, ∫ p, error P a p ∂pairs (body P (equal k d)) := by
  have hm : ∀ i, 0 < equal k d i := fun _ => show 0 < d by omega
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  refine le_trans ?_ (block_gain hP hm j hB he)
  have hf : (1/2:ℝ) ≤ 1 - 1/(d:ℝ) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) hd'
    linarith
  change _ ≤ (∏ _ : Fin k, (1 - 1 / (d:ℝ))) * (((d:ℝ) - 2)*B)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hf _)
    (mul_le_mul_of_nonneg_right (by linarith) hB) (by positivity) (pow_nonneg (by linarith) _)

end BlockMax.PivotGain
