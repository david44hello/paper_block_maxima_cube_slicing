-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.FaceEntropy
public import BlockMax.FaceProbability
public import BlockMax.EntropyTest

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal
namespace BlockMax.EntropyTest
open FaceDensity PrefixLaw
variable {k d : ℕ} {P : Set (Radii k)}
local notation "m" => equal k d
local notation "ρ" => radiiLaw P (equal k d)

def budget (k : ℕ) := (k:ℝ) + 4*2^k

def bonus (d : ℕ) (L : ℝ) (r : Radii k) :=
  L/2 + ((k:ℝ)*d/4-k/2) + (d:ℝ)/2 * ∑ i, Real.log (r i)

/-- The contribution from the ordinary midpoint entropies depends on
the sum of the log radii. Treating the terms separately would lose uniformity. -/
theorem bonus_mean (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d) (L : ℝ) :
    Integrable (bonus (k := k) d L) ρ ∧
    (L + (k:ℝ)*d/2 - budget k)/2 ≤ ∫ r, bonus d L r ∂ρ := by
  have hm : ∀ i, 0 < m i := fun _ => show 0 < d by omega
  let _ := radii_probability hP hm
  let μ := uniform (body P m)
  let _ := hP.uniform_probability hm
  have hi (i : Fin k) (_ : i ∈ Finset.univ) : Integrable (fun r => Real.log (r i)) ρ := by
    rw [radiiLaw,integrable_map_measure (measurable_pi_apply i).log.aestronglyMeasurable
      continuous_radius.measurable.aemeasurable]
    exact LogWidth.integrable_log_radius hP hm i
  have hj : Integrable (fun r => ∑ i, Real.log (r i)) ρ := integrable_finsetSum _ hi
  refine ⟨(integrable_const _).add (hj.const_mul _),?_⟩
  have he (i) : (∫ r, Real.log (r i) ∂ρ) = ∫ x, Real.log (radius x i) ∂μ :=
    integral_map continuous_radius.measurable.aemeasurable
      (show AEStronglyMeasurable (fun r => Real.log (r i)) ρ from
        (measurable_pi_apply i).log.aestronglyMeasurable)
  unfold bonus budget
  rw [integral_add (integrable_const _) (hj.const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul,integral_finsetSum _ hi]
  simp_rw [he]
  have hv := Normalizer.sum_mean_log_radius_lower hP h1 hd
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hr : -(4*2^k:ℝ) ≤ d * (-(2*2^k:ℝ)/((d:ℝ)-1)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by linarith : (0:ℝ)<d-1)]
    linarith only [mul_le_mul_of_nonneg_right hd' (by positivity : (0:ℝ) ≤ 2^k)]
  unfold μ
  linarith only [hr,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) d)]

lemma base_sum (r s : Radii k) (d : ℕ) (L : ℝ) :
    L + baseEntropy (equal k d) r s = bonus d L r + bonus d L s := by
  have he (i : Fin k) : (d:ℝ)*((1+Real.log (r i)+Real.log (s i))/2) - 1 =
      (d/2 - 1) + (d:ℝ)/2*Real.log (r i) + (d:ℝ)/2*Real.log (s i) := by ring
  simp only [baseEntropy,bonus,equal,he,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

lemma integrated_base (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d) (L : ℝ) :
    ENNReal.ofReal (L + (k:ℝ)*d/2 - budget k) ≤
      ∫⁻ r, ∫⁻ s, ENNReal.ofReal (L + baseEntropy m r s) ∂ρ ∂ρ := by
  have hm : ∀ i, 0 < m i := fun _ => show 0 < d by omega
  let _ := radii_probability hP hm
  obtain ⟨hi,hb⟩ := bonus_mean hP h1 hd L
  let f := bonus (k := k) d L
  have hh : Integrable (fun r => f r + (∫ s, f s ∂ρ)) ρ := hi.add (integrable_const _)
  have he : L + (k:ℝ)*d/2 - budget k ≤ ∫ r, f r + (∫ s,f s ∂ρ) ∂ρ := by
    rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]
    unfold f
    linarith only [hb]
  refine (ENNReal.ofReal_le_ofReal he).trans (compare hh ?_)
  filter_upwards with r
  have hj : Integrable (fun s => f r + f s) ρ := (integrable_const _).add hi
  rw [show f r + (∫ s, f s ∂ρ) = ∫ s, f r + f s ∂ρ by
    rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]]
  exact compare hj (ae_of_all _ fun s => le_of_eq (congrArg ENNReal.ofReal
    (base_sum r s d L).symm))

end BlockMax.EntropyTest
