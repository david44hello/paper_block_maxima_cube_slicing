-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.UpperPenalty

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
namespace BlockMax.UpperMatrix
open PairLaw FixedRate ReadBlock LeaveOne
variable {k d : ℕ} {P : Set (Radii k)}
local notation "dim" => equal k d
local notation "ν" => pairs (body P (equal k d))

def widths (k d : ℕ) (s : Point (equal k d)) : Point (equal k d) :=
  fun a => weight a.2 (read a.1 s)

lemma measurable_widths (k d : ℕ) : Measurable (widths k d) :=
  Measurable.of_eval fun a => (measurable_weight a.2).comp (measurable_read a.1)

private lemma scale_back {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {u t C : ℝ} (ht : 0 < t)
    (hi : Integrable (fun p => t*f p + u) μ)
    (hu : (∫ p, t*f p + u ∂μ) ≤ C + u) :
    Integrable f μ ∧ t * (∫ p, f p ∂μ) ≤ C := by
  have hf : Integrable (fun p => t*f p) μ := by
    have h : Integrable (fun p => t*f p + u - u) μ := hi.sub (integrable_const _)
    simpa only [add_sub_cancel_right] using h
  have he : Integrable f μ := by
    simpa only [inv_mul_cancel_left₀ ht.ne'] using hf.const_mul t⁻¹
  rw [integral_add hf (integrable_const _),integral_const_mul,integral_const,probReal_univ,
    one_smul] at hu
  exact ⟨he,le_of_add_le_add_right hu⟩

lemma sum_cost (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d) {C : ℝ}
    (h : ∀ a, (d:ℝ) * (∫ p, losses P d (widths k d) a p ∂ν) ≤
      C + d * (2 * (meanWidth P dim a.1 - 1))) :
    (∑ a, ∫ p, losses P d (widths k d) a p ∂ν) ≤ k*C + 2*k := by
  have hd' : 0 < d := by omega
  have hd0 : 0 < (d:ℝ) := by positivity
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ j : Fin k, (C + d*(2*(meanWidth P dim j-1))) := by
      apply Finset.sum_le_sum
      intro j _
      apply le_of_mul_le_mul_left _ hd0
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun i _ => h ⟨j,i⟩).trans ?_
      change (∑ _ : Fin d, (C + d * (2*(meanWidth P dim j-1)))) ≤ _
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,← Finset.mul_sum,← Finset.mul_sum]
      have hs := (le_div_iff₀ hd0).mp (FixedMoments.sum_meanWidth_sub_one_le hP h1 hd')
      linarith only [hs]

theorem pivot_upper (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ d : ℕ in atTop, ∀ P : Set (Radii k), Admissible P → AtOne P →
      pivotMean (body P (equal k d)) + (Fintype.card (Coord (equal k d)):ℝ) ≤ signal P d + D := by
  obtain ⟨C,hC,he⟩ := LeaveOne.bounds k
  let B := (2*C+48) * ReadBlock.budget k
  have hab := budget_pos k
  have hb : 0 < B := by unfold B; positivity
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨1 + k * Real.log 2 + 6 * (k + 2*(k:ℝ)^3) + (k*B+2*k),by positivity,?_⟩
  filter_upwards [he,eventually_rate] with d h ht
  intro P hP h1
  have hd : 2 ≤ d := by have := ht.1; omega
  have hd' : 0 < d := by omega
  let _ := hP.uniform_probability (m := (equal k d)) (fun _ => hd')
  let _ : IsProbabilityMeasure (pairs (body P (equal k d))) := by unfold pairs; infer_instance
  have hu (a : Coord (equal k d)) :
      Integrable (losses P d (widths k d) a) (pairs (body P (equal k d))) ∧
      (d:ℝ) * (∫ p, losses P d (widths k d) a p ∂(pairs (body P (equal k d)))) ≤ B + d * (2*(meanWidth P (equal k d) a.1 - 1)) := by
    obtain ⟨hi,hb'⟩ := pair_average hP h1 hd a.1 (measurable_shifted (d := d) a.2)
      (shifted_nonneg _) (by positivity : (0:ℝ) ≤ 2*C+48) d ((d:ℝ)^2)
      (by
        intro b c hb hb' hc hc'
        obtain ⟨h₂,h₃⟩ := h b c hb hb' hc hc' a.2
        obtain ⟨hI,hQ⟩ := bound_law ht.2.1 hb hc (C := C) a.2 h₂ h₃
        obtain ⟨hX,hY⟩ := cube_penalty hb hc a.2 hI
        exact ⟨hX,hY.trans hQ⟩)
    exact scale_back (u := (d:ℝ)^2) (by positivity) hi hb'
  have h₁ := average_pivot hP h1 hd' ht.2.1 (measurable_widths k d)
    (fun s a => LeaveOne.weight_pos _ _) (fun a => (hu a).1)
  have h₂ := sum_cost hP h1 hd (C := B) (fun a => (hu a).2)
  linarith only [h₁,h₂]

end BlockMax.UpperMatrix

namespace BlockMax

/-- At fixed block count the mean log determinant of the pivot differs
from the spectral signal minus the dimension by a bounded amount. -/
theorem pivot_approximation : PivotApprox := by
  intro k hk
  obtain ⟨A,hA,hl⟩ := ShiftEstimate.pivot_lower k hk
  obtain ⟨B,hB,hu⟩ := UpperMatrix.pivot_upper k
  refine ⟨A+B,add_pos hA hB,?_⟩
  filter_upwards [hl,hu] with d ha hb
  intro P hP h1
  rw [abs_le]
  constructor <;> linarith only [ha P hP h1,hb P hP h1,hA,hB]

/-- Corollary 4.2, including both separate midpoint estimates and the sum. -/
theorem polytope_asymptotics : PolytopeClaim :=
  polytope_from_covariance pivot_approximation

/-- At this point only the strict covariance sign at bounded signal
requires a further estimate in Theorem 4.1. -/
theorem midpoint_from_small (hc : SmallCovariance) : MidpointClaim :=
  midpoint_from_covariance pivot_approximation hc

end BlockMax
