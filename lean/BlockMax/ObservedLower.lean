-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.SliceLower
public import BlockMax.PivotCost
public import BlockMax.EntropyComplete

@[expose] public section
noncomputable section

open MeasureTheory Matrix Filter
namespace BlockMax.SliceMoment
open PairLaw JointBudget FixedRate ReadBlock EntropyTest

/-- The residual and width penalty refer to one common measurable linear
test of the half-difference given the midpoint. -/
def ShiftEstimate : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∀ P : Set (Radii k), Admissible P → AtOne P →
      ∃ B : Observer k d, Measurable B ∧
        Integrable (residual d B) (pairs (body P (equal k d))) ∧
        Integrable (costWidth P B) (pairs (body P (equal k d))) ∧
        (∫ p, residual d B p ∂pairs (body P (equal k d))) +
          (∫ p, costWidth P B p ∂pairs (body P (equal k d))) ≤ C

/-- The lower pivot approximation from the single shift estimation step.
The entropy argument and the determinant comparison are unconditional. -/
theorem lower_of_shift (h : ShiftEstimate) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ P : Set (Radii k), Admissible P → AtOne P →
      signal P d - C ≤ pivotMean (body P (equal k d)) + (Fintype.card (Coord (equal k d)):ℝ) := by
  obtain ⟨C,hC,he⟩ := estimator_bound k
  obtain ⟨A,hA,ha⟩ := fixed_entropy_upper k
  obtain ⟨D,hD,hd⟩ := PivotCost.uniform k hk
  obtain ⟨E,hE,hb⟩ := h k hk
  have hw : 0 ≤ waste k := by unfold waste EntropyTest.budget; positivity
  have hc : 0 ≤ constant k := by unfold constant; positivity
  refine ⟨D+2*k+C/4+2*E+A+2*(constant k+waste k),by positivity,?_⟩
  filter_upwards [he,ha,hd,hb,eventually_rate] with d ht hu hl hs hr
  intro P hP h1
  have hdim : 0 < d := by have := hr.1; omega
  obtain ⟨hi,he'⟩ := ht P hP h1
  obtain ⟨B,hB,hR,hW,hpen⟩ := hs P hP h1
  obtain ⟨ho,hp⟩ := lower_integrated hP hdim hB hW
  let M := observation P B
  have hgram (x) : (M x-1).PosSemidef := slice_gram (hP.body_compact _) x (B x)
  have hm : Measurable M := measurable_updated (hP.body_compact _).measurableSet hB
  have hJ := JointBudget.lower hk hP h1 (show 2 ≤ d by omega) hr.2.1
    (fun x => pos_of_gram (hgram x)) hgram hm (measurable_detector d) hi hR ho (hu P hP h1)
  have hnn : 0 ≤ ∫ p, costWidth P B p ∂pairs (body P (equal k d)) :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold M at hJ
  linarith only [hJ,hl P hP h1,he',hp,hpen,hnn]

end BlockMax.SliceMoment
