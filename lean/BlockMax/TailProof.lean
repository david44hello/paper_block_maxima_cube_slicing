-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Tail
public import BlockMax.Monotone
public import BlockMax.Reductions

@[expose] public section
noncomputable section
open Filter
namespace BlockMax

/-- The weighted upper and lower tails of normalized widths, including the logarithmic
cost, are exponentially small relative to the width variance at large block sizes. -/
theorem weighted_tail : TailEstimate := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Monotone.eventually_dimension 10)
  refine ⟨8192 + 1536 * (1 + 2048 * 8), min (1/32) (1/(32*Real.sqrt 8)),
    by positivity,by positivity,max 512 N,?_⟩
  intro k hk P hP m hm i
  have h512 (j) : 512 ≤ m j := (le_max_left _ _).trans (hm j)
  refine tail_of_rising hP h512 i ?_
  have he := Monotone.projection_pos_monotoneOn hP (m := m)
    (fun j => le_trans (by decide : 4 ≤ 512) (h512 j)) i
    (hN _ ((le_max_right _ _).trans (hm i))).2
  rw [show (-1 / 3:ℝ) = -(1/3) by ring] at he
  exact he

theorem log_cost : LogEstimate := log_of_weighted weighted_tail

/-- Theorem 2.1, conditional on the projected posterior-variance and information estimates. -/
theorem direct_from_information (hf : FilteredVariance) (hb : ExponentialBudget) :
    DirectClaim := direct weighted_tail hf hb

/-- Theorem 5.1, conditional on the scalar covariance pivots, the symbol chain rule bound
and the coordinate information gain. -/
theorem extra_from_information (hp : PivotEstimate) (hb : SymbolBudget)
    (hg : SymbolGain) : ExtraClaim := extra weighted_tail hp hb hg

end BlockMax
