-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Projected
public import BlockMax.TailProof

@[expose] public section
noncomputable section
open Filter
namespace BlockMax

/-- The conditional variance inequality for the actual posterior at every scheduled
batch, with threshold two. -/
theorem filtered_variance : FilteredVariance := by
  refine ⟨2,?_⟩
  intro k _ P hP m _ hm
  exact Projected.projectedBL_prefixes hP hm

/-- Theorem 2.1 assuming only the entropy budget for the exponential experiment. -/
theorem direct_of_budget (hb : ExponentialBudget) : DirectClaim :=
  direct_from_information filtered_variance hb

end BlockMax
