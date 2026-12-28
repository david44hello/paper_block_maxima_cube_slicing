-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.PreChain
public import BlockMax.GivenRest
public import BlockMax.ActualPivots

@[expose] public section
noncomputable section
namespace BlockMax

/-- The information in the interleaved finite symbols is at most the surplus
entropy of the midpoint, for all positive block sizes. -/
theorem symbol_budget : SymbolBudget := by
  refine ⟨1,?_⟩
  intro k hk P hP m hm
  exact MidReference.chain_of_forecast hP hm
    (fun t j _ => (GivenRest.condProb_symbol hP hm t j).symm)
    (GivenRest.exists_prob_lower hP hm)

/-- Theorem 5.1 given the gain in one additional coordinate. -/
theorem extra_from_gain (hg : SymbolGain) : ExtraClaim :=
  extra_of_symbols symbol_budget hg

end BlockMax
