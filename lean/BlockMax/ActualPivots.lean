-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Pivots
public import BlockMax.ScalarMean
public import BlockMax.TailProof

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace BlockMax
open PairLaw Symbols

theorem actual_pivots {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}
    (hP : Admissible P) (hm : ∀ i, 0 < m i) : Pivots P m := by
  have hf (t : Coord m) : Integrable (logLength P t) (pairs (body P m)) ∧
      (∫ p, logLength P t p ∂pairs (body P m)) = avgLogLength P m t.1 := by
    rcases t with ⟨i,c⟩
    exact ScalarMean.logLength_mean hP hm i c
  have h := pivot_pairs hP hm (fun t => (hf t).1)
  simp_rw [fun t => (hf t).2] at h
  rw [Fintype.sum_sigma] at h
  simpa only [Pivots,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h

/-- The mean of the conditional log determinant dominates the sum of expected
log squared half-lengths for all positive block sizes. -/
theorem covariance_pivots : PivotEstimate :=
  ⟨1,fun _ _ _ hP _ hm => actual_pivots hP hm⟩

theorem extra_of_symbols (hb : SymbolBudget) (hg : SymbolGain) : ExtraClaim :=
  extra_from_information covariance_pivots hb hg

end BlockMax
