-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.SmallBudget
public import BlockMax.WidthSeparation

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
namespace BlockMax
open PivotGain CentralWidth PrefixLaw FaceDensity PairLaw

/-- At bounded spectral signal the loss on the central event dominates
the full width cost once the common block size is sufficiently large. -/
theorem bounded_covariance : SmallCovariance := by
  intro k hk R hR
  obtain ⟨J,hJ,hcent⟩ := central_event k hk R hR
  obtain ⟨B,hB,hcmp⟩ := compare_eventually k hJ
  obtain ⟨D,hD⟩ := pay k hk
  refine ⟨(1/2:ℝ)^k * B/32,D,by positivity,?_⟩
  filter_upwards [hcent,hcmp,hD,eventually_ge_atTop 4] with d hc he hp hd
  intro P hP h1 hsig
  have hm : ∀ j, 0 < equal k d j := fun _ => show 0 < d by omega
  obtain ⟨j,hj⟩ := max_var hk P d
  obtain ⟨hS,ht⟩ := hc P hP h1 hsig
  have hu := ht j
  rw [← hj] at hu
  have hl : 0 ≤ B * Real.log d := mul_nonneg hB.le (Real.log_natCast_nonneg d)
  have hf := from_labels hP hd j
    (mul_nonneg (div_nonneg hl (by norm_num : (0:ℝ) ≤ 16)) (Admissible.widthVar_nonneg P (equal k d) j))
    (by
      intro A hA i hi
      let a : Coord (equal k d) := ⟨j,i⟩
      refine WidthSeparation.widthVar_le_integral hP hm j (measurableSet_good hP)
        hS hu hl (riskAt_meas hP A a) (riskAt_mem hP hA a) ?_
      intro r hr r' hr' s hs
      exact he P hP A hA a hi r r' s hr hr' hs)
  rw [hj] at hf
  linarith only [hf,hp P hP h1]

/-- Theorem 4.1. Both separate asymptotic estimates and both exact signs,
uniform over admissible normalized regions at fixed block count. -/
theorem midpoint_comparisons : MidpointClaim := midpoint_from_small bounded_covariance

end BlockMax
