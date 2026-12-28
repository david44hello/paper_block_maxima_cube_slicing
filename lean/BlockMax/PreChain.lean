-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.SymbolBudget
public import BlockMax.MidLocal

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace BlockMax.MidReference
open Budget Symbols PairLaw
variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)}

/-- Reduction of the information chain to the scalar sampling law and floors.
The reference body and the local calibration are discharged within the proof. -/
theorem chain_of_forecast (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (hz : ∀ t : Coord m, ∀ j < scales (m t.1)+1, prob P t j =ᵐ[base P m]
      (base P m)⟦{x | symbol P t x = j} | rest t⟧)
    (hpos : ∀ t : Coord m, ∃ δ : ℝ, 0 < δ ∧ ∀ j < scales (m t.1)+1,
      ∀ᵐ x ∂base P m, δ ≤ prob P t j x) : Symbols.Chain P m := by
  obtain ⟨R,hR,hr⟩ := exists_allowed hP
  let _ := MidBoxLaw.ref_probability m hR
  have hc := (MidBoxLaw.ref_restrict_hit hP hm hR hr).1
  exact symbol_chain hP hm hR hr (MidLocal.cond_hit_rest hP hm hR hr hc)
    (MidLocal.cond_hit_rest_seen hP hR hr hc) hz hpos

end BlockMax.MidReference
