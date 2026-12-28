-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.RealBatch
public import BlockMax.CubeGap

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory BlockMax.Exponential
namespace BlockMax.Reference
variable {k : ℕ} {m : Fin k → ℕ}

def box (a : Radii k) := Set.Icc (0 : Radii k) a

def ref (a : Radii k) (m : Fin k → ℕ) : Measure (Experiment m) :=
  law (box a) m

def hit (P : Set (Radii k)) (m : Fin k → ℕ) : Set (Experiment m) :=
  Prod.fst ⁻¹' body P m

def data (i : Fin k) (x : Experiment m) :
    (Fin (m i) → ℝ) × ((Fin (batches m) × Fin (size (m i))) → ℝ) :=
  (fun j => x.1 ⟨i,j⟩, fun p => x.2 ⟨i,p⟩)

@[instance_reducible] def block (m : Fin k → ℕ) (i : Fin k) :
    MeasurableSpace (Experiment m) := MeasurableSpace.comap (data i) inferInstance

@[instance_reducible] def rest (m : Fin k → ℕ) (i : Fin k) :
    MeasurableSpace (Experiment m) := ⨆ j, ⨆ (_ : j ≠ i), block m j

end BlockMax.Reference
