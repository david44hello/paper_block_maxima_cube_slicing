-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.PairLaw
public import BlockMax.Symbols
public import BlockMax.Potential

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace BlockMax.MidReference
open PairLaw Symbols

variable {k : ℕ} {m : Fin k → ℕ}

def envelope (m : Fin k → ℕ) (R : ℝ) : Set (Point m) :=
  Icc (fun _ => -R) (fun _ => R)

def aux (m : Fin k → ℕ) : Measure (Point m) := volume.restrict (Icc 0 1)

def ref (m : Fin k → ℕ) (R : ℝ) : Measure (Trial m) :=
  ((pairs (envelope m R)).map PairLaw.join).prod (aux m)

def hit (P : Set (Radii k)) (m : Fin k → ℕ) : Set (Trial m) :=
  {x | x.1.1 ∈ body P m ∧ x.1.2 ∈ body P m}

def data (t : Coord m) (x : Trial m) : (ℝ × ℝ) × ℝ :=
  ((x.1.1 t,x.1.2 t),x.2 t)

def read (t : Coord m) (x : Trial m) : ℝ × ℝ :=
  (mid x.1 t,x.2 t)

@[instance_reducible] def block (t : Coord m) : MeasurableSpace (Trial m) :=
  MeasurableSpace.comap (data t) inferInstance

@[instance_reducible] def rest (t : Coord m) : MeasurableSpace (Trial m) :=
  ⨆ s, ⨆ (_ : s ≠ t), block s

@[instance_reducible] def seen (t : Coord m) : MeasurableSpace (Trial m) :=
  MeasurableSpace.comap (read t) inferInstance

@[instance_reducible] def complete (m : Fin k → ℕ) : MeasurableSpace (Trial m) :=
  ⨆ t : Coord m, seen t

def allowed (P : Set (Radii k)) (R : ℝ) : Prop := ∀ r ∈ P, ∀ i, r i ≤ R

end BlockMax.MidReference
