-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Scalar
public import BlockMax.Normalization

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace BlockMax.Symbols
variable {k : ℕ} {m : Fin k → ℕ}

def scales (d : ℕ) := Nat.log 2 d / 8

def mesh (j : ℕ) : ℝ := ((2:ℝ) ^ (j+3))⁻¹

/-- Compactly supported nonnegative C² bump on the interval from one to two. -/
def bump (x : ℝ) := (max 0 ((x-1)*(2-x)))^3

def positiveMass (j : ℕ) (x : ℝ) : ℝ :=
  ((mesh j)^2 + bump ((1-x) / mesh j)) / 4

def symbolMass (d j : ℕ) (x : ℝ) : ℝ :=
  if j = 0 then 1 - ∑ l ∈ Finset.range (scales d), positiveMass (l+1) x
  else if j ≤ scales d then positiveMass j x else 0

def cumulative (x : ℝ) (j : ℕ) : ℝ :=
  ∑ l ∈ Finset.range j, positiveMass (l+1) x

/-- Inverse sampling with a uniform auxiliary variable. The unused interval gives zero. -/
def observe (d : ℕ) (x t : ℝ) : ℕ := by
  classical
  exact ∑ j ∈ Finset.range (scales d),
    if t ∈ Set.Ico (cumulative x j) (cumulative x (j+1)) then j+1 else 0

abbrev Trial (m : Fin k → ℕ) := (Point m × Point m) × Point m

def base (P : Set (Radii k)) (m : Fin k → ℕ) : Measure (Trial m) :=
  let μ := uniform (body P m)
  (μ.prod μ).prod (volume.restrict (Set.Icc 0 1))

def time (d a : ℕ) : ℝ := (scales d : ℝ) * ((a:ℝ)+1) / d

def precedes (s t : Coord m) : Prop :=
  time (m s.1) s.2 < time (m t.1) t.2 ∨
    (time (m s.1) s.2 = time (m t.1) t.2 ∧
    (s.1 < t.1 ∨ (s.1 = t.1 ∧ s.2.val < t.2.val)))

def symbol (P : Set (Radii k)) (t : Coord m) (x : Trial m) : ℕ :=
  observe (m t.1) ((x.1.1 t + x.1.2 t)/(2*meanWidth P m t.1)) (x.2 t)

def history (P : Set (Radii k)) (t : Coord m) (x : Trial m) (s : Coord m) : ℕ := by
  classical
  exact if precedes s t then symbol P s x else 0

@[instance_reducible] def past (P : Set (Radii k)) (t : Coord m) : MeasurableSpace (Trial m) :=
  MeasurableSpace.comap (history P t) inferInstance

/-- Conditional symbol probability under a normalized trapezoid density. -/
def prob (P : Set (Radii k)) (t : Coord m) (j : ℕ) (x : Trial m) :=
  let b := permitted P t.1 x.1.1 / meanWidth P m t.1
  let b' := permitted P t.1 x.1.2 / meanWidth P m t.1
  ∫ u : ℝ, symbolMass (m t.1) j u * Scalar.f b b' u

def xlog (p : ℝ) : ℝ := p * Real.log p

/-- The Jensen gaps of the finite symbol probabilities at one time in the order. -/
def info (P : Set (Radii k)) (t : Coord m) : ℝ :=
  ∑ j ∈ Finset.range (scales (m t.1) + 1), ∫ x,
    xlog (prob P t j x) - xlog ((base P m)[prob P t j | past P t] x) ∂base P m

/-- Expected correction in the exact scalar trapezoid identities. -/
def correction (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) : ℝ :=
  let μ := uniform (body P m)
  ∫ x : Point m × Point m, Scalar.phi (Scalar.q (permitted P i x.1) (permitted P i x.2))
    ∂μ.prod μ

def avgEntropy (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) : ℝ :=
  (1 + 2 * logMean P m i + correction P m i) / 2

def avgLogLength (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) : ℝ :=
  -1 + 2 * logMean P m i - correction P m i

def surplus (P : Set (Radii k)) (m : Fin k → ℕ) : ℝ :=
  midEntropy (body P m) - ∑ i, (m i : ℝ) * avgEntropy P m i

def Chain (P : Set (Radii k)) (m : Fin k → ℕ) : Prop :=
  (∑ t : Coord m, info P t) ≤ surplus P m

def Pivots (P : Set (Radii k)) (m : Fin k → ℕ) : Prop :=
  (∑ i, (m i : ℝ) * avgLogLength P m i) ≤ pivotMean (body P m)

def Step (P : Set (Radii k)) (m : Fin k → ℕ) (c : ℝ) : Prop :=
  ∀ t : Coord m, c * v P m t.1 *
    ((scales (m t.1) : ℝ) / (1 + time (m t.1) t.2)) ≤ info P t

end BlockMax.Symbols
