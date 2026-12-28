-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.BlockFaces
public import BlockMax.FaceChannel
public import BlockMax.FiniteFisher

@[expose] public section
noncomputable section

open MeasureTheory
open scoped Classical
namespace BlockMax.PrefixLaw
open Symbols BlockFaces
variable {k : ℕ} {m : Fin k → ℕ}

abbrev Seen (t : Coord m) := {u : Coord m // precedes u t}
abbrev Code (t : Coord m) := ∀ u : Seen t, Fin (scales (m u.val.1) + 1)
abbrev Labels (m : Fin k → ℕ) := Tags m × Tags m

def label (D : Tags m) (u : Coord m) : Option Bool :=
  if u.2 = (D u.1).1 then some (D u.1).2 else none

def radiiLaw (P : Set (Radii k)) (m : Fin k → ℕ) := (uniform (body P m)).map radius
def labelsLaw (m : Fin k → ℕ) := (tags m).prod (tags m)

/-- Conditional distribution of the symbol at a preceding coordinate
given the two radius vectors and both sets of signed maximizing indices. -/
def pmf (P : Set (Radii k)) (t : Coord m) (D : Labels m) (r s : Radii k)
    (u : Seen t) (j : Fin (scales (m u.val.1) + 1)) :=
  let i := u.val.1
  FaceChannel.mass (m i) j (label D.1 u.val) (label D.2 u.val)
    (r i / meanWidth P m i) (s i / meanWidth P m i)

def signal (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (r s : Radii k) :=
  width P i r / meanWidth P m i + width P i s / meanWidth P m i - 2

def loss (P : Set (Radii k)) (t : Coord m) (f : Code t → ℝ)
    (D : Labels m) (r s : Radii k) :=
  FiniteFisher.mean (pmf P t D r s) (fun z => (f z - signal P m t.1 r s)^2)

end BlockMax.PrefixLaw
