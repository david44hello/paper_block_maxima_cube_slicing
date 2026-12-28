-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace BlockMax

abbrev Radii (k : ℕ) := Fin k → ℝ
abbrev Coord {k : ℕ} (m : Fin k → ℕ) := Σ i, Fin (m i)
abbrev Point {k : ℕ} (m : Fin k → ℕ) := Coord m → ℝ

variable {k : ℕ}

/-- The radius constraints form a compact convex down-set with nonempty interior in the nonnegative orthant. -/
structure Admissible (P : Set (Radii k)) : Prop where
  compact : IsCompact P
  convex : Convex ℝ P
  interior : (interior P).Nonempty
  nonneg : ∀ r ∈ P, 0 ≤ r
  down : ∀ r ∈ P, ∀ s, 0 ≤ s → s ≤ r → s ∈ P

def Box (P : Set (Radii k)) : Prop :=
  ∃ a : Radii k, (∀ i, 0 < a i) ∧ P = Set.Icc 0 a

/-- Product-maximizer normalization of Sections 3 and 4. -/
def AtOne (P : Set (Radii k)) : Prop :=
  1 ∈ P ∧ ∀ r ∈ P, ∏ i, r i ≤ 1

def Polytope (P : Set (Radii k)) : Prop :=
  ∃ S : Finset (Radii k), P = convexHull ℝ (S : Set (Radii k))

/-- Dimension of the exposed face through the all-ones vector in normalized coordinates. -/
def faceDim (P : Set (Radii k)) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ
    ((fun r : Radii k => r - 1) '' {r ∈ P | ∑ i, r i = (k : ℝ)}))

/-- Update the ith radius while keeping all the others fixed. -/
def width (P : Set (Radii k)) (i : Fin k) (r : Radii k) : ℝ :=
  sSup {u : ℝ | Function.update r i u ∈ P}

variable {m : Fin k → ℕ}

def radius (x : Point m) (i : Fin k) : ℝ := ‖fun j : Fin (m i) => x ⟨i,j⟩‖

def body (P : Set (Radii k)) (m : Fin k → ℕ) : Set (Point m) := radius ⁻¹' P

def permitted (P : Set (Radii k)) (i : Fin k) (x : Point m) : ℝ :=
  width P i (radius x)

section Volume

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def uniform (K : Set (ι → ℝ)) : Measure (ι → ℝ) :=
  (volume K)⁻¹ • volume.restrict K

def cov (K : Set (ι → ℝ)) : Matrix ι ι ℝ :=
  Matrix.of fun i j => covariance (fun x => x i) (fun x => x j) (uniform K)

/-- Logarithmic deficit of the uniform body, with the sign of Section 1. -/
def gap (K : Set (ι → ℝ)) : ℝ :=
  2 * Real.log (volume.real K) - (Fintype.card ι : ℝ) * Real.log 12 - Real.log (cov K).det

/-- Allowed half-differences at a given midpoint. -/
def slice (K : Set (ι → ℝ)) (s : ι → ℝ) : Set (ι → ℝ) :=
  {t | s + t ∈ K ∧ s - t ∈ K}

/-- The Jacobian of (s,t) ↦ (s+t,s-t) times the volume of the fiber, divided by |K|². -/
def midDensity (K : Set (ι → ℝ)) (s : ι → ℝ) : ℝ :=
  (2 : ℝ) ^ Fintype.card ι * volume.real (slice K s) / (volume.real K)^2

def midEntropy (K : Set (ι → ℝ)) : ℝ :=
  -(∫ s, midDensity K s * Real.log (midDensity K s))

def entropyGain (K : Set (ι → ℝ)) : ℝ :=
  2 * midEntropy K - (Fintype.card ι : ℝ) - Real.log ((3 : ℝ) • cov K).det

def covarianceGain (K : Set (ι → ℝ)) : ℝ :=
  (Fintype.card ι : ℝ) - Real.log (cov K).det +
    ∫ s, midDensity K s * Real.log (cov (slice K s)).det

/-- The random-intersection comparison is defined independently of its decomposition. -/
def combined (K : Set (ι → ℝ)) : ℝ :=
  2 * gap K - ∫ s, midDensity K s * gap (slice K s)

end Volume

def meanWidth (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) : ℝ :=
  ∫ x, permitted P i x ∂uniform (body P m)

def widthVar (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) : ℝ :=
  ∫ x, (permitted P i x - meanWidth P m i)^2 ∂uniform (body P m)

/-- Each permitted radius is normalized by its own mean, irrespective of the input units. -/
def v (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) : ℝ :=
  widthVar P m i / (meanWidth P m i)^2

def weighted (P : Set (Radii k)) (m : Fin k → ℕ) (w : ℝ → ℝ) : ℝ :=
  ∑ i, (m i : ℝ) * w (m i) * v P m i

def equal (k d : ℕ) : Fin k → ℕ := fun _ => d

def gamma (P : Set (Radii k)) (d : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => covariance (fun x => radius x i) (fun x => radius x j)
    (uniform (body P (equal k d)))

/-- Largest directional standard deviation, computed using the Euclidean norm. -/
def sigma (P : Set (Radii k)) (d : ℕ) : ℝ :=
  Real.sqrt (sSup {z | ∃ u : Radii k, (∑ i, u i ^ 2) = 1 ∧
    z = ∑ i, ∑ j, u i * gamma P d i j * u j})

def signal (P : Set (Radii k)) (d : ℕ) : ℝ :=
  Real.log (1 + ((d : ℝ) * Real.log d) • gamma P d).det

def bad (P : Set (Radii k)) (d : ℕ) (L : ℝ) : Set (Point (equal k d)) :=
  {x | ∃ j, L * sigma P d < max |radius x j - 1| |permitted P j x - 1|}

def tailCost (P : Set (Radii k)) (d : ℕ) (L : ℝ) (j : Fin k) : ℝ :=
  ∫ x in bad P d L, (permitted P j x - meanWidth P (equal k d) j)^2
    ∂uniform (body P (equal k d))

def maxVar (P : Set (Radii k)) (d : ℕ) : ℝ :=
  sSup (Set.range (widthVar P (equal k d)))

def SignRule (P : Set (Radii k)) (a b : ℝ) : Prop :=
  (Box P → a = 0 ∧ b = 0) ∧ (¬Box P → 0 < a ∧ 0 < b)

end BlockMax

namespace BlockMax

/-- The direct estimate, including its uniform threshold and the equality statement. -/
def DirectClaim : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ k : ℕ, 1 ≤ k →
    ∀ P : Set (Radii k), Admissible P → ∀ m : Fin k → ℕ, (∀ i, m₀ ≤ m i) →
      c * weighted P m Real.log ≤ gap (body P m) ∧
      0 ≤ gap (body P m) ∧ (gap (body P m) = 0 ↔ Box P)

/-- For any positive tolerance, the exceptional second moment of each mean-centered permitted width is at most that tolerance times the largest permitted-width variance. -/
def RelativeClaim : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧
    ∀ᶠ d : ℕ in atTop, ∀ P : Set (Radii k), Admissible P → AtOne P →
      ∀ j : Fin k, tailCost P d L j ≤ ε * maxVar P d

/-- Both separate midpoint comparisons at fixed block count and equal block sizes. -/
def MidpointClaim : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ d : ℕ in atTop, ∀ P : Set (Radii k), Admissible P → AtOne P →
      let K := body P (equal k d)
      |entropyGain K - signal P d| ≤ C ∧
      |covarianceGain K - signal P d| ≤ C ∧
      SignRule P (entropyGain K) (covarianceGain K)

/-- The face-dimension asymptotics for a fixed admissible polytope normalized at one. -/
def PolytopeClaim : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ P : Set (Radii k), Admissible P → AtOne P → Polytope P →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      let K := body P (equal k d)
      let D := (faceDim P : ℝ)
      |gap K - D * Real.log d| ≤ C ∧
      |entropyGain K - D * Real.log (Real.log d)| ≤ C ∧
      |covarianceGain K - D * Real.log (Real.log d)| ≤ C ∧
      |combined K - 2 * D * Real.log (Real.log d)| ≤ C

/-- The normalized entropy and random-intersection bounds with no restriction on size ratios. -/
def ExtraClaim : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, 3 ≤ m₀ ∧ ∀ k : ℕ, 1 ≤ k →
    ∀ P : Set (Radii k), Admissible P → ∀ m : Fin k → ℕ, (∀ i, m₀ ≤ m i) →
      let K := body P m
      c * weighted P m (fun x => Real.log (Real.log x)) ≤
        min (entropyGain K) (combined K) ∧
      SignRule P (entropyGain K) (combined K)

end BlockMax

namespace BlockMax

/-- The isotropic constant from the determinant of uniform covariance. -/
def isotropic {ι : Type} [Fintype ι] [DecidableEq ι] (K : Set (ι → ℝ)) :=
  (cov K).det ^ (1 / (2 * (Fintype.card ι : ℝ))) /
    volume.real K ^ (1 / (Fintype.card ι : ℝ))

/-- The sharp cube constant and equality criterion, in the normalization
used in the abstract. -/
def CubeConstant : Prop :=
  ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ k : ℕ, 1 ≤ k →
    ∀ P : Set (Radii k), Admissible P → ∀ m : Fin k → ℕ, (∀ i, m₀ ≤ m i) →
      isotropic (body P m) ≤ 1 / Real.sqrt 12 ∧
        (isotropic (body P m) = 1 / Real.sqrt 12 ↔ Box P)

end BlockMax

namespace BlockMax

/-- Two equal blocks, each capped at one plus the fixed excess, with the
sum of the two radii at most two. -/
def twoBlocks (δ : ℝ) : Set (Radii 2) :=
  {r | 0 ≤ r ∧ (∀ i, r i ≤ 1+δ) ∧ r 0 + r 1 ≤ 2}

/-- Sharp order example after Theorem 5.1. In the original normalization
both permitted means tend to one. Both variances, also after normalization,
are bounded above and below by positive constants divided by the block size. -/
def SharpOrder : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/8 →
    let P := twoBlocks δ
    Admissible P ∧ AtOne P ∧ Polytope P ∧ faceDim P = 1 ∧
    (∀ i, Tendsto (fun d => meanWidth P (equal 2 d) i) atTop (nhds 1)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      let m := equal 2 d
      let K := body P m
      (∀ i, (d:ℝ) * widthVar P m i ∈ Set.Icc c C ∧ (d:ℝ) * v P m i ∈ Set.Icc c C) ∧
      |gap K - Real.log d| ≤ C ∧
      |entropyGain K - Real.log (Real.log d)| ≤ C ∧
      |combined K - 2 * Real.log (Real.log d)| ≤ C

end BlockMax

namespace BlockMax

/- The next six targets use compact convex down-sets of nonnegative radii
with nonempty interior. Normalization at one means that the vector of
ones belongs to the set and maximizes the product of radii there. -/

/-- Theorem 2.1. For admissible constraints, an absolute threshold on every block size gives a logarithmic deficit bound for any positive number of blocks, with the deficit zero exactly on boxes. -/
theorem sharp_cube : DirectClaim := by sorry

/-- Theorem 2.1 in the isotropic normalization. For admissible constraints and any positive number of sufficiently large blocks the sharp bound is 1/√12, with equality exactly on boxes. -/
theorem isotropic_constant : CubeConstant := by sorry

/-- Lemma 3.1. For each positive tolerance, a single exceptional set gives a tail second moment of each mean-centered permitted width bounded by the tolerance times the largest permitted-width variance, for admissible constraints normalized at one, fixed positive block count and sufficiently large equal block sizes. -/
theorem common_variance : RelativeClaim := by sorry

/-- Theorem 4.1. Separate midpoint estimates and signs for admissible constraints normalized at one and a fixed positive number of sufficiently large equal blocks. -/
theorem midpoint_comparisons : MidpointClaim := by sorry

/-- Corollary 4.2. All four asymptotic formulas for a fixed admissible polytope normalized at one and a positive number of equal blocks as their common size tends to infinity. -/
theorem polytope_asymptotics : PolytopeClaim := by sorry

/-- Theorem 5.1. Entropy and combined gain for admissible constraints and any positive number of sufficiently large blocks, including both exact signs. -/
theorem midpoint_gain : ExtraClaim := by sorry

/-- Sharpness after Theorem 5.1. Both width variances, both means and matching asymptotics for two equal blocks as their size tends to infinity with fixed excess strictly between zero and 1/8. -/
theorem sharp_order : SharpOrder := by sorry

end BlockMax
