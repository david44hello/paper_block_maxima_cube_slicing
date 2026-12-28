-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.EntropyLower

@[expose] public section
noncomputable section

open Filter MeasureTheory
namespace BlockMax

/-- The entropy assertion of Theorem 4.1, obtained by combining the
uniform comparison, normalization and the sign from Theorem 5.1. -/
theorem fixed_entropy (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ P : Set (Radii k), Admissible P → AtOne P →
      |entropyGain (body P (equal k d)) - signal P d| ≤ C ∧
      (Box P → entropyGain (body P (equal k d)) = 0) ∧
      (¬ Box P → 0 < entropyGain (body P (equal k d))) := by
  obtain ⟨a,ha,hl⟩ := fixed_entropy_lower k hk
  obtain ⟨b,hb,hu⟩ := fixed_entropy_upper k
  obtain ⟨c,hc,hn⟩ := Normalizer.uniform_normalizer k hk
  obtain ⟨_,_,N,_,hN⟩ := midpoint_gain
  refine ⟨a+b+c,by positivity,?_⟩
  filter_upwards [hl,hu,hn,eventually_ge_atTop N,eventually_gt_atTop 0] with d hlo hhi hnorm hd hd'
  intro P hP h1
  have hm : ∀ i, 0 < equal k d i := fun _ => hd'
  have hs := (hN k hk P hP (equal k d) (fun _ => hd)).2
  refine ⟨?_,fun h => (hs.1 h).1,fun h => (hs.2 h).1⟩
  rw [normalized_A hP hm (ConditionalCube.covFormula hP hm),abs_le]
  constructor <;> linarith only [ha,hb,hlo P hP h1,hhi P hP h1,abs_le.mp (hnorm P hP h1)]

/-- The only remaining steps of Theorem 4.1 concern the covariance of the slice. -/
theorem midpoint_from_covariance (hp : PivotApprox) (hc : SmallCovariance) : MidpointClaim :=
  midpoint_from_bounds fixed_entropy_lower hp hc

/-- Corollary 4.2 with only the two-sided pivot approximation as input. -/
theorem polytope_from_covariance (hp : PivotApprox) : PolytopeClaim :=
  polytope_from_bounds fixed_entropy_lower hp

/-- The fixed-polytope entropy asymptotic of Corollary 4.2. -/
theorem polytope_entropy {k : ℕ} (hk : 1 ≤ k) {P : Set (Radii k)}
    (hP : Admissible P) (h1 : AtOne P) (hp : Polytope P) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      |entropyGain (body P (equal k d)) -
        (faceDim P:ℝ) * Real.log (Real.log d)| ≤ C := by
  obtain ⟨R,hR,h⟩ := fixed_entropy k hk
  obtain ⟨S,hS,hs⟩ := face_signal hP h1 hp
  refine ⟨R + S,add_pos hR hS,?_⟩
  filter_upwards [h,hs] with d hd he
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (hd P hP h1).1,abs_le.mp he]

end BlockMax
