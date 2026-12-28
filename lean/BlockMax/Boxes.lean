-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.CubeMid
public import BlockMax.Direct
public import BlockMax.Foundation

@[expose] public section
noncomputable section
open Filter
namespace BlockMax
variable {k : ℕ} {P : Set (Radii k)}

/-- Every product of cubes attains equality in all four comparisons for arbitrary
block sizes. The weighted variances vanish for all choices of weight. -/
theorem all_box_equalities (h : Box P) (m : Fin k → ℕ) :
    gap (body P m) = 0 ∧ entropyGain (body P m) = 0 ∧ covarianceGain (body P m) = 0 ∧
    combined (body P m) = 0 ∧ ∀ w, weighted P m w = 0 :=
  ⟨CubeGap.gap_body_of_box h m, CubeMid.entropyGain_body_of_box h m,
    CubeMid.covarianceGain_body_of_box h m, CubeMid.combined_body_of_box h m,
    CubeGap.weighted_of_box h m⟩

/-- A compact convex down-set of full dimension is a box precisely when the permitted
radii have zero variance. All blocks have positive size. -/
theorem box_iff_zero (hP : Admissible P) {m : Fin k → ℕ} (hm : ∀ i, 0 < m i) :
    Box P ↔ ∀ i, v P m i = 0 :=
  ⟨fun h => CubeGap.v_of_box h m, hP.box_of_zero hm⟩

/-- For positive weights and positive sizes, the weighted sum detects boxes. -/
theorem weighted_zero_iff_box (hP : Admissible P) {m : Fin k → ℕ} (hm : ∀ i, 0 < m i)
    {w : ℝ → ℝ} (hw : ∀ i, 0 < w (m i)) : weighted P m w = 0 ↔ Box P :=
  ⟨fun he => by
    by_contra hn
    exact (weighted_pos hP hm hn hw).ne' he, fun h => CubeGap.weighted_of_box h m w⟩

/-- The radius simplex witnesses a strict positive weighted sum for every family of
positive block sizes and positive weights, as soon as there are two blocks. -/
theorem simplex_strict (hk : 2 ≤ k) {m : Fin k → ℕ} (hm : ∀ i, 0 < m i)
    {w : ℝ → ℝ} (hw : ∀ i, 0 < w (m i)) :
    0 < weighted (Foundation.radiusSimplex k) m w :=
  weighted_pos (Foundation.radiusSimplex_admissible k) hm
    (Foundation.radiusSimplex_not_box hk) hw

/-- A single block always gives a cube. -/
theorem one_block_box {Q : Set (Radii 1)} (hQ : Admissible Q) : Box Q := by
  obtain ⟨a,ha,hpos,hmax⟩ := Level.exists_pos_prod_max hQ.compact hQ.interior hQ.nonneg
  refine ⟨a,hpos,Set.Subset.antisymm ?_ (fun r hr => hQ.down _ ha r hr.1 hr.2)⟩
  intro r hr
  refine ⟨hQ.nonneg r hr, fun i => ?_⟩
  fin_cases i
  simpa using hmax r hr

end BlockMax
