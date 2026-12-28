-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.FaceCov
public import BlockMax.AdaptedDet
public import BlockMax.Fixed

@[expose] public section
noncomputable section

open MeasureTheory Filter Matrix
namespace BlockMax
open FaceScale

/-- The log determinant of the regularized radius covariance on a fixed
polytope grows by a single iterated logarithm per direction of the face. -/
theorem face_signal {k : ℕ} {P : Set (Radii k)} (hP : Admissible P)
    (h1 : AtOne P) (hp : Polytope P) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ d : ℕ in atTop,
      |signal P d - (faceDim P:ℝ) * Real.log (Real.log d)| ≤ R := by
  obtain ⟨b,I,hI,hb,hface,hrest⟩ := FaceBasis.exists_face_basis hP h1
  obtain ⟨ε,hε,hin⟩ := inner_box hP h1 hb hface
  obtain ⟨C,hC,ho⟩ := outer_control hP h1 hp b I hrest
  rw [← hI]
  apply AdaptedDet.eventually_logdet_polytope b I (gamma P)
    (by positivity : 0 < ε^2/(32*2^k)) (by positivity : 0 < C * 2^k)
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hd' : 0 < d := by omega
  exact ⟨gamma_positive hP hd',
    fun i => dual_upper hP h1 b I hC hd' (ho d hd) i _ (AdaptedDet.row_dotProduct b i),
    form_lower hP h1 hd' b I hε (hin d hd')⟩

/-- The gap asymptotic in Corollary 4.2, with no midpoint estimates required. -/
theorem polytope_gap {k : ℕ} (hk : 1 ≤ k) {P : Set (Radii k)} (hP : Admissible P)
    (h1 : AtOne P) (hp : Polytope P) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ d : ℕ in atTop,
      |gap (body P (equal k d)) - (faceDim P:ℝ) * Real.log d| ≤ R := by
  obtain ⟨a,b,ha,hvol⟩ := polytope_volume k hk P hP h1 hp
  obtain ⟨M,hM,hN⟩ := Normalizer.uniform_normalizer k hk
  refine ⟨2 * (|Real.log a| + |Real.log b|) + M,by positivity,?_⟩
  filter_upwards [hvol,hN,eventually_gt_atTop (0:ℕ)] with d h hd hd'
  have hm : ∀ i, 0 < equal k d i := fun _ => hd'
  exact poly_gap_error hP hd' (ConditionalCube.covFormula hP hm) (hd P hP h1) ha h.1 h.2

/-- Corollary 4.2 from the entropy and pivot approximations alone. -/
theorem polytope_from_estimates (he : SpectralEstimates) : PolytopeClaim := by
  intro k hk P hP h1 hp
  obtain ⟨R,hR,hgap⟩ := polytope_gap hk hP h1 hp
  obtain ⟨S,hS,hsig⟩ := face_signal hP h1 hp
  obtain ⟨M,hM,hest⟩ := fixed_of_spectral he k hk
  let L := 2 * M + (k:ℝ) * Real.log 2
  have hL : 0 < L := by
    have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    unfold L
    positivity
  refine ⟨R + 2 * (L + S),by positivity,?_⟩
  filter_upwards [hest,hsig,hgap,eventually_gt_atTop (0:ℕ)] with d he' hs hg hd
  obtain ⟨hA,hB⟩ := midpoint_approx hP hd (he' P hP h1)
  have hD := combined_identity hP (show ∀ i, 0 < equal k d i from fun _ => hd)
  change |_ - _| ≤ L at hA hB
  dsimp only
  refine ⟨hg.trans (by linarith),?_,?_,?_⟩ <;> rw [abs_le] <;>
    constructor <;> linarith only [abs_le.mp hA,abs_le.mp hB,abs_le.mp hs,hR,hL,hS,hD]

end BlockMax
