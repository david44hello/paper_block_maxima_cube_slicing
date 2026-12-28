-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Normalizer
public import BlockMax.Reductions

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace BlockMax

/-- The two spectral approximation inputs, with no normalization estimate required. -/
def SpectralEstimates : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∀ P : Set (Radii k), Admissible P → AtOne P →
      let K := body P (equal k d)
      let n := (Fintype.card (Coord (equal k d)) : ℝ)
      ∃ h : (gamma P d).PosSemidef,
        |2 * midEntropy K - n - spectralSum P d h| ≤ C ∧
        |pivotMean K + n - spectralSum P d h| ≤ C

theorem fixed_of_spectral (h : SpectralEstimates) : FixedEstimates := by
  intro k hk
  obtain ⟨D,hD,hn⟩ := Normalizer.uniform_normalizer k hk
  obtain ⟨C,hC,he⟩ := h k hk
  refine ⟨max D C,hD.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hn,he] with d hd hu
  intro P hP h1
  obtain ⟨hg,ha,hb⟩ := hu P hP h1
  exact ⟨hg,(hd P hP h1).trans (le_max_left _ _),
    ha.trans (le_max_right _ _),hb.trans (le_max_right _ _)⟩

/-- Theorem 4.1, conditional on the two spectral estimates and the separate gains
at bounded signal. -/
theorem midpoint_from_spectrum (he : SpectralEstimates) (hl : BoundedSignal) :
    MidpointClaim := midpoint (fixed_of_spectral he) hl

/-- Corollary 4.2, conditional on the two spectral approximations and the volume
and covariance scales on a fixed polytope. -/
theorem polytope_from_spectrum (he : SpectralEstimates)
    (hs : FaceSpectrum) (hv : FaceVolume) : PolytopeClaim := by
  intro k hk P hP h1 hpoly
  obtain ⟨M,hM,hest⟩ := fixed_of_spectral he k hk
  obtain ⟨c,B,hc,hscale⟩ := hs k hk P hP h1 hpoly
  obtain ⟨a,b,ha,hvol⟩ := hv k hk P hP h1 hpoly
  have hsig := ScaleDet.eventually_logdet_polytope (gamma P) hc hscale
  let S := max (-((faceDim P : ℝ) * Real.log c)) ((k : ℝ) * Real.log (1 + B))
  let R := 2 * (|Real.log a| + |Real.log b|) + M
  let L := 2 * M + (k:ℝ) * Real.log 2
  have hR : 0 < R := by unfold R; positivity
  have hL : 0 < L := by
    have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    unfold L
    positivity
  refine ⟨R + 2 * (L + |S|),by positivity,?_⟩
  filter_upwards [hest,hsig,hvol,eventually_gt_atTop (0:ℕ)] with d he' hs' hr hd
  have hmid := he' P hP h1
  obtain ⟨hA,hB⟩ := midpoint_approx hP hd hmid
  have hN := hmid.choose_spec.1
  have hm : ∀ i, 0 < equal k d i := fun _ => hd
  have hg : |gap (body P (equal k d)) - (faceDim P:ℝ) * Real.log d| ≤ R :=
    poly_gap_error hP hd (ConditionalCube.covFormula hP hm) hN ha hr.1 hr.2
  have hsig' : |signal P d - (faceDim P:ℝ) * Real.log (Real.log d)| ≤ |S| :=
    hs'.trans (le_abs_self _)
  have hD := combined_identity hP hm
  have hlower := abs_nonneg S
  change |_ - _| ≤ L at hA hB
  dsimp only
  refine ⟨hg.trans (by linarith),?_,?_,?_⟩ <;> rw [abs_le] <;>
    constructor <;> linarith only [abs_le.mp hA,abs_le.mp hB,abs_le.mp hsig',hR,hL,hlower,hD]

end BlockMax
