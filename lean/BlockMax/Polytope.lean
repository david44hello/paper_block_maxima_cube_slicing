-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Normalization
public import BlockMax.Definitions
public import BlockMax.ScaleDet

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace BlockMax

variable {k : ℕ} {P : Set (Radii k)}

/-- The two scales of radius covariance on a fixed normalized polytope. -/
def FaceScales (P : Set (Radii k)) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
    ∃ (h : (gamma P d).PosSemidef) (s : Finset (Fin k)), s.card = faceDim P ∧
      (∀ i ∈ s, c / d ≤ h.isHermitian.eigenvalues i ∧
        h.isHermitian.eigenvalues i ≤ C / d) ∧
      ∀ i ∉ s, h.isHermitian.eigenvalues i ≤ C / (d : ℝ)^2

/-- The normalized mass in rescaled coordinates, with the dyadic block volume removed. -/
def volumeRatio (P : Set (Radii k)) (d : ℕ) : ℝ :=
  volume.real (body P (equal k d)) /
    ((2:ℝ) ^ Fintype.card (Coord (equal k d)) * (d:ℝ) ^ ((faceDim P : ℝ) / 2))

theorem volumeRatio_log (hP : Admissible P) {d : ℕ} (hd : 0 < d) :
    Real.log (volumeRatio P d) = Real.log (volume.real (body P (equal k d))) -
      (Fintype.card (Coord (equal k d)) * Real.log 2 + (faceDim P : ℝ) / 2 * Real.log d) := by
  have hm : ∀ i, 0 < equal k d i := fun _ => hd
  have hv : 0 < volume.real (body P (equal k d)) :=
    ENNReal.toReal_pos (hP.volume_pos hm).ne' (hP.body_compact _).measure_lt_top.ne
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [volumeRatio, Real.log_div hv.ne' (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow, Real.log_rpow hd']

lemma poly_gap_error (hP : Admissible P) {d : ℕ} (hd : 0 < d)
    (hf : CovFormula P (equal k d)) {C : ℝ}
    (hN : |normalizer P (equal k d)| ≤ C) {a b : ℝ}
    (ha : 0 < a) (hl : a ≤ volumeRatio P d) (hu : volumeRatio P d ≤ b) :
    |gap (body P (equal k d)) - (faceDim P : ℝ) * Real.log d| ≤
      2 * (|Real.log a| + |Real.log b|) + C := by
  have he : gap (body P (equal k d)) - (faceDim P : ℝ) * Real.log d =
      2 * Real.log (volumeRatio P d) - normalizer P (equal k d) := by
    rw [normalized_gap (m := equal k d) hP (fun _ => hd) hf, volumeRatio_log hP hd]
    ring
  rw [he]
  have hbound : |Real.log (volumeRatio P d)| ≤ |Real.log a| + |Real.log b| := by
    obtain ⟨hal,hau⟩ := abs_le.mp (le_refl |Real.log a|)
    obtain ⟨hbl,hbu⟩ := abs_le.mp (le_refl |Real.log b|)
    exact abs_le.mpr ⟨by linarith [Real.log_le_log ha hl, abs_nonneg (Real.log b)],
      by linarith [Real.log_le_log (ha.trans_le hl) hu, abs_nonneg (Real.log a)]⟩
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact add_le_add (by gcongr) hN

/-- Uniform midpoint estimates and the two scale comparison yield all three logarithmic
asymptotics and the combined asymptotic, with constants allowed to depend on the polytope. -/
theorem polytope_of_scales (hmid : MidpointClaim)
    (hdata : ∀ k, 1 ≤ k → ∀ P : Set (Radii k), Admissible P → AtOne P → Polytope P →
      FaceScales P ∧ ∃ a b C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop,
        a ≤ volumeRatio P d ∧ volumeRatio P d ≤ b ∧
        |normalizer P (equal k d)| ≤ C ∧ CovFormula P (equal k d)) : PolytopeClaim := by
  intro k hk P hP hn hpoly
  obtain ⟨M,hM,hest⟩ := hmid k hk
  obtain ⟨⟨c,B,hc,hscale⟩,a,b,C,ha,hC,hrest⟩ := hdata k hk P hP hn hpoly
  have hsig := ScaleDet.eventually_logdet_polytope (gamma P) hc hscale
  let S := max (-((faceDim P : ℝ) * Real.log c)) ((k : ℝ) * Real.log (1 + B))
  let R := 2 * (|Real.log a| + |Real.log b|) + C
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R + 2 * (M + |S|),by positivity,?_⟩
  filter_upwards [hest,hsig,hrest,eventually_gt_atTop (0:ℕ)] with d he hs hr hd
  obtain ⟨hA,hB,_⟩ := he P hP hn
  obtain ⟨hl,hu,hN,hcov⟩ := hr
  have hg : |gap (body P (equal k d)) - (faceDim P:ℝ) * Real.log d| ≤ R :=
    poly_gap_error hP hd hcov hN ha hl hu
  have hsig' : |signal P d - (faceDim P:ℝ) * Real.log (Real.log d)| ≤ |S| :=
    hs.trans (le_abs_self _)
  have hD := combined_identity hP (m := equal k d) fun _ => hd
  have hlower := abs_nonneg S
  dsimp only
  refine ⟨hg.trans (by linarith),?_,?_,?_⟩ <;> rw [abs_le] <;>
    constructor <;> linarith only [abs_le.mp hA,abs_le.mp hB,abs_le.mp hsig',hR,hM,hlower,hD]

end BlockMax
