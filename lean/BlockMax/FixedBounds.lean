-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.EntropyUpper
public import BlockMax.PolyEstimate
public import BlockMax.Residual

@[expose] public section
noncomputable section

open MeasureTheory Filter
namespace BlockMax

/-- A lower estimate for entropy in the original product-maximizer normalization. -/
def EntropyFloor : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∀ P : Set (Radii k), Admissible P → AtOne P →
      signal P d - C ≤ 2 * midEntropy (body P (equal k d)) -
        (Fintype.card (Coord (equal k d)):ℝ)

/-- A two-sided approximation of the mean log determinant of the intersection. -/
def PivotApprox : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∀ P : Set (Radii k), Admissible P → AtOne P →
      |pivotMean (body P (equal k d)) + (Fintype.card (Coord (equal k d)):ℝ) -
        signal P d| ≤ C

/-- At bounded signal it remains to pay for the covariance cost alone. -/
def SmallCovariance : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ R : ℝ, 0 < R → ∃ a B : ℝ, 0 < a ∧ ∀ᶠ d : ℕ in atTop,
    ∀ P : Set (Radii k), Admissible P → AtOne P → signal P d ≤ R →
      (d:ℝ) * maxVar P d * (a * Real.log d - B) ≤ covarianceGain (body P (equal k d))

/-- The matching upper estimate for entropy has no additional hypotheses. -/
theorem fixed_entropy_upper (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∀ P : Set (Radii k), Admissible P → AtOne P →
      2 * midEntropy (body P (equal k d)) - (Fintype.card (Coord (equal k d)):ℝ) ≤
        signal P d + C := by
  refine ⟨|MixedReference.bound k| + 1,by positivity,?_⟩
  filter_upwards [MixedReference.entropy_upper k] with d h
  intro P hP h1
  linarith only [h P hP h1,le_abs_self (MixedReference.bound k)]

theorem spectral_of_bounds (hl : EntropyFloor) (hp : PivotApprox) : SpectralEstimates := by
  intro k hk
  obtain ⟨A,hA,ha⟩ := fixed_entropy_upper k
  obtain ⟨B,hB,hb⟩ := hl k hk
  obtain ⟨D,hD,hd⟩ := hp k hk
  have ht := Real.log_pos (show (1:ℝ)<2 by norm_num)
  refine ⟨A+B+D+k*Real.log 2,by positivity,?_⟩
  filter_upwards [ha,hb,hd,eventually_gt_atTop (0:ℕ)] with d hu hv hw hd'
  intro P hP h1
  let h := (gamma_positive hP hd').posSemidef
  have hs : |signal P d - spectralSum P d h| ≤ k*Real.log 2 := ScaleDet.logdet_detector h d
  refine ⟨h,?_,?_⟩ <;> rw [abs_le] <;> constructor <;>
    linarith only [hA,hB,hD,hu P hP h1,hv P hP h1,abs_le.mp (hw P hP h1),abs_le.mp hs]

/-- Theorem 4.1, with entropy strictness supplied by the arbitrary-block theorem. -/
theorem midpoint_from_bounds (hl : EntropyFloor) (hp : PivotApprox)
    (hc : SmallCovariance) : MidpointClaim := by
  intro k hk
  obtain ⟨M,hM,hp'⟩ := fixed_of_spectral (spectral_of_bounds hl hp) k hk
  obtain ⟨_,_,N,_,hex⟩ := midpoint_gain
  let R := 2 * M + (k:ℝ) * Real.log 2
  have hR : 0 < R := by
    have ht := Real.log_pos (show (1:ℝ)<2 by norm_num)
    unfold R
    positivity
  obtain ⟨a,B,ha,hb⟩ := hc k hk R hR
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨R,hR,?_⟩
  filter_upwards [hp',hb,eventually_ge_atTop N,eventually_gt_atTop (0:ℕ),
    ht.eventually (eventually_gt_atTop (B/a))] with d he hs hN hd hL
  intro P hP h1
  obtain ⟨hA,hB⟩ := midpoint_approx hP hd (he P hP h1)
  refine ⟨hA,hB,⟨fun h => ⟨CubeMid.entropyGain_body_of_box h _,
    CubeMid.covarianceGain_body_of_box h _⟩,?_⟩⟩
  intro hbox
  have hsg := (hex k hk P hP (equal k d) (fun _ => hN)).2
  refine ⟨(hsg.2 hbox).1,?_⟩
  rcases le_or_gt (signal P d) R with h|h
  · have hl' : B < a * Real.log d := by rw [mul_comm]; exact (div_lt_iff₀ ha).mp hL
    exact lt_of_lt_of_le (mul_pos (mul_pos (Nat.cast_pos.mpr hd) (maxVar_pos hP hd hbox))
      (sub_pos.mpr hl')) (hs P hP h1 h)
  · change |_ - _| ≤ R at hB
    linarith only [h,(abs_le.mp hB).1]

/-- The remaining midpoint inputs to Corollary 4.2 are the entropy lower
bound and the two-sided pivot approximation. -/
theorem polytope_from_bounds (hl : EntropyFloor) (hp : PivotApprox) : PolytopeClaim :=
  polytope_from_estimates (spectral_of_bounds hl hp)

end BlockMax
