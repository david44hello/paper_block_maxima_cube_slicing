-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.ConditionalCube
public import BlockMax.Normalization
public import BlockMax.Boxes
public import BlockMax.ScaleDet
public import BlockMax.Gamma

@[expose] public section
noncomputable section
open Filter MeasureTheory
namespace BlockMax

variable {k : ℕ} {P : Set (Radii k)} {d : ℕ}

def spectralSum (P : Set (Radii k)) (d : ℕ)
    (h : (gamma P d).PosSemidef) :=
  ∑ i, Real.posLog (((d:ℝ) * Real.log d) * h.isHermitian.eigenvalues i)

/-- The entropy and pivot estimates used for the additive approximations.
The radii covariance is in the product-maximizer normalization. -/
def MidpointEstimates (P : Set (Radii k)) (d : ℕ) (C : ℝ) : Prop :=
  let K := body P (equal k d)
  let n := (Fintype.card (Coord (equal k d)) : ℝ)
  ∃ h : (gamma P d).PosSemidef, |normalizer P (equal k d)| ≤ C ∧
    |2 * midEntropy K - n - spectralSum P d h| ≤ C ∧
    |pivotMean K + n - spectralSum P d h| ≤ C

lemma midpoint_approx (hP : Admissible P) (hd : 0 < d)
    {C : ℝ} (he : MidpointEstimates P d C) :
    let K := body P (equal k d)
    |entropyGain K - signal P d| ≤ 2 * C + k * Real.log 2 ∧
    |covarianceGain K - signal P d| ≤ 2 * C + k * Real.log 2 := by
  have hm : ∀ i, 0 < equal k d i := fun _ => hd
  have hf := ConditionalCube.covFormula hP hm
  obtain ⟨h,hn,ha,hb⟩ := he
  have hs : |signal P d - spectralSum P d h| ≤ k * Real.log 2 :=
    ScaleDet.logdet_detector h d
  dsimp only
  rw [normalized_A hP hm hf, normalized_B hP hm hf]
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [abs_le.mp hn, abs_le.mp ha, abs_le.mp hb, abs_le.mp hs]

/-- Positive permitted-width variance on nonboxes at every positive equal size. -/
lemma maxVar_pos (hP : Admissible P) (hd : 0 < d) (hn : ¬Box P) :
    0 < maxVar P d := by
  have hm : ∀ i, 0 < equal k d i := fun _ => hd
  obtain ⟨i,hi⟩ := hP.exists_v_pos hm hn
  have hv : 0 < widthVar P (equal k d) i :=
    lt_of_not_ge fun h => hi.not_ge (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))
  exact hv.trans_le (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i))

/-- A logarithmic gain for bodies with bounded signal suffices for both separate signs. -/
def SmallGain (P : Set (Radii k)) (d : ℕ) (a B : ℝ) : Prop :=
  let K := body P (equal k d)
  (d : ℝ) * maxVar P d * (a * Real.log d - B) ≤ min (entropyGain K) (covarianceGain K)

lemma midpoint_signs (hP : Admissible P) (hd : 0 < d) {R a B : ℝ}
    (hlarge : B < a * Real.log d)
    (ha : |entropyGain (body P (equal k d)) - signal P d| ≤ R)
    (hb : |covarianceGain (body P (equal k d)) - signal P d| ≤ R)
    (hsmall : signal P d ≤ R → SmallGain P d a B) :
    SignRule P (entropyGain (body P (equal k d))) (covarianceGain (body P (equal k d))) := by
  refine ⟨fun h => ⟨CubeMid.entropyGain_body_of_box h _,CubeMid.covarianceGain_body_of_box h _⟩,?_⟩
  intro hn
  rcases le_or_gt (signal P d) R with h | h
  · have hpos := mul_pos (mul_pos (Nat.cast_pos.mpr hd) (maxVar_pos hP hd hn))
      (sub_pos.mpr hlarge)
    exact lt_min_iff.mp (hpos.trans_le (hsmall h))
  · constructor <;> linarith only [h,(abs_le.mp ha).1,(abs_le.mp hb).1]

/-- Theorem 4.1 from the dimension-dependent estimation bounds and the additional
gain at every fixed upper bound for the signal. -/
theorem midpoint_of_estimates
    (hest : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      ∀ P : Set (Radii k), Admissible P → AtOne P → MidpointEstimates P d C)
    (hloc : ∀ k : ℕ, 1 ≤ k → ∀ R : ℝ, 0 < R → ∃ a B : ℝ, 0 < a ∧ ∀ᶠ d : ℕ in atTop,
      ∀ P : Set (Radii k), Admissible P → AtOne P → signal P d ≤ R → SmallGain P d a B) :
    MidpointClaim := by
  intro k hk
  obtain ⟨C,hC,he⟩ := hest k hk
  let R := 2 * C + (k:ℝ) * Real.log 2
  have hR : 0 < R := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold R
    positivity
  obtain ⟨a,B,ha,hg⟩ := hloc k hk R hR
  have ht : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨R,hR,?_⟩
  filter_upwards [he,hg,eventually_gt_atTop (0:ℕ),ht.eventually (eventually_gt_atTop (B/a))]
    with d h1 h2 hd h3
  intro P hP hn
  obtain ⟨hA,hB⟩ := midpoint_approx hP hd (h1 P hP hn)
  have hlarge : B < a * Real.log d := by rw [mul_comm]; exact (div_lt_iff₀ ha).mp h3
  exact ⟨hA,hB,midpoint_signs hP hd hlarge hA hB (h2 P hP hn)⟩

end BlockMax
