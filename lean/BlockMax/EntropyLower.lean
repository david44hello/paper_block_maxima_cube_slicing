-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.AverageError
public import BlockMax.Information
public import BlockMax.FixedBounds

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
namespace BlockMax.ReadBlock
open PairLaw FixedRate FixedMoments EntropyTest
variable {k d : ℕ} {P : Set (Radii k)}
local notation "dim" => equal k d
local notation "μ" => uniform (body P (equal k d))
local notation "ν" => pairs (body P (equal k d))

def sqError (d : ℕ) (i : Fin k) (p : Pair (Coord (equal k d))) :=
  (radius p.1 i + radius p.2 i - detector d (mid p) i)^2

lemma error_bound (hP : Admissible P) (h1 : AtOne P) (hd : 0 < d)
    (ht : 0 < rate d) (i : Fin k) {C : ℝ}
    (he : rate d * (∫ p, loss P d i p ∂ν) ≤ C) :
    Integrable (sqError d i) ν ∧
    rate d * (∫ p, sqError d i p ∂ν) ≤ 12*C + 12*(k:ℝ)^2 := by
  let _ := hP.uniform_probability (m := dim) (fun _ => hd)
  let f := fun x : Point dim => (permitted P i x - radius x i)^2
  have hf : Integrable f μ := integrable_gap_pow hP h1 i 2
  have hg : Integrable (fun p : Pair (Coord dim) => f p.1 + f p.2) ν :=
    (hf.comp_fst μ).add (hf.comp_snd μ)
  have hl := loss_int hP h1 hd i
  let Q := fun p : Pair (Coord dim) => 12 * loss P d i p + 3 * (f p.1 + f p.2)
  have hq : Integrable Q ν := (hl.const_mul _).add (hg.const_mul _)
  have hpt (p : Pair (Coord dim)) : sqError d i p ≤ Q p := by
    let a := radius p.1 i - permitted P i p.1
    let b := radius p.2 i - permitted P i p.2
    let c := permitted P i p.1 + permitted P i p.2 - detector d (mid p) i
    have h0 : (a+b+c)^2 ≤ 3*a^2+3*b^2+3*c^2 := by
      linarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]
    unfold sqError Q f loss Scalar.R detector
    unfold a b c detector at h0
    linarith only [h0]
  have hi : Integrable (sqError d i) ν := by
    refine hq.mono' (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun p => ?_)
    · have hr := (continuous_radius (m := dim)).measurable
      have ht' := measurable_detector (k := k) d
      exact ((((measurable_pi_apply i).comp (hr.comp measurable_fst)).add
        ((measurable_pi_apply i).comp (hr.comp measurable_snd))).sub
          ((measurable_pi_apply i).comp (ht'.comp meas_split.fst))).pow_const 2
    · exact (Real.norm_of_nonneg (sq_nonneg _)).le.trans (hpt p)
  refine ⟨hi,(mul_le_mul_of_nonneg_left (integral_mono hi hq hpt) ht.le).trans ?_⟩
  unfold Q
  rw [integral_add (hl.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul]
  have hprod : (∫ p, f p.1 + f p.2 ∂ν) = 2 * ∫ x, f x ∂μ := by
    rw [pairs,integral_add (hf.comp_fst μ) (hf.comp_snd μ),integral_fun_fst f,integral_fun_snd f,
      probReal_univ,one_smul,two_mul]
  have hcost : rate d * (∫ x, f x ∂μ) ≤ 2 * (k:ℝ)^2 := by
    have h := gap_sq_le hP h1 hd i
    refine (mul_le_mul (rate_le d) h (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).trans_eq ?_
    rw [mul_div_cancel₀ _ (by positivity)]
  rw [hprod]
  linarith only [he,hcost]

theorem estimator_bound (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ d : ℕ in atTop, ∀ P : Set (Radii k), Admissible P → AtOne P →
      Integrable (estLoss d (detector d)) (pairs (body P (equal k d))) ∧
        (∫ p, estLoss d (detector d) p ∂pairs (body P (equal k d))) ≤ B := by
  obtain ⟨C,hC,hE⟩ := BlockEstimator.second_moment k
  let B := C * (1+2*permittedFourthBound k)
  have hb : 0 < B := by unfold B permittedFourthBound radiusFourthBound; positivity
  refine ⟨1 + k * (12*B + 12*(k:ℝ)^2),by positivity,?_⟩
  filter_upwards [hE,eventually_rate] with d hd hr
  intro P hP h1
  have hd' : 2 ≤ d := by have := hr.1; omega
  have hi (i : Fin k) := error_bound hP h1 (show 0 < d by omega) hr.2.1 i
    (block_error hP h1 hd' hr.2.1 hC hd i)
  have h (i) (_ : i ∈ Finset.univ) := (hi i).1
  change Integrable (fun p => rate d * ∑ i, sqError d i p) _ ∧ _
  refine ⟨(integrable_finsetSum _ h).const_mul _,?_⟩
  change (∫ p, rate d * ∑ i, sqError d i p ∂pairs (body P (equal k d))) ≤ _
  rw [integral_const_mul,integral_finsetSum _ h,Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) fun i _ => (hi i).2) ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_add_of_nonneg_left zero_le_one

end BlockMax.ReadBlock

namespace BlockMax
open EntropyTest FixedRate ReadBlock

/-- Uniform lower entropy bound for all product-normalized block regions
at fixed block count. -/
theorem fixed_entropy_lower : EntropyFloor := by
  intro k hk
  obtain ⟨C,hC,h⟩ := estimator_bound k
  have hw : 0 ≤ waste k := by unfold waste budget; positivity
  have hg := KernelMass.factor_pos k
  refine ⟨k+C+2*(KernelMass.factor k+waste k),by positivity,?_⟩
  filter_upwards [h,eventually_rate] with d hd ht
  intro P hP h1
  obtain ⟨hi,hb⟩ := hd P hP h1
  exact entropy_lower hk hP h1 (by have := ht.1; omega) ht.2.1 (measurable_detector d) hi hb

end BlockMax
