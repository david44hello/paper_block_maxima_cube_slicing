-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.ShiftEstimate
public import BlockMax.PairAverage
public import BlockMax.ObservedLower

@[expose] public section
noncomputable section

open MeasureTheory Filter Matrix Set
namespace BlockMax.ShiftEstimate
open ReadBlock PairLaw FixedRate FixedMoments JointBudget SliceMoment
variable {k d : ℕ} {P : Set (Radii k)}
local notation "dim" => equal k d
local notation "μ" => uniform (body P (equal k d))
local notation "ν" => pairs (body P (equal k d))

def test (d : ℕ) (z : Sample d) :=
  rate d * (((∑ j, coeff d (mid z.2.2 j) * dif z.2.2 j) - Scalar.H z.1 z.2.1)^2 +
    ∑ j, coeff d (mid z.2.2 j)^2 * Scalar.ℓ z.1 z.2.1 (mid z.2.2 j)^2)

lemma test_nonneg (ht : 0 < rate d) (z : Sample d) : 0 ≤ test d z :=
  mul_nonneg ht.le (add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))

lemma measurable_test (d : ℕ) : Measurable (test d) := by
  have hx : Measurable (fun z : Sample d => mid z.2.2) := meas_split.fst.comp measurable_snd.snd
  have hy : Measurable (fun z : Sample d => dif z.2.2) := meas_split.snd.comp measurable_snd.snd
  have hs j := (measurable_pi_apply j).comp hx
  have hc j := (measurable_coeff d).comp (hs j)
  have hh : Measurable (fun z : Sample d => Scalar.H z.1 z.2.1) :=
    (measurable_fst.sub measurable_snd.fst).div_const _
  have hr : Measurable (fun z : Sample d => Scalar.R z.1 z.2.1) :=
    (measurable_fst.add measurable_snd.fst).div_const _
  refine measurable_const.mul (Measurable.add
    (((Finset.measurable_fun_sum _ fun j _ =>
      (hc j).mul ((measurable_pi_apply j).comp hy)).sub hh).pow_const 2) ?_)
  exact Finset.measurable_fun_sum _ fun j _ =>
    ((hc j).pow_const 2).mul (((hr.sub ((hs j).abs.max hh.abs)).posPart).pow_const 2)

def matrix (k d : ℕ) : Observer k d :=
  fun s j a => if a.1 = j then Real.sqrt (rate d) * coeff d (s a) else 0

lemma measurable_matrix (k d : ℕ) : Measurable (matrix k d) := by
  apply Measurable.of_eval_matrix
  intro j a
  by_cases h : a.1 = j
  · simp only [matrix,ite_eq_left h]
    exact measurable_const.mul ((measurable_coeff _).comp (measurable_pi_apply _))
  · simp only [matrix,ite_eq_right h]
    exact measurable_const

lemma action (p : Pair (Coord dim)) (i : Fin k) :
    (matrix k d (mid p) *ᵥ dif p) i =
    Real.sqrt (rate d) * ∑ j : Fin d, coeff d (mid p ⟨i,j⟩) * dif p ⟨i,j⟩ := by
  rw [mulVec,dotProduct,Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp only [matrix,ite_true,mul_assoc,← Finset.mul_sum]
    rfl
  · intro j _ h
    simp [matrix,h]
  · simp

lemma width (ht : 0 < rate d) (P : Set (Radii k)) (p : Pair (Coord dim)) (i : Fin k) :
    (∑ a : Coord dim, matrix k d (mid p) i a ^ 2 *
      Scalar.ℓ (permitted P a.1 p.1) (permitted P a.1 p.2) (mid p a)^2) =
    rate d * ∑ j : Fin d, coeff d (mid p ⟨i,j⟩)^2 *
      Scalar.ℓ (permitted P i p.1) (permitted P i p.2) (mid p ⟨i,j⟩)^2 := by
  rw [Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp only [matrix,ite_true,mul_pow,Real.sq_sqrt ht.le,mul_assoc,← Finset.mul_sum]
    rfl
  · intro j _ h
    simp [matrix,h]
  · simp


def gap (P : Set (Radii k)) (d : ℕ) (i : Fin k) (x : Point (equal k d)) :=
  (permitted P i x - radius x i)^2

def charge (P : Set (Radii k)) (d : ℕ) (i : Fin k) (p : Pair (Coord (equal k d))) :=
  2 * test d (sample P d i p) + rate d * (gap P d i p.1 + gap P d i p.2)

private lemma scalar_charge (b c r s t : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    ((r-s)/2 - t)^2 + w ≤ 2*((t - (b-c)/2)^2 + w) + ((b-r)^2 + (c-s)^2) := by
  linarith only [sq_nonneg ((b-r)+(c-s)), sq_nonneg (t-(b-c)/2-((b-r)-(c-s))/2),hw]

lemma charge_le (ht : 0 < rate d) (P : Set (Radii k)) (p : Pair (Coord dim)) :
    residual d (matrix k d) p + costWidth P (matrix k d) p ≤ ∑ i, charge P d i p := by
  rw [JointBudget.residual,costWidth,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,action,width ht,← mul_sub,mul_pow,Real.sq_sqrt ht.le]
  let b := permitted P i p.1
  let c := permitted P i p.2
  let S := ∑ j : Fin d, coeff d (mid p ⟨i,j⟩) * dif p ⟨i,j⟩
  let W := ∑ j : Fin d, coeff d (mid p ⟨i,j⟩)^2 * Scalar.ℓ b c (mid p ⟨i,j⟩)^2
  have hw : 0 ≤ W := Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have he : dif (radius p.1,radius p.2) i = (radius p.1 i - radius p.2 i)/2 := by
    simp [dif,div_eq_mul_inv,mul_comm]
  rw [he]
  change rate d * (((radius p.1 i - radius p.2 i)/2-S)^2) + rate d * W ≤
    2 * (rate d * ((S-(b-c)/2)^2+W)) + rate d * ((b-radius p.1 i)^2+(c-radius p.2 i)^2)
  linarith only [mul_le_mul_of_nonneg_left
    (scalar_charge b c (radius p.1 i) (radius p.2 i) S hw) ht.le]

lemma measurable_residual {B : Observer k d} (hB : Measurable B) :
    Measurable (residual d B) := by
  have hr := (continuous_radius (m := dim)).measurable
  have hz : Measurable (fun p : Pair (Coord dim) => dif (radius p.1,radius p.2)) :=
    meas_split.snd.comp ((hr.comp measurable_fst).prodMk (hr.comp measurable_snd))
  have hx := ((measurable_const (a := Real.sqrt (rate d))).smul hz).sub
    (RandomMatrix.action (hB.comp meas_split.fst) meas_split.snd)
  exact Finset.measurable_fun_sum _ fun i _ => ((measurable_pi_apply i).comp hx).pow_const 2


lemma mean_charge (hP : Admissible P) (h1 : AtOne P)
    (hd : 2 ≤ d) (ht : 0 < rate d) (i : Fin k) {C : ℝ} (hC : 0 < C)
    (he : ∀ b c : ℝ, 0 < b → b ≤ k → 0 < c → c ≤ k →
      rate d * (∫ p,
        ((∑ j, coeff d (mid p j) * dif p j) - Scalar.H b c) ^ 2 +
          ∑ j, coeff d (mid p j) ^ 2 * Scalar.ℓ b c (mid p j) ^ 2
        ∂(uniform (ConditionalCube.cube d b)).prod (uniform (ConditionalCube.cube d c))) ≤
      C * allowance d b c) :
    Integrable (charge P d i) ν ∧
    (∫ p, charge P d i p ∂ν) ≤ 2 * (C * ReadBlock.budget k) + 4 * (k:ℝ)^2 := by
  have hd' : 0 < d := by omega
  let _ := hP.uniform_probability (m := dim) (fun _ => hd')
  obtain ⟨hi,hu⟩ := pair_average hP h1 hd i (measurable_test d) (test_nonneg ht)
    hC.le 0 0 (by
      intro b c hb hb' hc hc'
      refine ⟨(integrable_shift d hb hc).const_mul _,?_⟩
      simp only [test,integral_const_mul,zero_mul,add_zero]
      exact he _ _ hb hb' hc hc')
  simp only [zero_mul,add_zero] at hu
  let f := gap P d i
  have hf : Integrable f μ := integrable_gap_pow hP h1 i 2
  have hg : Integrable (fun p : Pair (Coord dim) => f p.1 + f p.2) ν :=
    (hf.comp_fst μ).add (hf.comp_snd μ)
  have hc : rate d * (∫ x, f x ∂μ) ≤ 2 * (k:ℝ)^2 := by
    refine (mul_le_mul (rate_le d) (gap_sq_le hP h1 hd' i)
      (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).trans_eq ?_
    rw [mul_div_cancel₀ _ (by positivity)]
  have hprod : (∫ p, f p.1 + f p.2 ∂ν) = 2 * ∫ x, f x ∂μ := by
    rw [pairs,integral_add (hf.comp_fst μ) (hf.comp_snd μ),integral_fun_fst f,integral_fun_snd f,
      probReal_univ,one_smul,two_mul]
  refine ⟨(hi.const_mul _).add (hg.const_mul _),?_⟩
  change (∫ p, 2 * test d (sample P d i p) + rate d * (f p.1 + f p.2) ∂ν) ≤ _
  rw [integral_add (hi.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul,hprod]
  linarith only [hc,hu]

/-- The block-supported observer simultaneously controls both penalties
under the full body law, uniformly at fixed block count. -/
theorem original : SliceMoment.ShiftEstimate := by
  intro k hk
  obtain ⟨C,hC,he⟩ := shift_bound k
  have hb := budget_pos k
  refine ⟨1 + k * (2 * (C * ReadBlock.budget k) + 4 * (k:ℝ)^2),by positivity,?_⟩
  filter_upwards [he,eventually_rate] with d ha ht
  intro P hP h1
  have hdim : 2 ≤ d := by have := ht.1; omega
  have hu i := mean_charge hP h1 hdim ht.2.1 i hC ha
  have hi i (_ : i ∈ Finset.univ) := (hu i).1
  have hg := integrable_finsetSum _ hi
  have hm := measurable_matrix k d
  have h (p) := charge_le ht.2.1 P p
  have hw (p) : 0 ≤ costWidth P (matrix k d) p :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hr (p) : 0 ≤ residual d (matrix k d) p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR := hg.mono' (measurable_residual hm).aestronglyMeasurable (ae_of_all _ fun p =>
    (Real.norm_of_nonneg (hr p)).le.trans ((le_add_of_nonneg_right (hw p)).trans (h p)))
  have hW := hg.mono' (measurable_costWidth hP hm).aestronglyMeasurable (ae_of_all _ fun p =>
    (Real.norm_of_nonneg (hw p)).le.trans ((le_add_of_nonneg_left (hr p)).trans (h p)))
  refine ⟨matrix k d,hm,hR,hW,?_⟩
  rw [← integral_add hR hW]
  refine (integral_mono (hR.add hW) hg h).trans ?_
  rw [integral_finsetSum _ hi]
  refine (Finset.sum_le_sum fun i _ => (hu i).2).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_add_of_nonneg_left zero_le_one


/-- The lower estimate for the expected log determinant of the
conditional covariance holds without any distributional hypotheses. -/
theorem pivot_lower (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ P : Set (Radii k), Admissible P → AtOne P →
      signal P d - C ≤ pivotMean (body P (equal k d)) + (Fintype.card (Coord (equal k d)):ℝ) :=
  SliceMoment.lower_of_shift original k hk

end BlockMax.ShiftEstimate
