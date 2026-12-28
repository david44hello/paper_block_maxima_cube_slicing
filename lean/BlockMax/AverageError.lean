-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.ReadBlock
public import BlockMax.FixedMoments
public import BlockMax.FixedRate

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal
namespace BlockMax.ReadBlock
open PairLaw FixedRate FixedMoments
variable {k d : ℕ} {P : Set (Radii k)}
local notation "dim" => equal k d
local notation "μ" => uniform (body P (equal k d))
local notation "ν" => pairs (body P (equal k d))

def detector (d : ℕ) (s : Point (equal k d)) : Radii k :=
  fun i => 2 * BlockEstimator.estimate d (read i s)

lemma measurable_detector (d : ℕ) : Measurable (detector (k := k) d) :=
  Measurable.of_eval fun i => measurable_const.mul
    ((BlockEstimator.measurable_estimate d).comp (measurable_read i))

def loss (P : Set (Radii k)) (d : ℕ) (i : Fin k) (p : Pair (Coord (equal k d))) :=
  (BlockEstimator.estimate d (read i (mid p)) -
    Scalar.R (permitted P i p.1) (permitted P i p.2))^2

lemma measurable_loss (hP : Admissible P) (d : ℕ) (i : Fin k) : Measurable (loss P d i) := by
  have hw := Independent.measurable_permitted (m := equal k d) hP i
  exact (((BlockEstimator.measurable_estimate d).comp ((measurable_read i).comp meas_split.fst)).sub
    (((hw.comp measurable_fst).add (hw.comp measurable_snd)).div_const _)).pow_const 2

lemma loss_int (hP : Admissible P) (h1 : AtOne P) (hd : 0 < d) (i : Fin k) :
    Integrable (loss P d i) ν := by
  let _ := hP.uniform_probability (m := dim) (fun _ => hd)
  let _ : IsProbabilityMeasure ν := by unfold pairs; infer_instance
  refine Integrable.of_bound (measurable_loss hP _ _).aestronglyMeasurable (((k:ℝ)+2)^2) ?_
  have h := hP.ae_body dim
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with p hp hq
  obtain ⟨hr,hr'⟩ := permitted_bounds hP h1 i hp
  obtain ⟨hs,hs'⟩ := permitted_bounds hP h1 i hq
  have he := BlockEstimator.estimate_mem d (read i (mid p))
  rw [loss,Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
  unfold Scalar.R
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [he.1],by linarith [he.2]⟩) 2

private lemma scalar_nn {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    IsProbabilityMeasure (BlockEstimator.law d b c) := by
  let _ := PairSlice.trapezoid_probability hb hc
  unfold BlockEstimator.law
  infer_instance

/-- Apply the one-block estimate under the resampled cube pair and
integrate the fourth-power penalties over the two original points. -/
theorem block_error (hP : Admissible P) (h1 : AtOne P)
    (hd : 2 ≤ d) (ht : 0 < rate d) {C : ℝ} (hC : 0 < C)
    (he : ∀ b c : ℝ, 0 < b → b ≤ k → 0 < c → c ≤ k →
      rate d * (∫ x, (BlockEstimator.estimate d x - Scalar.R b c)^2 ∂BlockEstimator.law d b c) ≤
      C * (1 + (d:ℝ)^2 * ((b-1)^4 + (c-1)^4))) (i : Fin k) :
    rate d * (∫ p, loss P d i p ∂ν) ≤ C * (1 + 2 * permittedFourthBound k) := by
  have hd' : 0 < d := by omega
  have hm : ∀ i, 0 < dim i := fun _ => hd'
  let _ := hP.uniform_probability hm
  let _ : IsProbabilityMeasure ν := by unfold pairs; infer_instance
  let g := fun z : ℝ × ℝ × (Fin d → ℝ) =>
    ENNReal.ofReal (rate d * (BlockEstimator.estimate d z.2.2 - Scalar.R z.1 z.2.1)^2)
  have hg : Measurable g := by unfold g Scalar.R; fun_prop
  let f := fun x : Point dim => (permitted P i x-1)^4
  have hi : Integrable f μ := integrable_permitted_pow hP h1 i 4
  let U := fun p : Pair (Coord dim) => C * (1+(d:ℝ)^2*(f p.1+f p.2))
  have hU : Integrable U ν := ((integrable_const (1:ℝ)).add
    (((hi.comp_fst μ).add (hi.comp_snd μ)).const_mul ((d:ℝ)^2))).const_mul C
  have h0 : 0 ≤ᵐ[ν] U := ae_of_all _ fun _ => by dsimp [U,f]; positivity
  have hp : ∀ᵐ x ∂μ, 0 < permitted P i x ∧ permitted P i x ≤ k :=
    (Independent.ae_permitted_pos hP (hm i)).and ((hP.ae_body dim).mono
      fun _ hx => (permitted_bounds hP h1 i hx).2)
  have had : rate d * (∫ p, loss P d i p ∂ν) ≤ ∫ p, U p ∂ν := by
    apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae h0)).mp
    have hl : 0 ≤ᵐ[ν] fun p => rate d * loss P d i p :=
      ae_of_all _ fun _ => mul_nonneg ht.le (sq_nonneg _)
    rw [← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal ((loss_int hP h1 hd' i).const_mul _) hl,
      ofReal_integral_eq_lintegral_ofReal hU h0]
    refine le_trans (le_of_eq (conditional hP hm i hg)) ?_
    rw [pairs,lintegral_prod _ hU.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    apply lintegral_mono_ae
    filter_upwards [hp] with x hx
    apply lintegral_mono_ae
    filter_upwards [hp] with y hy
    let b := permitted P i x
    let c := permitted P i y
    let D := BlockEstimator.law d b c
    let _ : IsProbabilityMeasure D := scalar_nn hx.1 hy.1
    let V := fun z => (BlockEstimator.estimate d z - Scalar.R b c)^2
    have hv : Integrable V D := by
      refine Integrable.of_bound (by apply Measurable.aestronglyMeasurable; unfold V; fun_prop)
        (((k:ℝ)+2)^2) ?_
      filter_upwards with z
      have hf := BlockEstimator.estimate_mem d z
      unfold V
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      unfold b c Scalar.R
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
        ⟨by linarith [hf.1,hx.2,hy.2],by linarith [hf.2,hx.1,hy.1,Nat.cast_nonneg (α := ℝ) k]⟩) 2
    change (∫⁻ z, ENNReal.ofReal (rate d * V z) ∂D) ≤ ENNReal.ofReal (U (x,y))
    rw [← ofReal_integral_eq_lintegral_ofReal (hv.const_mul _) (ae_of_all _ fun _ =>
        mul_nonneg ht.le (sq_nonneg _)),integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (he _ _ hx.1 hx.2 hy.1 hy.2)
  refine had.trans ?_
  have hF : Integrable (fun p : Pair (Coord dim) => f p.1 + f p.2) ν :=
    (hi.comp_fst μ).add (hi.comp_snd μ)
  unfold U
  rw [integral_const_mul,integral_add (integrable_const _) (hF.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,pairs,
    integral_add (hi.comp_fst μ) (hi.comp_snd μ),integral_fun_fst f,
    integral_fun_snd f,probReal_univ,one_smul]
  have h4 : (d:ℝ)^2*(∫ x, f x ∂μ) ≤ permittedFourthBound k := permitted_fourth_le hP h1 hd i
  exact mul_le_mul_of_nonneg_left (by linarith only [h4]) hC.le

end BlockMax.ReadBlock
