-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.JointCost

@[expose] public section
noncomputable section

open MeasureTheory Matrix Filter Set
namespace BlockMax.JointBudget
open EntropyTest FixedRate PairLaw Ridge
variable {k d : ℕ} {P : Set (Radii k)}
local notation "dim" => equal k d
local notation "ν" => pairs (body P (equal k d))

lemma weight_mean (hP : Admissible P) (hd : 0 < d) :
    let W := fun p : Pair (Coord dim) => (weight P d p.1 + weight P d p.2)/2
    Integrable W ν ∧ (∫ p, W p ∂ν) = k := by
  have hm : ∀ i, 0 < dim i := fun _ => hd
  let _ := hP.uniform_probability hm
  let μ := uniform (body P dim)
  have hh : Continuous (weight P d) := (quad_cont _).comp (continuous_radius.sub continuous_const)
  have hi : Integrable (weight P d) μ := (hP.continuous_l2 hm hh).integrable one_le_two
  have he : (∫ x, weight P d x ∂μ) = k := by
    unfold weight μ
    rw [trace_mean hP hd,nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (gamma_positive hP hd).det_pos.ne'),trace_one,Fintype.card_fin]
  refine ⟨((hi.comp_fst μ).add (hi.comp_snd μ)).div_const _,?_⟩
  dsimp only
  rw [integral_div,pairs,integral_add (hi.comp_fst μ) (hi.comp_snd μ),integral_fun_fst,
    integral_fun_snd,probReal_univ,one_smul]
  unfold μ at he
  rw [he]
  ring

/-- For a matrix-valued predictor, test both radius sums and differences.
The inequality leaves only the regression residual and an observed quadratic cost. -/
theorem lower (hk : 1 ≤ k) (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d)
    (ht : 0 < rate d) {M : Point dim → Mat k} (hM : ∀ x, (M x).PosDef)
    (hu : ∀ x, (M x-1).PosSemidef) (hm : Measurable M)
    {T : Point dim → Radii k} (hT : Measurable T) (he : Integrable (estLoss d T) ν)
    {B : Point dim → Matrix (Fin k) (Coord dim) ℝ}
    (hr : Integrable (residual d B) ν) (ho : Integrable (observed d M B) ν)
    {A : ℝ} (hA : 2 * midEntropy (body P dim) - (Fintype.card (Coord dim):ℝ) ≤ signal P d + A) :
    signal P d ≤ (∫ p, observed d M B p ∂ν) + k + (∫ p, estLoss d T p ∂ν)/4 +
      2 * (∫ p, residual d B p ∂ν) + A + 2 * (constant k + waste k) := by
  have hd' : 0 < d := by omega
  let W := fun p : Pair (Coord dim) => (weight P d p.1 + weight P d p.2)/2
  let U := fun p => W p + estLoss d T p / 4
  let V := fun p => U p + 2 * residual d B p
  let Y := fun p => V p + observed d M B p
  let R := fun p => cost P d M T (run p)
  obtain ⟨hw,hw'⟩ := weight_mean hP hd'
  have hi : Integrable U ν := hw.add (he.div_const 4)
  have hj : Integrable V ν := hi.add (hr.const_mul 2)
  have hy : Integrable Y ν := hj.add ho
  have hn : ∀ p, 0 ≤ R p := fun _ => cost_nn hP hd' ht hM hu T _
  have hp (p) : 2 * R p ≤ Y p := point P ht hM hu T B p
  have hmR : Measurable R := (measurable_cost P hm hT).comp
    ((continuous_radius.measurable.comp measurable_fst).prodMk
      ((continuous_radius.measurable.comp measurable_snd).prodMk meas_split.fst))
  have hiR : Integrable R ν := by
    refine (hy.div_const 2).mono' hmR.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (hn p)]
    linarith only [hp p]
  have hcost := price_lower hP h1 hd le_rfl (measurable_cost P hm hT)
    (valid hk hP h1 hd ht hM hu T) (ae_of_all _ hn) hiR (by unfold constant; positivity)
  have hupper : 2 * (∫ p,R p ∂ν) ≤ ∫ p,Y p ∂ν := by
    rw [← integral_const_mul]
    exact integral_mono (hiR.const_mul _) hy hp
  unfold Y at hupper
  rw [integral_add hj ho] at hupper
  unfold V at hupper
  rw [integral_add hi (hr.const_mul _),integral_const_mul] at hupper
  unfold U at hupper
  rw [integral_add hw (he.div_const _),integral_div (f := estLoss d T)] at hupper
  rw [hw'] at hupper
  unfold R at hupper
  linarith only [hupper,hcost,hA]

end BlockMax.JointBudget
