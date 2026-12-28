-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.GaussianPosterior
public import BlockMax.PairLaw
import all BlockMax.ConditionalDet

@[expose] public section
noncomputable section

open MeasureTheory Matrix Set Filter
open scoped ENNReal Real
namespace BlockMax.Gaussian
variable {k : ℕ} {G M : Matrix (Fin k) (Fin k) ℝ} {t : ℝ}

/-- Order of log determinants on positive definite matrices from the tangent
inequality and nonnegativity of the trace of a product. -/
lemma log_mono (hG : G.PosDef) (hM : M.PosDef) (hd : (M-G).PosSemidef) :
    Real.log G.det ≤ Real.log M.det := by
  have h := ConditionalDet.logdet_tangent hM hG
  have e := ConditionalDet.trace_mul_nonneg hM.inv.posSemidef hd
  rw [Matrix.mul_sub,trace_sub,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),
    trace_one] at e
  linarith only [h,e]

def hidden (G M : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) (x : Radii k) :=
  (Real.log (1+t • G).det - Real.log M.det - Ridge.quad G x - t * Ridge.quad M x)/2

theorem hidden_score (hG : G.PosDef) (hM : M.PosDef) (hd : (M-1).PosSemidef)
    (ht : 0 < t) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (hidden G M t x))) ≤
      ENNReal.ofReal (Real.sqrt G.det * Real.sqrt (2*π) ^ k) := by
  let H := G⁻¹ + t • M⁻¹
  let C := Real.sqrt G.det * Real.sqrt (2*π) ^ k
  have hH : H.PosDef := hG.inv.add (hM.inv.smul ht)
  have hc : 0 < C := by unfold C; have := hG.det_pos; positivity
  have hN := hM.add (hG.smul ht)
  have hdet : G * H * M = M + t • G := by
    unfold H
    rw [Matrix.mul_add,mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne'),
      Matrix.mul_smul,Matrix.add_mul,one_mul,Matrix.smul_mul,Matrix.mul_assoc,
      nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),mul_one]
  have hlog := log_mono (Ridge.ridge_pos hG ht) hN
    (by rw [add_sub_add_right_eq_sub]; exact hd)
  rw [← hdet,det_mul,det_mul, Real.log_mul (mul_ne_zero hG.det_pos.ne' hH.det_pos.ne') hM.det_pos.ne',
    Real.log_mul hG.det_pos.ne' hH.det_pos.ne'] at hlog
  have he (x) : hidden G M t x ≤ Real.log C - price H⁻¹ 0 x := by
    have hl : Real.log C = Real.log G.det / 2 + k * Real.log (Real.sqrt (2*π)) := by
      unfold C
      rw [Real.log_mul (Real.sqrt_pos.mpr hG.det_pos).ne' (by positivity),
        Real.log_pow,Real.log_sqrt hG.det_pos.le]
    rw [hidden,hl,price,exponent,Matrix.nonsing_inv_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),sub_zero,det_nonsing_inv,
      Ring.inverse_eq_inv,Real.log_inv]
    have hq : x ⬝ᵥ (H *ᵥ x) = Ridge.quad G x + t * Ridge.quad M x := by
      rw [Ridge.quad,Ridge.quad,show H = G⁻¹ + t • M⁻¹ from rfl,
        add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
    rw [hq]
    linarith only [hlog]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-price H⁻¹ 0 x)) := by
      refine lintegral_mono fun x => ?_
      dsimp only
      rw [← ENNReal.ofReal_mul hc.le]
      refine ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr (he x)).trans_eq ?_)
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hc]
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,norm_price_nn hH.inv,mul_one]

open PairLaw

def jointCost (G M : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) (a b : Radii k) (r s : Radii k) :=
  (energy G t a b (mid (r,s)) + Ridge.quad G (dif (r,s)) +
    t * Ridge.quad M (dif (r,s)) + Real.log M.det) / 2

lemma joint_identity (a b : Radii k) (p : Pair (Fin k)) :
    Real.log (1+t • G).det - jointCost G M t a b p.1 p.2 =
      kernelCost G t a b (mid p) + hidden G M t (dif p) := by
  rw [jointCost,kernelCost,hidden]
  ring

lemma continuous_joint (G M : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) (a b : Radii k) :
    Continuous (Function.uncurry (jointCost G M t a b)) := by
  change Continuous (fun p : Pair (Fin k) => jointCost G M t a b p.1 p.2)
  unfold jointCost energy mid dif Ridge.quad mulVec dotProduct
  fun_prop

theorem joint_score (hG : G.PosDef) (hM : M.PosDef) (hd : (M-1).PosSemidef) (ht : 0 < t)
    (a b : Radii k) :
    (∫⁻ s, ∫⁻ r, ENNReal.ofReal (Real.exp (Real.log (1+t • G).det - jointCost G M t a b r s))) ≤
      ENNReal.ofReal ((2:ℝ)^k) * ENNReal.ofReal (Real.sqrt G.det * Real.sqrt (2*π) ^ k)^2 := by
  let F := fun p : Pair (Fin k) =>
    ENNReal.ofReal (Real.exp (Real.log (1+t • G).det - jointCost G M t a b p.1 p.2))
  have hf : Measurable F :=
    (measurable_const.sub (continuous_joint G M t a b).measurable).exp.ennreal_ofReal
  rw [← lintegral_prod_symm F hf.aemeasurable,MidpointLaw.lintegral_midpoint_change hf,
    Fintype.card_fin,sq]
  refine mul_le_mul_right ?_ _
  let u := fun x => ENNReal.ofReal (Real.exp (kernelCost G t a b x))
  let v := fun x => ENNReal.ofReal (Real.exp (hidden G M t x))
  have he (x y) : F (x+y,x-y) = u x * v y := by
    have h : split (x+y,x-y) = (x,y) := split_join (x,y)
    change ENNReal.ofReal (Real.exp (Real.log (1+t • G).det -
      jointCost G M t a b (x+y) (x-y))) = _
    rw [joint_identity (p := (x+y,x-y)),show mid (x+y,x-y) = x from congrArg Prod.fst h,
      show dif (x+y,x-y) = y from congrArg Prod.snd h,Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [he,show ∀ x, (∫⁻ y, u x * v y) = u x * ∫⁻ y, v y from
    fun x => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hv := hidden_score hG hM hd ht
  rw [lintegral_mul_const' _ _ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv)]
  exact mul_le_mul' (score_le hG ht a b) hv

end BlockMax.Gaussian
