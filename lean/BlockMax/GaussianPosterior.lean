-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Gaussian
public import BlockMax.Ridge

@[expose] public section
noncomputable section

open MeasureTheory Matrix
open scoped Real ENNReal
namespace BlockMax.Gaussian
variable {k : ℕ} {G : Matrix (Fin k) (Fin k) ℝ} {t : ℝ}

def energy (G : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) (a b x : Radii k) :=
  Ridge.quad G (x-a) + t * ∑ i, (x i - b i)^2

def precision (G : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) := G⁻¹ + t • (1 : Matrix (Fin k) (Fin k) ℝ)

lemma precision_pos (hG : G.PosDef) (ht : 0 < t) : (precision G t).PosDef :=
  hG.inv.add (PosDef.one.smul ht)

lemma precision_det (hG : G.PosDef) (ht : 0 < t) :
    (precision G t)⁻¹.det = G.det / (1 + t • G).det := by
  have hM := precision_pos hG ht
  have h := mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne')
  have he : G * precision G t = 1 + t • G := by
    rw [precision,Matrix.mul_add,h,Matrix.mul_smul,mul_one]
  rw [← he,det_mul,det_nonsing_inv,Ring.inverse_eq_inv]
  field_simp [hG.det_pos.ne']

/-- Completing the square leaves a nonnegative constant. -/
lemma complete (hG : G.PosDef) (ht : 0 < t) (a b : Radii k) :
    ∃ c : Radii k, ∀ x, (x-c) ⬝ᵥ (precision G t *ᵥ (x-c)) ≤ energy G t a b x := by
  let M := precision G t
  let u := G⁻¹ *ᵥ a + t • b
  let c := M⁻¹ *ᵥ u
  have hM : M.PosDef := precision_pos hG ht
  have hc : M *ᵥ c = u := by
    unfold c
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),one_mulVec]
  have hcross (x) : a ⬝ᵥ (G⁻¹ *ᵥ x) = x ⬝ᵥ (G⁻¹ *ᵥ a) := by
    rw [← hG.inv.isHermitian.isSymm.eq, dotProduct_transpose_mulVec,dotProduct_comm]
    rw [hG.inv.isHermitian.isSymm.eq]
    exact dotProduct_comm _ _
  have he (x : Radii k) : energy G t a b x =
      x ⬝ᵥ (M *ᵥ x) - 2*(x ⬝ᵥ u) + (Ridge.quad G a + t*(b ⬝ᵥ b)) := by
    have hh : (∑ i, (x i - b i)^2) = (x-b) ⬝ᵥ (x-b) := by simp [dotProduct,sq]
    rw [energy,hh]
    simp only [Ridge.quad, M, precision, u, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec,Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_add,
      dotProduct_smul,smul_eq_mul]
    rw [hcross x,dotProduct_comm b x]
    ring
  refine ⟨c,fun x => ?_⟩
  have h0 : 0 ≤ energy G t a b c :=
    add_nonneg (Ridge.nn hG _) (mul_nonneg ht.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [he,hc] at h0
  have hs : c ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ u := by
    rw [← hM.isHermitian.isSymm.eq,dotProduct_transpose_mulVec,hc,dotProduct_comm]
  change (x-c) ⬝ᵥ (M *ᵥ (x-c)) ≤ _
  rw [he,Matrix.mulVec_sub,hc,sub_dotProduct,dotProduct_sub,dotProduct_sub,hs]
  linarith only [h0]

def kernelCost (G : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) (a b x : Radii k) :=
  Real.log (1+t • G).det / 2 - energy G t a b x / 2

/-- A Gaussian penalty centered at the true mean controls every translate
of the observation kernel with the exact regularized determinant. -/
theorem score_le (hG : G.PosDef) (ht : 0 < t) (a b : Radii k) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (kernelCost G t a b x))) ≤
      ENNReal.ofReal (Real.sqrt G.det * Real.sqrt (2*π) ^ k) := by
  obtain ⟨c,hc⟩ := complete hG ht a b
  let M := precision G t
  have hM : M.PosDef := precision_pos hG ht
  have hG' := (Ridge.ridge_pos hG ht).det_pos
  let C := Real.sqrt G.det * Real.sqrt (2*π) ^ k
  have hC : 0 < C := by have := hG.det_pos; unfold C; positivity
  have he (x) : kernelCost G t a b x ≤ Real.log C - price M⁻¹ c x := by
    have h0 : 0 < Real.sqrt (2*π) := by positivity
    have hl : Real.log C = Real.log G.det / 2 + k * Real.log (Real.sqrt (2*π)) := by
      unfold C
      rw [Real.log_mul (Real.sqrt_pos.mpr hG.det_pos).ne' (by positivity),Real.log_pow,
        Real.log_sqrt hG.det_pos.le]
    rw [kernelCost,hl,price,exponent,Matrix.nonsing_inv_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),show M⁻¹.det = _ from precision_det hG ht,
      Real.log_div hG.det_pos.ne' hG'.ne']
    unfold M
    linarith only [hc x]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-price M⁻¹ c x)) := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.ofReal_mul hC.le]
      refine ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr (he x)).trans_eq ?_)
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hC]
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,norm_price_nn hM.inv,mul_one]

end BlockMax.Gaussian
