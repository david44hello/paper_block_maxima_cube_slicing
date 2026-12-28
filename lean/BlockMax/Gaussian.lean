-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Set Matrix
open scoped Real MatrixOrder ENNReal
namespace BlockMax.Gaussian
variable {n : ℕ}

private def kernel (x : Radii n) : ℝ := Real.exp (-(1 / 2) * (x ⬝ᵥ x))

private theorem kernel_integral (n : ℕ) :
    (∫ x : Radii n, kernel x) = Real.sqrt (2 * π) ^ n := by
  let f (_ : Fin n) (t : ℝ) := Real.exp (-(1 / 2) * t ^ 2)
  have he (x : Radii n) : kernel x = ∏ i, f i (x i) := by
    simp only [kernel, dotProduct, Finset.mul_sum, Real.exp_sum, f, sq]
  have hprod : (∫ x : Radii n, ∏ i, f i (x i)) = ∏ i, ∫ t : ℝ, f i t :=
    integral_fintype_prod_eq_prod f
  simp_rw [he]
  rw [hprod]
  simp only [f, integral_gaussian, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    show π / (1 / 2) = 2 * π by ring]

def exponent (S : Matrix (Fin n) (Fin n) ℝ) (m x : Radii n) : ℝ :=
  -(1 / 2) * ((x - m) ⬝ᵥ S⁻¹ *ᵥ (x - m))

/-- Normalize the Gaussian with mean m and covariance S by whitening. -/
theorem mass {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (m : Radii n) :
    (∫ x, Real.exp (exponent S m x)) = Real.sqrt S.det * Real.sqrt (2 * π) ^ n := by
  let B := CFC.sqrt S⁻¹
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hs : Bᵀ = B := by rw [← conjTranspose_eq_transpose_of_trivial, hB.isHermitian.eq]
  have hBB : B * B = S⁻¹ := CFC.sqrt_mul_sqrt_self _ hS.inv.posSemidef.nonneg
  have hd : B.mulVecLin.det ≠ 0 := by
    rw [det_mulVecLin]
    have hu := hS.inv.isUnit
    rw [← hBB] at hu
    exact ((isUnit_iff_isUnit_det B).mp ((Commute.refl B).isUnit_mul_iff.mp hu).1).ne_zero
  have hv : |B.mulVecLin.det⁻¹| = Real.sqrt S.det := by
    rw [det_mulVecLin, ← Real.sqrt_sq_eq_abs, inv_pow, sq, ← det_mul, hBB,
      det_nonsing_inv, Ring.inverse_eq_inv, inv_inv]
  have he (x : Radii n) : Real.exp (exponent S m x) = kernel (B.mulVecLin (x - m)) := by
    rw [exponent, kernel, mulVecLin_apply, ← hBB, ← mulVec_mulVec, dotProduct_mulVec,
      ← vecMul_transpose, hs]
  have hc : Continuous (kernel (n := n)) := by unfold kernel dotProduct; fun_prop
  simp_rw [he]
  rw [integral_sub_right_eq_self (fun x => kernel (B.mulVecLin x)) m,
    ← integral_map B.mulVecLin.continuous_of_finiteDimensional.measurable.aemeasurable
      hc.aestronglyMeasurable,
    Real.map_linearMap_volume_pi_eq_smul_volume_pi hd, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), hv, smul_eq_mul, kernel_integral]


def price (S : Matrix (Fin n) (Fin n) ℝ) (m x : Radii n) : ℝ :=
  Real.log S.det / 2 + n * Real.log (Real.sqrt (2 * π)) - exponent S m x

theorem norm_price {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (m : Radii n) :
    (∫ x, Real.exp (-price S m x)) = 1 := by
  have hs := hS.det_pos
  have hh : 0 < Real.sqrt (2 * π) := by positivity
  let B := Real.sqrt S.det * Real.sqrt (2 * π) ^ n
  have hb : 0 < B := by unfold B; positivity
  have he : Real.log B = Real.log S.det / 2 + n * Real.log (Real.sqrt (2 * π)) := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_sqrt hs.le,Real.log_pow]
  have h (x) : Real.exp (-price S m x) = Real.exp (exponent S m x) / B := by
    rw [price,← he,neg_sub,Real.exp_sub,Real.exp_log hb]
  simp_rw [h]
  rw [integral_div,mass hS]
  exact div_self hb.ne'

lemma measurable_price (S : Matrix (Fin n) (Fin n) ℝ) (m : Radii n) :
    Continuous (price S m) := by unfold price exponent dotProduct mulVec; fun_prop

/-- For a positive definite regularization, the density associated with
the quadratic price integrates to one, also in dimension zero. -/
theorem norm_price_nn {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (m : Radii n) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-price S m x))) = 1 := by
  have h := norm_price hS m
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero (h.trans_ne one_ne_zero))
    (ae_of_all _ fun _ => (Real.exp_pos _).le),h,ENNReal.ofReal_one]

end BlockMax.Gaussian
