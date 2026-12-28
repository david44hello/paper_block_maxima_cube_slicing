-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Regress
import all BlockMax.PivotFiber

/-!
# Deterministic bounds for conditional covariance matrices

Version 1.00. Log determinant comparisons for a rectangular observation and
a positive definite covariance update, with a trace bound for the observation.
-/

@[expose] public section
noncomputable section
namespace BlockMax.ConditionalDet

open Matrix
open Real (log)
open scoped MatrixOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {P D : Matrix ι ι ℝ} {W : Matrix κ κ ℝ} {t : ℝ}

/-- Transport the tangent bound for positive definite matrices to any finite index type. -/
private theorem logdet_tangent (hP : P.PosDef) (hD : D.PosDef) :
    log D.det - log P.det ≤ (P⁻¹ * D).trace - Fintype.card ι := by
  let e := (Fintype.equivFin ι).symm
  have h := PivotFiber.logdet_tangent (hP.submatrix e.injective) (hD.submatrix e.injective)
  have htr : ((P⁻¹ * D).submatrix e e).trace = (P⁻¹ * D).trace :=
    e.sum_comp (fun i => (P⁻¹ * D) i i)
  rwa [det_submatrix_equiv_self, det_submatrix_equiv_self, inv_submatrix_equiv,
    submatrix_mul_equiv, htr, Fintype.card_fin] at h

/-- Factor out a positive definite matrix on the right of a determinant. -/
private theorem det_one_add_mul (hP : P.PosDef) (A : Matrix ι ι ℝ) :
    (1 + A * P).det = (P⁻¹ + A).det * P.det := by
  rw [← det_mul, Matrix.add_mul, P.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hP.det_pos.ne')]

/-- For positive definite `P,D` with `tr(P⁻¹ D)` at most the dimension, any observation
`B` contributes at most `tr(B D Bᵀ)` to the combined log determinant. -/
theorem logdet_observation_le (hP : P.PosDef) (hD : D.PosDef)
    (htr : (P⁻¹ * D).trace ≤ Fintype.card ι) (B : Matrix κ ι ℝ) :
    log D.det + log (1 + B * P * Bᵀ).det ≤ log P.det + (B * D * Bᵀ).trace := by
  have hGram : (Bᵀ * B).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B
  have hQ := hP.inv.add_posSemidef hGram
  have h := logdet_tangent hQ.inv hD
  rw [det_nonsing_inv, Ring.inverse_eq_inv, Real.log_inv,
    nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ.det_pos.ne'),
    Matrix.add_mul, trace_add, ← trace_mul_cycle B D Bᵀ] at h
  rw [det_one_add_mul_comm (B * P) Bᵀ, ← Matrix.mul_assoc, det_one_add_mul hP,
    Real.log_mul hQ.det_pos.ne' hP.det_pos.ne']
  linarith only [h, htr]

/-- The inverse of a positive scalar shift gives a dimension bound for a PSD matrix. -/
private theorem trace_shift_le_card {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (ht : 0 < t) :
    ((A + t • (1 : Matrix ι ι ℝ))⁻¹ * A).trace ≤ Fintype.card ι := by
  have hM := PosDef.posSemidef_add hA (PosDef.one.smul ht)
  have h := congrArg Matrix.trace (nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne'))
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul,
    smul_eq_mul, trace_one] at h
  exact (le_add_of_nonneg_right (mul_nonneg ht.le hM.inv.posSemidef.trace_nonneg)).trans_eq h

omit [DecidableEq ι] in
/-- With positive definite `P` and arbitrary `B`, the regularized trace is at most
the number of rows of `B`. -/
theorem trace_observation_le_card (hP : P.PosDef) (B : Matrix κ ι ℝ) :
    ((1 + B * P * Bᵀ)⁻¹ * (B * P * Bᵀ)).trace ≤ (Fintype.card κ : ℝ) := by
  have hA : (B * P * Bᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hP.posSemidef.mul_mul_conjTranspose_same B
  rw [add_comm]
  simpa only [one_smul] using trace_shift_le_card hA (show (0 : ℝ) < 1 from zero_lt_one)

/-- The trace of a product of two positive semidefinite matrices is nonnegative. -/
private theorem trace_mul_nonneg (hP : P.PosSemidef) (hD : D.PosSemidef) :
    0 ≤ (P * D).trace := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.nonneg
  rw [hC, star_eq_conjTranspose, ← Matrix.mul_assoc, trace_mul_cycle]
  exact (hP.mul_mul_conjTranspose_same C).trace_nonneg

/-- For positive definite `P` and positive `t`, the shifted inverse costs at most
`1 / t` in trace against any positive semidefinite `D`. -/
private theorem trace_shift_mul_le (hP : P.PosDef) (hD : D.PosSemidef) (ht : 0 < t) :
    ((P + t • (1 : Matrix ι ι ℝ))⁻¹ * D).trace ≤ D.trace / t := by
  have hI : (t • (1 : Matrix ι ι ℝ)).PosDef := PosDef.one.smul ht
  have hdiff : ((t • (1 : Matrix ι ι ℝ))⁻¹ - (P + t • (1 : Matrix ι ι ℝ))⁻¹).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
      (hI.inv.isHermitian.sub (hP.add hI).inv.isHermitian)
    intro x
    rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
    simpa only [transpose_one, Matrix.one_mul, Matrix.mul_one, one_mulVec,
      sub_self, zero_dotProduct, add_zero] using Regress.woodbury_le hP hI 1 x x
  have hinv : (t • (1 : Matrix ι ι ℝ))⁻¹ = t⁻¹ • (1 : Matrix ι ι ℝ) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have h := trace_mul_nonneg hdiff hD
  rwa [Matrix.sub_mul, trace_sub, sub_nonneg, hinv, Matrix.smul_mul,
    Matrix.one_mul, trace_smul, smul_eq_mul, ← div_eq_inv_mul] at h

/-- For positive definite `D,W`, arbitrary `Z` and positive `t`, bound the updated
log determinant by taking the tangent at `W⁻¹ + t • 1` on the column index of `Z`. -/
theorem logdet_update_le (hD : D.PosDef) (hW : W.PosDef) (ht : 0 < t) (Z : Matrix ι κ ℝ) :
    log (D + Z * W * Zᵀ).det ≤ log D.det + log (1 + t • W).det +
      (Zᵀ * D⁻¹ * Z).trace / t := by
  have hX : (Zᵀ * D⁻¹ * Z).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hD.inv.posSemidef.conjTranspose_mul_mul_same Z
  have hN := hW.inv.add_posSemidef hX
  have hM := hW.inv.add (PosDef.one.smul ht)
  have h := logdet_tangent hM hN
  rw [Matrix.mul_add, trace_add] at h
  have hdet : (1 + t • W).det = (W⁻¹ + t • (1 : Matrix κ κ ℝ)).det * W.det := by
    simpa only [Matrix.smul_mul, Matrix.one_mul] using det_one_add_mul hW (t • 1)
  rw [det_add_mul (Z * W) Zᵀ (isUnit_iff_ne_zero.mpr hD.det_pos.ne'),
    ← Matrix.mul_assoc (Zᵀ * D⁻¹) Z W, det_one_add_mul hW, hdet,
    Real.log_mul hD.det_pos.ne' (mul_ne_zero hN.det_pos.ne' hW.det_pos.ne'),
    Real.log_mul hN.det_pos.ne' hW.det_pos.ne', Real.log_mul hM.det_pos.ne' hW.det_pos.ne']
  linarith only [h, trace_shift_le_card hW.inv.posSemidef ht, trace_shift_mul_le hW.inv hX ht]

end BlockMax.ConditionalDet
