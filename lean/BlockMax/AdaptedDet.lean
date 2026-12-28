-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.FaceScale
import all BlockMax.PivotFiber
import all BlockMax.ScaleDet

/-!
# Determinant growth in an adapted basis

Version 1.00. Coordinate variance bounds and lower bounds on quadratic forms
give the midpoint log determinant estimate for the two face scales.
-/

@[expose] public section
noncomputable section

namespace BlockMax.AdaptedDet

open Matrix Filter
open Real (log)

variable {k : ℕ}

/-- The dual coordinate functional in standard coordinates. -/
def row (b : Module.Basis (Fin k) ℝ (Radii k)) (i : Fin k) : Radii k :=
  fun j => FaceScale.coeff b i (Pi.single j 1)

/-- Pairing with a dual row extracts the corresponding coefficient in the basis. -/
theorem row_dotProduct (b : Module.Basis (Fin k) ℝ (Radii k)) (i : Fin k) (x : Radii k) :
    row b i ⬝ᵥ x = FaceScale.coeff b i x := by
  rw [dotProduct_comm]
  simpa only [dotProduct, row, Pi.basisFun_repr, Pi.basisFun_apply, map_sum, map_smul,
    smul_eq_mul] using congrArg (FaceScale.coeff b i) ((Pi.basisFun ℝ (Fin k)).sum_repr x)

private def dual (b : Module.Basis (Fin k) ℝ (Radii k)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of (row b)

private theorem dual_mulVec (b : Module.Basis (Fin k) ℝ (Radii k)) (x : Radii k) :
    dual b *ᵥ x = b.equivFun x := by
  funext i
  exact row_dotProduct b i x

private theorem dual_unit (b : Module.Basis (Fin k) ℝ (Radii k)) : IsUnit (dual b) := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y h
  rw [dual_mulVec, dual_mulVec] at h
  exact b.equivFun.injective h

private theorem dual_transpose_dot (b : Module.Basis (Fin k) ℝ (Radii k))
    (v : Radii k) (i : Fin k) : ((dual b)ᵀ *ᵥ v) ⬝ᵥ b i = v i := by
  have h : dual b *ᵥ b i = Pi.single i 1 := by
    rw [dual_mulVec]
    funext j
    simp only [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  rw [mulVec_transpose, ← dotProduct_mulVec, h, dotProduct_single, mul_one]

variable {M : Matrix (Fin k) (Fin k) ℝ}

private theorem congr_form (E P : Matrix (Fin k) (Fin k) ℝ) (v : Radii k) :
    v ⬝ᵥ ((E * P * Eᵀ) *ᵥ v) = (Eᵀ *ᵥ v) ⬝ᵥ (P *ᵥ (Eᵀ *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

/-- A positive diagonal majorant bounds the log determinant by the tangent inequality. -/
private theorem log_det_le_sum_log (hM : M.PosDef) {a : Radii k} (ha : ∀ i, 0 < a i)
    (hdiag : ∀ i, M i i ≤ a i) : log M.det ≤ ∑ i, log (a i) := by
  have hinv : (diagonal a)⁻¹ = diagonal (fun i => (a i)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [diagonal_mul_diagonal]
    simp [fun i => (ha i).ne']
  have ht : ((diagonal a)⁻¹ * M).trace ≤ Fintype.card (Fin k) := by
    rw [hinv]
    have h (i : Fin k) : (a i)⁻¹ * M i i ≤ 1 := by
      rw [inv_mul_le_iff₀ (ha i), mul_one]
      exact hdiag i
    simpa [trace, diagonal_mul] using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  have h := PivotFiber.logdet_tangent (PosDef.diagonal ha) hM
  rw [det_diagonal, Real.log_prod (fun i _ => (ha i).ne')] at h
  exact sub_nonpos.mp (h.trans (sub_nonpos.mpr ht))

/-- Lower bounds for all quadratic forms control the diagonal of the inverse. -/
private theorem sum_log_le_log_det (hM : M.PosDef) {a : Radii k} (ha : ∀ i, 0 < a i)
    (hform : ∀ (v : Radii k) i, a i * (v i) ^ 2 ≤ v ⬝ᵥ (M *ᵥ v)) :
    ∑ i, log (a i) ≤ log M.det := by
  apply PivotFiber.sum_log_le_log_det hM ha
  intro i
  have h := hform (M⁻¹ *ᵥ Pi.single i 1) i
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),
    one_mulVec, dotProduct_single, mul_one, mulVec_single_one] at h
  have h' : a i * (M⁻¹ i i) ^ 2 ≤ M⁻¹ i i := h
  apply le_of_mul_le_mul_left _ (show 0 < M⁻¹ i i from hM.inv.diag_pos)
  linarith only [h']

private theorem self_nonneg (u : Radii k) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

private def lower (c : ℝ) (w : Radii k) : ℝ :=
  min (1 + w ⬝ᵥ w)⁻¹ c

private theorem lower_pos {c : ℝ} (hc : 0 < c) (w : Radii k) : 0 < lower c w :=
  lt_min (inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (self_nonneg w))) hc

/-- Cauchy–Schwarz supplies the identity part of the lower bound in any basis. -/
private theorem lower_dot (c : ℝ) (u w : Radii k) :
    lower c w * (u ⬝ᵥ w) ^ 2 ≤ u ⬝ᵥ u := by
  refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans ?_
  rw [inv_mul_le_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (self_nonneg w))]
  have h : (u ⬝ᵥ w) ^ 2 ≤ (u ⬝ᵥ u) * (w ⬝ᵥ w) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
  rw [mul_comm (1 + _)]
  exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (self_nonneg u))

variable (b : Module.Basis (Fin k) ℝ (Radii k)) {Γ : Matrix (Fin k) (Fin k) ℝ}
  {t c C : ℝ} {s : Radii k}

/-- The coordinate variance upper bounds control the diagonal after changing basis. -/
private theorem upper_diag (ht : 0 ≤ t)
    (hu : ∀ i, row b i ⬝ᵥ (Γ *ᵥ row b i) ≤ C * s i ^ 2) (i : Fin k) :
    (dual b * (1 + t • Γ) * (dual b)ᵀ) i i ≤
      max (row b i ⬝ᵥ row b i) C * (1 + t * s i ^ 2) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  change row b i ⬝ᵥ ((1 + t • Γ) *ᵥ row b i) ≤ _
  rw [add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    mul_add, mul_one]
  refine add_le_add (le_max_left _ _) ((mul_le_mul_of_nonneg_left (hu i) ht).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg ht (sq_nonneg _))

/-- Each lower bound in the original basis becomes a coordinate bound after congruence. -/
private theorem lower_form (ht : 0 ≤ t)
    (hl : ∀ (u : Radii k) i, c * s i ^ 2 * (u ⬝ᵥ b i) ^ 2 ≤ u ⬝ᵥ (Γ *ᵥ u))
    (v : Radii k) (i : Fin k) :
    lower c (b i) * (1 + t * s i ^ 2) * (v i) ^ 2 ≤
      v ⬝ᵥ ((dual b * (1 + t • Γ) * (dual b)ᵀ) *ᵥ v) := by
  rw [congr_form, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, ← dual_transpose_dot b v i, mul_add, mul_one, add_mul]
  refine add_le_add (lower_dot _ _ _) ?_
  rw [mul_left_comm (lower c (b i)), mul_assoc t]
  apply mul_le_mul_of_nonneg_left _ ht
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) (sq_nonneg _)).trans
      (hl _ i)

/-- The change of basis adds a constant independent of the matrix and the scale. -/
private theorem logdet_bounds (hc : 0 < c) (hC : 0 < C) (ht : 0 < t) (hΓ : Γ.PosDef)
    (hu : ∀ i, row b i ⬝ᵥ (Γ *ᵥ row b i) ≤ C * s i ^ 2)
    (hl : ∀ (u : Radii k) i, c * s i ^ 2 * (u ⬝ᵥ b i) ^ 2 ≤ u ⬝ᵥ (Γ *ᵥ u)) :
    (∑ i, log (lower c (b i))) + (∑ i, log (1 + t * s i ^ 2)) ≤
        log (1 + t • Γ).det + 2 * log (dual b).det ∧
      log (1 + t • Γ).det + 2 * log (dual b).det ≤
        (∑ i, log (max (row b i ⬝ᵥ row b i) C)) + ∑ i, log (1 + t * s i ^ 2) := by
  have hP : (1 + t • Γ).PosDef := PosDef.one.add (hΓ.smul ht)
  have hM := hP.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit (dual_unit b))
  rw [conjTranspose_eq_transpose_of_trivial] at hM
  have hE : (dual b).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp (dual_unit b)).ne_zero
  have hdet : log (dual b * (1 + t • Γ) * (dual b)ᵀ).det =
      log (1 + t • Γ).det + 2 * log (dual b).det := by
    rw [det_mul, det_mul, det_transpose, Real.log_mul (mul_ne_zero hE hP.det_pos.ne') hE,
      Real.log_mul hE hP.det_pos.ne']
    ring
  have hw (i : Fin k) : 0 < 1 + t * s i ^ 2 := by positivity
  have hU (i : Fin k) : 0 < max (row b i ⬝ᵥ row b i) C := hC.trans_le (le_max_right _ _)
  have hlo := sum_log_le_log_det hM (fun i => mul_pos (lower_pos hc (b i)) (hw i))
    (lower_form b ht.le hl)
  have hhi := log_det_le_sum_log hM (fun i => mul_pos (hU i) (hw i))
    (upper_diag b ht.le hu)
  simp only [fun i => Real.log_mul (lower_pos hc (b i)).ne' (hw i).ne',
    Finset.sum_add_distrib, hdet] at hlo
  simp only [fun i => Real.log_mul (hU i).ne' (hw i).ne',
    Finset.sum_add_distrib, hdet] at hhi
  exact ⟨hlo, hhi⟩

/-- For large positive dimensions, each face direction contributes one log-log term
and every coordinate contributes a bounded remainder. -/
private theorem sum_log_size_bounds (I : Finset (Fin k)) {d : ℕ} (hd : (0 : ℝ) < d)
    (hlog : 1 ≤ log d) :
    (I.card : ℝ) * log (log d) ≤ ∑ i, log (1 + (d : ℝ) * log d * FaceScale.size I d i ^ 2) ∧
      (∑ i, log (1 + (d : ℝ) * log d * FaceScale.size I d i ^ 2)) ≤
        (k : ℝ) * log (1 + 1) + (I.card : ℝ) * log (log d) := by
  have hterm (i : Fin k) :
      (if i ∈ I then log (log d) else 0) ≤ log (1 + (d : ℝ) * log d * FaceScale.size I d i ^ 2) ∧
      log (1 + (d : ℝ) * log d * FaceScale.size I d i ^ 2) ≤
        log (1 + 1) + (if i ∈ I then log (log d) else 0) := by
    rw [FaceScale.square]
    by_cases hi : i ∈ I
    · simpa only [ite_eq_left hi, Real.log_one, zero_add, one_div] using
        ScaleDet.leading_log_bounds (C := 1) hd hlog zero_lt_one ⟨le_rfl, le_rfl⟩
    · simpa only [ite_eq_right hi, add_zero, one_div] using
        ScaleDet.small_log_bounds (C := 1) (μ := 1 / (d : ℝ) ^ 2) hd
          (Real.log_natCast_nonneg d) (by positivity) le_rfl
  have hlo := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hterm i).1
  have hhi := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hterm i).2
  rw [Finset.sum_ite_mem_eq I (fun _ => log (log d))] at hlo
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem_eq I (fun _ => log (log d))] at hhi
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    And.intro hlo hhi

/-- For fixed positive constants, assume eventual positive definiteness, upper variance
bounds on each dual row and lower bounds on all quadratic forms along each basis vector.
The log determinant at the midpoint scale then differs from the face dimension times
the iterated logarithm by a bounded amount. -/
theorem eventually_logdet_polytope (I : Finset (Fin k)) (Γ : ℕ → Matrix (Fin k) (Fin k) ℝ)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hscale : ∀ᶠ d : ℕ in atTop, (Γ d).PosDef ∧
      (∀ i, row b i ⬝ᵥ (Γ d *ᵥ row b i) ≤ C * FaceScale.size I d i ^ 2) ∧
      ∀ (u : Radii k) (i : Fin k),
        c * FaceScale.size I d i ^ 2 * (u ⬝ᵥ b i) ^ 2 ≤ u ⬝ᵥ (Γ d *ᵥ u)) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ d : ℕ in atTop,
      |log (1 + ((d : ℝ) * log d) • Γ d).det - (I.card : ℝ) * log (log d)| ≤ R := by
  let L := (∑ i, log (lower c (b i))) - 2 * log (dual b).det
  let U := (∑ i, log (max (row b i ⬝ᵥ row b i) C)) + (k : ℝ) * log (1 + 1) -
    2 * log (dual b).det
  refine ⟨max 1 (max (-L) U), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ), hscale] with d hd h
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hx : (0 : ℝ) < d := lt_of_lt_of_le (by norm_num) hd'
  have hlog : 1 ≤ log d :=
    (Real.le_log_iff_exp_le hx).mpr (Real.exp_one_lt_three.le.trans hd')
  obtain ⟨hΓ, hu, hl⟩ := h
  obtain ⟨hlo, hhi⟩ := logdet_bounds b hc hC (mul_pos hx (zero_lt_one.trans_le hlog)) hΓ hu hl
  obtain ⟨hslo, hshi⟩ := sum_log_size_bounds I hx hlog
  apply le_trans _ (le_max_right 1 _)
  refine abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ?_, le_trans ?_ (le_max_right _ _)⟩
  · rw [neg_neg]
    dsimp only [L]
    linarith only [hlo, hslo]
  · dsimp only [U]
    linarith only [hhi, hshi]

end BlockMax.AdaptedDet

end
