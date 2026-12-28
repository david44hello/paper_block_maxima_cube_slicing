-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Definitions

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BlockMax.CubeGap

section Symmetric

variable {ι : Type} [Fintype ι] {a : ι → ℝ}

/-- Lebesgue volume of a symmetric box, with zero factors for nonpositive half-widths. -/
theorem volume_symm (a : ι → ℝ) :
    volume (Icc (-a) a) = ∏ i, ENNReal.ofReal (2 * a i) := by
  simp only [Real.volume_Icc_pi, Pi.neg_apply, sub_neg_eq_add, two_mul]

/-- The volume of a symmetric box with positive half-widths is the product of its lengths. -/
theorem volume_real_symm (ha : ∀ i, 0 < a i) :
    volume.real (Icc (-a) a) = ∏ i, 2 * a i := by
  have h : -a ≤ a := fun i => neg_le_self (ha i).le
  rw [Measure.real, Real.volume_Icc_pi_toReal h]
  simp only [Pi.neg_apply, sub_neg_eq_add, two_mul]

/-- Integration of a product under the uniform law of a box with positive half-widths. -/
theorem integral_prod_symm (ha : ∀ i, 0 < a i) (f : ι → ℝ → ℝ) :
    (∫ x, ∏ i, f i (x i) ∂uniform (Icc (-a) a)) =
      ∏ i, (∫ t in Icc (-(a i)) (a i), f i t) / (2 * a i) := by
  classical
  rw [uniform, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    ← Measure.real, volume_real_symm ha, Finset.prod_div_distrib, div_eq_inv_mul]
  congr 1
  rw [← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ) f

/-- Each coordinate of a uniform box with positive half-widths is uniform on its interval. -/
theorem integral_coord_symm (ha : ∀ i, 0 < a i) (i : ι) (f : ℝ → ℝ) :
    (∫ x, f (x i) ∂uniform (Icc (-a) a)) =
      (∫ t in Icc (-(a i)) (a i), f t) / (2 * a i) := by
  classical
  have h := integral_prod_symm ha (fun j t => if j = i then f t else 1)
  simp only [Fintype.prod_ite_eq'] at h
  rw [h, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    have hj : 0 < 2 * a j := mul_pos (by norm_num) (ha j)
    simp only [ite_eq_right hji, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      Real.volume_Icc, sub_neg_eq_add, ← two_mul, ENNReal.toReal_ofReal hj.le, div_self hj.ne']
  · simp

/-- The identity integrates to zero on a symmetric interval of positive radius. -/
private theorem integral_symm_id {b : ℝ} (hb : 0 < b) :
    (∫ t in Icc (-b) b, t) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hb.le),
    integral_id]
  ring

/-- Every coordinate has mean zero under the uniform law of a positive symmetric box. -/
theorem mean_coord_symm (ha : ∀ i, 0 < a i) (i : ι) :
    (∫ x, x i ∂uniform (Icc (-a) a)) = 0 := by
  rw [integral_coord_symm ha i (fun t => t), integral_symm_id (ha i), zero_div]

/-- With positive half-widths, the second moment is a third of the squared half-width. -/
theorem second_moment_symm (ha : ∀ i, 0 < a i) (i : ι) :
    (∫ x, x i ^ 2 ∂uniform (Icc (-a) a)) = a i ^ 2 / 3 := by
  rw [integral_coord_symm ha i (fun t => t ^ 2), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self (ha i).le), integral_pow]
  have hi := ha i
  norm_num
  field_simp
  ring

/-- Distinct coordinates have zero mixed moment in a positive symmetric box. -/
theorem mixed_moment_symm (ha : ∀ i, 0 < a i) {i j : ι} (hij : i ≠ j) :
    (∫ x, x i * x j ∂uniform (Icc (-a) a)) = 0 := by
  classical
  have h := integral_prod_symm ha
    (fun k t => (if k = i then t else 1) * (if k = j then t else 1))
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq'] at h
  rw [h]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [hij, integral_symm_id (ha i)]

variable [DecidableEq ι]

/-- For positive half-widths, the covariance matrix is diagonal with entries aᵢ² / 3. -/
theorem cov_symm (ha : ∀ i, 0 < a i) :
    cov (Icc (-a) a) = Matrix.diagonal (fun i => a i ^ 2 / 3) := by
  ext i j
  simp only [cov, Matrix.of_apply, covariance, mean_coord_symm ha, sub_zero]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    simpa only [sq] using second_moment_symm ha i
  · rw [Matrix.diagonal_apply_ne _ hij, mixed_moment_symm ha hij]

/-- The determinant for a positive symmetric box is the product of its coordinate variances. -/
theorem det_cov_symm (ha : ∀ i, 0 < a i) :
    (cov (Icc (-a) a)).det = ∏ i, a i ^ 2 / 3 := by
  rw [cov_symm ha, Matrix.det_diagonal]

/-- A box with positive half-widths attains the cube determinant at its own volume. -/
theorem det_cov_symm_volume (ha : ∀ i, 0 < a i) :
    (cov (Icc (-a) a)).det = volume.real (Icc (-a) a) ^ 2 / 12 ^ Fintype.card ι := by
  rw [det_cov_symm ha, volume_real_symm ha, ← Finset.prod_pow,
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => by ring

/-- The logarithmic gap vanishes on every symmetric box with positive half-widths. -/
theorem gap_symm (ha : ∀ i, 0 < a i) : gap (Icc (-a) a) = 0 := by
  have hv : 0 < volume.real (Icc (-a) a) := by
    rw [volume_real_symm ha]
    exact Finset.prod_pos fun i _ => mul_pos (by norm_num) (ha i)
  rw [gap, det_cov_symm_volume ha, Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  norm_num

end Symmetric

section Blocks

variable {k : ℕ} {a : Radii k} {P : Set (Radii k)}

/-- For nonnegative radii, the block constraints are coordinate interval constraints. -/
theorem body_Icc (ha : ∀ i, 0 ≤ a i) (m : Fin k → ℕ) :
    body (Icc 0 a) m = Icc (-(fun c : Coord m => a c.1)) (fun c => a c.1) := by
  ext x
  change (0 ≤ radius x ∧ radius x ≤ a) ↔ _
  have hr (i : Fin k) : radius x i ≤ a i ↔ ∀ j : Fin (m i), |x ⟨i, j⟩| ≤ a i := by
    simp only [radius, pi_norm_le_iff_of_nonneg (ha i), Real.norm_eq_abs]
  constructor
  · rintro ⟨_, hx⟩
    have hb (c : Coord m) := abs_le.mp ((hr c.1).mp (hx c.1) c.2)
    exact ⟨fun c => (hb c).1, fun c => (hb c).2⟩
  · rintro ⟨hl, hu⟩
    exact ⟨fun i => norm_nonneg _, fun i => (hr i).mpr fun j =>
      abs_le.mpr ⟨hl ⟨i, j⟩, hu ⟨i, j⟩⟩⟩

/-- Lebesgue volume of a block box with nonnegative radii, allowing degenerate intervals. -/
theorem volume_body_Icc (ha : ∀ i, 0 ≤ a i) (m : Fin k → ℕ) :
    volume (body (Icc 0 a) m) = ∏ i, ENNReal.ofReal (2 * a i) ^ m i := by
  rw [body_Icc ha, volume_symm, Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- With positive block radii, each side length occurs once per coordinate in the volume. -/
theorem volume_real_body_Icc (ha : ∀ i, 0 < a i) (m : Fin k → ℕ) :
    volume.real (body (Icc 0 a) m) = ∏ i, (2 * a i) ^ m i := by
  rw [body_Icc (fun i => (ha i).le), volume_real_symm (fun c : Coord m => ha c.1),
    Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The covariance for positive block radii repeats the variance within each block. -/
theorem cov_body_Icc (ha : ∀ i, 0 < a i) (m : Fin k → ℕ) :
    cov (body (Icc 0 a) m) = Matrix.diagonal (fun c : Coord m => a c.1 ^ 2 / 3) := by
  rw [body_Icc (fun i => (ha i).le)]
  exact cov_symm (fun c : Coord m => ha c.1)

/-- For positive block radii the covariance determinant factors over blocks. -/
theorem det_cov_body_Icc (ha : ∀ i, 0 < a i) (m : Fin k → ℕ) :
    (cov (body (Icc 0 a) m)).det = ∏ i, (a i ^ 2 / 3) ^ m i := by
  rw [cov_body_Icc ha, Matrix.det_diagonal, Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For a coordinate box the gap is zero for all block sizes, including empty blocks. -/
theorem gap_body_of_box (hP : Box P) (m : Fin k → ℕ) : gap (body P m) = 0 := by
  obtain ⟨a, ha, rfl⟩ := hP
  rw [body_Icc (fun i => (ha i).le)]
  exact gap_symm (fun c : Coord m => ha c.1)

/-- At every feasible radius vector, a box permits its full extent in coordinate i. -/
theorem width_Icc {r : Radii k} (hr : r ∈ Icc 0 a) (i : Fin k) :
    width (Icc 0 a) i r = a i := by
  apply IsGreatest.csSup_eq
  constructor
  · change Function.update r i (a i) ∈ Icc 0 a
    exact ⟨le_update_iff.mpr ⟨(hr.1 i).trans (hr.2 i), fun j _ => hr.1 j⟩,
      update_le_iff.mpr ⟨le_rfl, fun j _ => hr.2 j⟩⟩
  · intro u hu
    change Function.update r i u ∈ Icc 0 a at hu
    exact (update_le_iff.mp hu.2).1

/-- For nonnegative box radii the permitted radius equals the endpoint almost surely. -/
theorem permitted_ae_Icc (ha : ∀ i, 0 ≤ a i) (m : Fin k → ℕ) (i : Fin k) :
    ∀ᵐ x ∂uniform (body (Icc 0 a) m), permitted (Icc 0 a) i x = a i := by
  have hs : MeasurableSet (body (Icc 0 a) m) := by
    rw [body_Icc ha]
    exact measurableSet_Icc
  apply Measure.ae_smul_measure
  exact (ae_restrict_mem hs).mono fun _ hx => width_Icc hx i

/-- Under the uniform law of a positive block box, mean permitted radii equal endpoints. -/
theorem meanWidth_Icc (ha : ∀ i, 0 < a i) (m : Fin k → ℕ) (i : Fin k) :
    meanWidth (Icc 0 a) m i = a i := by
  have hv : 0 < volume.real (body (Icc 0 a) m) := by
    rw [volume_real_body_Icc ha]
    exact Finset.prod_pos fun j _ => pow_pos (mul_pos (by norm_num) (ha j)) _
  have he := permitted_ae_Icc (fun j => (ha j).le) m i
  unfold meanWidth
  refine (integral_congr_ae (g := fun _ => a i) he).trans ?_
  rw [uniform, integral_smul_measure, setIntegral_const, ENNReal.toReal_inv,
    ← Measure.real, smul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hv.ne', one_mul]

/-- Permitted radii have zero variance on coordinate boxes for any block sizes. -/
theorem widthVar_of_box (hP : Box P) (m : Fin k → ℕ) (i : Fin k) :
    widthVar P m i = 0 := by
  obtain ⟨a, ha, rfl⟩ := hP
  rw [widthVar, meanWidth_Icc ha]
  refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [permitted_ae_Icc (fun j => (ha j).le) m i] with x hx
  simp [hx]

/-- The normalized variance vanishes for every block of a coordinate box. -/
theorem v_of_box (hP : Box P) (m : Fin k → ℕ) (i : Fin k) : v P m i = 0 := by
  rw [v, widthVar_of_box hP, zero_div]

/-- For a coordinate box the weighted variance sum vanishes for every weight function. -/
theorem weighted_of_box (hP : Box P) (m : Fin k → ℕ) (w : ℝ → ℝ) :
    weighted P m w = 0 := by
  simp [weighted, v_of_box hP]

end Blocks

end BlockMax.CubeGap
