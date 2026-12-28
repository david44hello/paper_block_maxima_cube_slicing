-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.DensityScale
import all BlockMax.AdaptedDet

@[expose] public section
noncomputable section

open Matrix Module MeasureTheory
namespace BlockMax.HighLevel
open AdaptedDet FaceScale
variable {k d : ℕ} {P : Set (Radii k)}

def densityBound (k : ℕ) : ℝ :=
  Real.sqrt (dualBound k ^ k) / (((k:ℝ)+1)⁻¹ ^ k * Real.exp (-1))

theorem densityBound_pos (k : ℕ) : 0 < densityBound k := by
  unfold densityBound dualBound
  positivity

private lemma jac_dual (b : Basis (Fin k) ℝ (Radii k)) :
    jac b * |(AdaptedDet.dual b).det| = 1 := by
  have h : b.equivFun.symm.toLinearMap.comp (AdaptedDet.dual b).mulVecLin = LinearMap.id := by
    ext x
    simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,mulVecLin_apply,
      dual_mulVec,LinearEquiv.symm_apply_apply,LinearMap.id_apply]
  have hu := congrArg LinearMap.det h
  rw [LinearMap.det_comp,det_mulVecLin,LinearMap.det_id] at hu
  rw [jac,← abs_mul,hu,abs_one]

lemma cov_order (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d)
    (b : Basis (Fin k) ℝ (Radii k)) (hu : ∀ r ∈ region P d, ∀ i, |coeff b i (r-1)| ≤ 1) :
    Real.sqrt (gamma P d).det ≤ jac b * Real.sqrt (dualBound k ^ k) := by
  let E := AdaptedDet.dual b
  let M := E * gamma P d * Eᵀ
  have hΓ := gamma_positive hP (show 0 < d by omega)
  have hm : M.PosDef := by
    have h := hΓ.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit (dual_unit b))
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hb : 0 < dualBound k := by unfold dualBound; positivity
  have hdiag (i) : M i i ≤ dualBound k := by
    unfold M
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    exact coordinate_variance hP h1 hd b hu i
  have hle : M.det ≤ dualBound k ^ k := by
    apply (Real.log_le_log_iff hm.det_pos (pow_pos hb k)).mp
    rw [Real.log_pow]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      log_det_le_sum_log hm (a := fun _ => dualBound k) (fun _ => hb) hdiag
  have he : Real.sqrt M.det = |E.det| * Real.sqrt (gamma P d).det := by
    rw [show M.det = E.det^2 * (gamma P d).det by
      unfold M; rw [det_mul,det_mul,det_transpose]; ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (jac_pos b).le)
  rw [he,← mul_assoc,jac_dual,one_mul]

/-- For every admissible constraint set normalized at one, the maximum
unnormalized density is one and the normalizing integral controls the
covariance determinant. The constant depends on the block count alone. -/
theorem volume_cov (hk : 1 ≤ k) (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d) :
    Real.sqrt (gamma P d).det ≤
      densityBound k * (∫ r in P, RadialLaw.weight (equal k d) r) := by
  obtain ⟨b,hb,hu⟩ := basis hP h1 hk hd
  refine (cov_order hP h1 hd b hu).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (inner_mass hP h1 hd b hb) (densityBound_pos k).le)
  unfold densityBound
  exact le_of_eq (by field_simp)

end BlockMax.HighLevel
