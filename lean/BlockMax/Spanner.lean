-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Definitions

@[expose] public section
noncomputable section

open Matrix Module Set
namespace BlockMax.Spanner
variable {k : ℕ}

/-- A maximum determinant choice of vectors in a compact set spans a
parallelotope that contains the set after allowing both signs. -/
theorem basis (hk : 1 ≤ k) {S : Set (Radii k)} (hS : IsCompact S)
    {c : ℝ} (hc : c ≠ 0) (hbox : ∀ i, Pi.single i c ∈ S) :
    ∃ b : Basis (Fin k) ℝ (Radii k), (∀ i, b i ∈ S) ∧
      ∀ x ∈ S, ∀ i, |b.equivFun x i| ≤ 1 := by
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let T := Set.pi (Set.univ : Set (Fin k)) (fun _ => S)
  have ht : IsCompact T := isCompact_univ_pi fun _ => hS
  let F := fun v : Fin k → Radii k => Matrix.of (fun i j => v j i)
  have hF : Continuous F := by
    unfold F
    exact continuous_matrix fun i j => (continuous_apply i).comp (continuous_apply j)
  have hv : (fun i => Pi.single i c) ∈ T := fun i _ => hbox i
  obtain ⟨v,hv',hmax⟩ := ht.exists_isMaxOn ⟨_,hv⟩ hF.matrix_det.abs.continuousOn
  let A := F v
  have hA : 0 < |A.det| := by
    have he : F (fun i => Pi.single i c) = diagonal (fun _ => c) := by
      ext i j
      simp [F,Pi.single_apply,diagonal_apply]
    refine lt_of_lt_of_le ?_ (hmax hv)
    simp only [he,det_diagonal,Finset.prod_const]
    exact abs_pos.mpr (pow_ne_zero _ hc)
  have hli := linearIndependent_cols_of_det_ne_zero (abs_pos.mp hA)
  have heq : Fintype.card (Fin k) = Module.finrank ℝ (Radii k) := by
    simp [Radii]
  let b := basisOfLinearIndependentOfCardEqFinrank hli heq
  have hb : (b : Fin k → Radii k) = v :=
    coe_basisOfLinearIndependentOfCardEqFinrank hli heq
  refine ⟨b,fun i => by rw [hb]; exact hv' i (mem_univ i),?_⟩
  intro x hx i
  let v' := Function.update v i x
  have hv'' : v' ∈ T := by
    intro j _
    by_cases h : j = i
    · simpa [v',h] using hx
    · simpa [v',h] using hv' j (mem_univ j)
  have hcol : F v' = A.updateCol i x := by
    ext j l
    simp only [F, v', of_apply, updateCol_apply, Function.update_apply,A]
    split <;> rfl
  have hj : |(A.updateCol i x).det| ≤ |A.det| := hcol ▸ (show |(F v').det| ≤ |A.det| from hmax hv'')
  have hlin (y : Radii k) : A *ᵥ y = b.equivFun.symm y := by
    rw [Basis.equivFun_symm_apply]
    ext j
    simp only [hb, A, F, mulVec, dotProduct, of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul,mul_comm]
  have hs : A⁻¹ *ᵥ x = b.equivFun x := by
    calc
      _ = A⁻¹ *ᵥ (A *ᵥ b.equivFun x) := by rw [hlin,LinearEquiv.symm_apply_apply]
      _ = _ := by
        rw [mulVec_mulVec,A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr (abs_pos.mp hA)), one_mulVec]
  have hcr := congrFun (det_smul_inv_mulVec_eq_cramer A x
    (isUnit_iff_ne_zero.mpr (abs_pos.mp hA))) i
  rw [Pi.smul_apply,smul_eq_mul,hs,cramer_apply] at hcr
  rw [← hcr,abs_mul] at hj
  exact le_of_mul_le_mul_left (hj.trans_eq (mul_one _).symm) hA

end BlockMax.Spanner
