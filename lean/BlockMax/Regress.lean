-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Definitions

@[expose] public section
noncomputable section
namespace BlockMax.Regress

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {D : Matrix ι ι ℝ} {Ω : Matrix κ κ ℝ}

omit [Fintype ι] in
/-- A positive definite matrix remains positive definite under the covariance update. -/
theorem woodbury_posDef (hD : D.PosDef) (hΩ : Ω.PosDef) (Z : Matrix ι κ ℝ) :
    (D + Z * Ω * Zᵀ).PosDef := by
  apply hD.add_posSemidef
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hΩ.posSemidef.mul_mul_conjTranspose_same Z

variable [DecidableEq ι]

/-- Expansion of a translated inverse quadratic form. -/
theorem inv_quad_sub_mulVec (hD : D.PosDef) (u v : ι → ℝ) :
    (u - D *ᵥ v) ⬝ᵥ (D⁻¹ *ᵥ (u - D *ᵥ v)) =
      u ⬝ᵥ (D⁻¹ *ᵥ u) - 2 * (u ⬝ᵥ v) + (D *ᵥ v) ⬝ᵥ v := by
  have hv : D⁻¹ *ᵥ (D *ᵥ v) = v := by
    rw [mulVec_mulVec, D.nonsing_inv_mul (D.isUnit_iff_isUnit_det.mp hD.isUnit),
      one_mulVec]
  have hcross := dotProduct_transpose_mulVec D⁻¹ (D *ᵥ v) u
  rw [hD.inv.isHermitian.isSymm.eq, hv] at hcross
  rw [mulVec_sub, hv, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross]
  ring

variable [DecidableEq κ]

/-- The optimal residual and the exact decomposition of the excess cost into two squares. -/
theorem woodbury_completion (hD : D.PosDef) (hΩ : Ω.PosDef)
    (Z : Matrix ι κ ℝ) (t : ι → ℝ) :
    let M := D + Z * Ω * Zᵀ
    let x := M⁻¹ *ᵥ t
    t - Z *ᵥ (Ω *ᵥ (Zᵀ *ᵥ x)) = D *ᵥ x ∧
      ∀ h : κ → ℝ,
        let u := h - Ω *ᵥ (Zᵀ *ᵥ x)
        let v := t - Z *ᵥ h - D *ᵥ x
        h ⬝ᵥ (Ω⁻¹ *ᵥ h) + (t - Z *ᵥ h) ⬝ᵥ (D⁻¹ *ᵥ (t - Z *ᵥ h)) =
          t ⬝ᵥ x + (u ⬝ᵥ (Ω⁻¹ *ᵥ u) + v ⬝ᵥ (D⁻¹ *ᵥ v)) := by
  intro M x
  have hM : M.PosDef := woodbury_posDef hD hΩ Z
  have hx : M *ᵥ x = t := by
    change M *ᵥ (M⁻¹ *ᵥ t) = t
    rw [mulVec_mulVec, M.mul_nonsing_inv (M.isUnit_iff_isUnit_det.mp hM.isUnit),
      one_mulVec]
  have hsplit : D *ᵥ x + Z *ᵥ (Ω *ᵥ (Zᵀ *ᵥ x)) = t := by
    simpa only [M, add_mulVec, ← mulVec_mulVec] using hx
  refine ⟨sub_eq_iff_eq_add.mpr hsplit.symm, ?_⟩
  intro h u v
  have henergy :
      (D *ᵥ x) ⬝ᵥ x + (Ω *ᵥ (Zᵀ *ᵥ x)) ⬝ᵥ (Zᵀ *ᵥ x) = t ⬝ᵥ x := by
    rw [dotProduct_transpose_mulVec, dotProduct_comm x, ← add_dotProduct, hsplit]
  have hcross : h ⬝ᵥ (Zᵀ *ᵥ x) = (Z *ᵥ h) ⬝ᵥ x := by
    rw [dotProduct_transpose_mulVec, dotProduct_comm]
  dsimp only [u, v]
  rw [inv_quad_sub_mulVec hΩ h (Zᵀ *ᵥ x),
    inv_quad_sub_mulVec hD (t - Z *ᵥ h) x,
    sub_dotProduct t (Z *ᵥ h) x, hcross, ← henergy]
  ring

/-- The Woodbury quadratic bound holds for every choice of the auxiliary vector. -/
theorem woodbury_le (hD : D.PosDef) (hΩ : Ω.PosDef)
    (Z : Matrix ι κ ℝ) (t : ι → ℝ) (h : κ → ℝ) :
    t ⬝ᵥ ((D + Z * Ω * Zᵀ)⁻¹ *ᵥ t) ≤
      h ⬝ᵥ (Ω⁻¹ *ᵥ h) + (t - Z *ᵥ h) ⬝ᵥ (D⁻¹ *ᵥ (t - Z *ᵥ h)) := by
  let x := (D + Z * Ω * Zᵀ)⁻¹ *ᵥ t
  rw [(woodbury_completion hD hΩ Z t).2 h]
  refine le_add_of_nonneg_right (add_nonneg ?_ ?_)
  · simpa only [star_trivial] using
      hΩ.inv.posSemidef.dotProduct_mulVec_nonneg (h - Ω *ᵥ (Zᵀ *ᵥ x))
  · simpa only [star_trivial] using
      hD.inv.posSemidef.dotProduct_mulVec_nonneg (t - Z *ᵥ h - D *ᵥ x)

/-- The Woodbury bound is attained by the auxiliary vector `Ω Zᵀ M⁻¹ t`. -/
theorem woodbury_attained (hD : D.PosDef) (hΩ : Ω.PosDef)
    (Z : Matrix ι κ ℝ) (t : ι → ℝ) :
    ∃ h : κ → ℝ, t ⬝ᵥ ((D + Z * Ω * Zᵀ)⁻¹ *ᵥ t) =
      h ⬝ᵥ (Ω⁻¹ *ᵥ h) + (t - Z *ᵥ h) ⬝ᵥ (D⁻¹ *ᵥ (t - Z *ᵥ h)) := by
  obtain ⟨hr, hsq⟩ := woodbury_completion hD hΩ Z t
  refine ⟨Ω *ᵥ (Zᵀ *ᵥ ((D + Z * Ω * Zᵀ)⁻¹ *ᵥ t)), ?_⟩
  rw [hsq, hr]
  simp only [sub_self, zero_dotProduct, add_zero]

end BlockMax.Regress
