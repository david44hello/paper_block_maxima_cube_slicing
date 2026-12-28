-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

noncomputable section

namespace BlockMax.PolyFace

open scoped BigOperators

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The transverse norm bound defines a convex sublevel set. -/
theorem convex_transverse_sublevel
    (Q : (Fin k → ℝ) →ₗ[ℝ] E) (C : ℝ) :
    Convex ℝ {r : Fin k → ℝ |
      ‖Q (r - 1)‖ ≤ C * ((k : ℝ) - ∑ i, r i)} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have hshift :
      a • x + b • y - (1 : Fin k → ℝ) =
        a • (x - 1) + b • (y - 1) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  have hsum :
      (∑ i, (a • x + b • y) i) =
        a * (∑ i, x i) + b * (∑ i, y i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
  rw [hshift, map_add, map_smul, map_smul, hsum]
  calc
    ‖a • Q (x - 1) + b • Q (y - 1)‖
        ≤ ‖a • Q (x - 1)‖ + ‖b • Q (y - 1)‖ :=
          norm_add_le _ _
    _ = a * ‖Q (x - 1)‖ + b * ‖Q (y - 1)‖ := by
          simp only [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (C * ((k : ℝ) - ∑ i, x i)) +
          b * (C * ((k : ℝ) - ∑ i, y i)) :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha)
            (mul_le_mul_of_nonneg_left hy hb)
    _ = C * ((a + b) * (k : ℝ) -
          (a * (∑ i, x i) + b * (∑ i, y i))) := by
          ring
    _ = C * ((k : ℝ) -
          (a * (∑ i, x i) + b * (∑ i, y i))) := by
          rw [hab, one_mul]

/-- On a polytope, a linear map vanishing on the translated exposed face
is bounded in norm by a positive constant times the supporting slack. -/
theorem transverse_bound
    (S : Finset (Fin k → ℝ))
    {P : Set (Fin k → ℝ)}
    (hP : P = convexHull ℝ (↑S : Set (Fin k → ℝ)))
    (Q : (Fin k → ℝ) →ₗ[ℝ] E)
    (hsum : ∀ r ∈ P, (∑ i, r i) ≤ (k : ℝ))
    (hface : ∀ r ∈ P, (∑ i, r i) = (k : ℝ) → Q (r - 1) = 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ r ∈ P, ‖Q (r - 1)‖ ≤ C * ((k : ℝ) - ∑ i, r i) := by
  classical
  have hSP : (↑S : Set (Fin k → ℝ)) ⊆ P := by
    rw [hP]
    exact subset_convexHull ℝ _
  let ratio : (Fin k → ℝ) → ℝ :=
    fun r => ‖Q (r - 1)‖ / ((k : ℝ) - ∑ i, r i)
  let T : Finset ℝ := insert 1 (S.image ratio)
  have hone : (1 : ℝ) ∈ T := by
    simp [T]
  let C : ℝ := T.max' ⟨1, hone⟩
  have hC : 0 < C :=
    lt_of_lt_of_le zero_lt_one (Finset.le_max' T 1 hone)
  have hvertices :
      (↑S : Set (Fin k → ℝ)) ⊆
        {r : Fin k → ℝ |
          ‖Q (r - 1)‖ ≤ C * ((k : ℝ) - ∑ i, r i)} := by
    intro r hr
    change ‖Q (r - 1)‖ ≤ C * ((k : ℝ) - ∑ i, r i)
    have hrP : r ∈ P := hSP hr
    rcases (hsum r hrP).eq_or_lt with heq | hlt
    · simp [hface r hrP heq, heq]
    · have hratio : ratio r ∈ T := by
        exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_image.mpr ⟨r, hr, rfl⟩))
      have hmax : ratio r ≤ C :=
        Finset.le_max' T (ratio r) hratio
      exact (div_le_iff₀ (sub_pos.mpr hlt)).mp hmax
  refine ⟨C, hC, ?_⟩
  intro r hr
  rw [hP] at hr
  exact convexHull_min hvertices (convex_transverse_sublevel Q C) hr

end BlockMax.PolyFace
