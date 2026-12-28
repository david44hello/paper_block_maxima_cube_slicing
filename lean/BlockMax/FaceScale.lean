-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Set Module
namespace BlockMax.FaceScale
variable {k d : ℕ}

/-- Face directions fluctuate on the inverse square root scale and
complementary directions on the inverse first power scale. -/
def size (I : Finset (Fin k)) (d : ℕ) (i : Fin k) : ℝ :=
  if i ∈ I then (Real.sqrt d)⁻¹ else (d:ℝ)⁻¹

lemma size_pos (I : Finset (Fin k)) (hd : 0 < d) (i : Fin k) : 0 < size I d i := by
  unfold size
  split <;> positivity

lemma size_le (I : Finset (Fin k)) (hd : 1 ≤ d) (i : Fin k) :
    size I d i ≤ (Real.sqrt d)⁻¹ ∧ (Real.sqrt d)⁻¹ ≤ 1 := by
  have he : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hs : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr he
  have hu : Real.sqrt d ≤ d := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)]
  refine ⟨?_,inv_le_one_of_one_le₀ hs⟩
  unfold size
  split
  · exact le_rfl
  · simpa only [one_div] using one_div_le_one_div_of_le (by linarith) hu

lemma square (I : Finset (Fin k)) (d : ℕ) (i : Fin k) :
    size I d i ^ 2 = if i ∈ I then (d:ℝ)⁻¹ else ((d:ℝ)^2)⁻¹ := by
  unfold size
  split <;> simp [inv_pow,Real.sq_sqrt]

theorem product (I : Finset (Fin k)) (d : ℕ) :
    (∏ i, size I d i) =
      (Real.sqrt d)⁻¹ ^ I.card * (d:ℝ)⁻¹ ^ (k - I.card) := by
  rw [← Finset.prod_mul_prod_compl I]
  have h₁ : (∏ i ∈ I, size I d i) = (Real.sqrt d)⁻¹ ^ I.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => ite_eq_left hi
  have h₂ : (∏ i ∈ Iᶜ, size I d i) = (d:ℝ)⁻¹ ^ Iᶜ.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_compl.mp hi)
  rw [h₁,h₂,Finset.card_compl,Fintype.card_fin]

theorem scale_cancel (I : Finset (Fin k)) (hd : 0 < d) :
    (d:ℝ)^k * (∏ i, size I d i) = (d:ℝ) ^ ((I.card:ℝ)/2) := by
  have hc : I.card ≤ k := by simpa only [Fintype.card_fin] using I.card_le_univ
  have hh : 0 < Real.sqrt d := by positivity
  have he : (d:ℝ) ^ ((I.card:ℝ)/2) = Real.sqrt d ^ I.card := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    congr 1
    ring
  rw [product,he,show (d:ℝ)^k = (d:ℝ)^I.card * (d:ℝ)^(k-I.card) from
    by rw [← pow_add, Nat.add_sub_of_le hc]]
  have hx : (d:ℝ)^I.card = (Real.sqrt d ^ I.card)^2 := by
    rw [pow_right_comm,Real.sq_sqrt (by positivity)]
  rw [hx,inv_pow,inv_pow]
  field_simp

/-- The coordinates of a displacement in the adapted basis. -/
def coeff (b : Basis (Fin k) ℝ (Radii k)) (i : Fin k) : Radii k →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp b.equivFun.toLinearMap

lemma coeff_eq (b : Basis (Fin k) ℝ (Radii k)) (i : Fin k) (x : Radii k) :
    coeff b i x = b.repr x i := rfl

lemma coord_bound (b : Basis (Fin k) ℝ (Radii k)) :
    ∃ M : ℝ, 0 < M ∧ ∀ i x, |coeff b i x| ≤ M * ‖x‖ := by
  let f := b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨‖f‖+1,by positivity,fun i x => ?_⟩
  have he : |coeff b i x| ≤ ‖f x‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm (f x) i
  exact he.trans ((f.le_opNorm x).trans (mul_le_mul_of_nonneg_right (by linarith)
    (norm_nonneg x)))

end BlockMax.FaceScale
