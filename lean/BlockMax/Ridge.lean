-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Regress
public import BlockMax.Gamma

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
namespace BlockMax.Ridge
variable {k d : ℕ} {P : Set (Radii k)} {t : ℝ} {G M : Matrix (Fin k) (Fin k) ℝ}

def quad (M : Matrix (Fin k) (Fin k) ℝ) (v : Radii k) := v ⬝ᵥ (M⁻¹ *ᵥ v)

lemma nn (hM : M.PosDef) (x : Radii k) : 0 ≤ quad M x := by
  simpa only [quad,star_trivial] using hM.inv.posSemidef.dotProduct_mulVec_nonneg x

lemma smul (M : Matrix (Fin k) (Fin k) ℝ) (x : Radii k) (c : ℝ) :
    quad M (c • x) = c^2 * quad M x := by
  rw [quad,quad,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

lemma add_le (hM : M.PosDef) (x y : Radii k) :
    quad M (x+y) ≤ 2 * quad M x + 2 * quad M y := by
  have h := nn hM (x-y)
  simp only [quad,mulVec_add,mulVec_sub,dotProduct_add,dotProduct_sub,add_dotProduct,
    sub_dotProduct] at *
  linarith only [h]

lemma ridge_pos (hG : G.PosDef) (ht : 0 < t) : (1 + t • G).PosDef :=
  PosDef.one.add (hG.smul ht)

lemma ridge_le (hG : G.PosDef) (ht : 0 < t) (x : Radii k) :
    quad (1 + t • G) x ≤ ∑ i, x i ^ 2 := by
  have h := Regress.woodbury_le PosDef.one (hG.smul ht)
    (1 : Matrix (Fin k) (Fin k) ℝ) x 0
  simpa [quad,dotProduct,sq] using h

def average (P : Set (Radii k)) (d : ℕ) (i : Fin k) :=
  ∫ x, radius x i ∂uniform (body P (equal k d))

local notation "ν" => uniform (body P (equal k d))

theorem quad_cont (M : Matrix (Fin k) (Fin k) ℝ) : Continuous (quad M) := by
  unfold quad dotProduct mulVec
  fun_prop

theorem trace_mean (hP : Admissible P) (hd : 0 < d) (M : Matrix (Fin k) (Fin k) ℝ) :
    (∫ x, quad M (radius x - average P d) ∂ν) = (M⁻¹ * gamma P d).trace := by
  let r := fun x : Point (equal k d) => radius x - average P d
  let f := fun (i j : Fin k) (x : Point (equal k d)) => M⁻¹ i j * (r x j * r x i)
  have hm : ∀ i, 0 < equal k d i := fun _ => hd
  let _ := hP.uniform_probability hm
  have hr : Continuous r := continuous_radius.sub continuous_const
  have hi (i j) : Integrable (f i j) ν := by
    have hf : Continuous (f i j) := by unfold f; fun_prop
    exact (hP.continuous_l2 hm hf).integrable one_le_two
  have he (x) : quad M (r x) = ∑ i, ∑ j, f i j x := by
    simp only [quad,dotProduct,mulVec,Finset.mul_sum,f]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  change (∫ x, quad M (r x) ∂ν) = _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [diag_apply,Matrix.mul_apply,f,integral_const_mul]
  rfl

/-- The expected inverse quadratic cost of the centered radius vector
is at most the dimension divided by the regularization parameter. -/
theorem mean_le (hP : Admissible P) (hd : 0 < d) (ht : 0 < t) :
    t * (∫ x, quad (1 + t • gamma P d) (radius x - average P d) ∂ν) ≤ k := by
  let M := 1 + t • gamma P d
  have hM : M.PosDef := ridge_pos (gamma_positive hP hd) ht
  have h : M⁻¹ * M = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have he : M⁻¹.trace + t * (M⁻¹ * gamma P d).trace = k := by
    have hh := congrArg Matrix.trace h
    rw [show M⁻¹ * M = M⁻¹ + t • (M⁻¹ * gamma P d) from
      (show M⁻¹ * (1 + t • gamma P d) = _ by rw [Matrix.mul_add,mul_one,Matrix.mul_smul]),
      trace_add,trace_smul,smul_eq_mul,trace_one,Fintype.card_fin] at hh
    exact hh
  rw [trace_mean hP hd]
  exact le_trans (le_add_of_nonneg_left hM.inv.posSemidef.trace_nonneg) he.le

end BlockMax.Ridge
