-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.FaceScale
public import BlockMax.PolyFace
public import BlockMax.Normalizer
import all BlockMax.Leverage

@[expose] public section
noncomputable section

open MeasureTheory Set Module
namespace BlockMax.FaceScale
variable {k d : ℕ} {P : Set (Radii k)} {r : Radii k}

local notation "w" => RadialLaw.weight (equal k d)

lemma sum_le (hP : Admissible P) (h1 : AtOne P) (hr : r ∈ P) :
    ∑ i, r i ≤ (k : ℝ) := by
  simpa only [Pi.one_apply, div_one] using
    Level.sum_div_le_of_prod_max hP.convex h1.1 (fun _ => zero_lt_one)
      (by simpa using h1.2) hr

private lemma weight_log_sq {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    x * (1 + (-Real.log x)^2) ≤ 17 * Real.sqrt x := by
  let y := Real.sqrt (Real.sqrt x)
  have ht : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hu
  have hy : y ≤ 1 := Real.sqrt_le_one.mpr ht
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have he : y^2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hl : Real.log y = Real.log x / 4 := by
    unfold y
    rw [Real.log_sqrt (Real.sqrt_nonneg _),Real.log_sqrt hx]
    ring
  have hn : 0 ≤ Real.negMulLog y := Real.negMulLog_nonneg hy0 hy
  have hp : Real.negMulLog y ≤ 1 :=
    (Real.negMulLog_le_one_sub_self hy0).trans (sub_le_self _ hy0)
  have hsq := pow_le_pow_left₀ hn hp 2
  simp only [Real.negMulLog_eq_neg,neg_sq,mul_pow,he,hl] at hsq
  have hs := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg x)
  have hxx : x ≤ Real.sqrt x := by nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
  linarith only [hs,hxx,congrArg (fun v => v * Real.log x ^ 2) (Real.sq_sqrt hx)]

lemma geometry (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d)
    (hr : r ∈ P) (hw : 0 < w r) :
    0 ≤ -Real.log (w r) ∧ (k:ℝ) - ∑ i, r i ≤ 2 * (-Real.log (w r)) / d ∧
    ‖r-1‖^2 ≤ 4 * ((k:ℝ)+1) * (-Real.log (w r)) / d := by
  have hh : -Real.log (w r) ≥ 0 := neg_nonneg.mpr
    (Real.log_nonpos hw.le (Leverage.weight_le_one hP h1 hr))
  have hsum := sum_le hP h1 hr
  have hp (i) : 0 < r i := by
    refine (hP.nonneg _ hr i).lt_of_ne fun he => hw.ne' ?_
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [← he, Pi.zero_apply, zero_pow (show equal k d i - 1 ≠ 0 by unfold equal; omega)])
  have hlog := Level.log_prod_le_sub_quadratic hp hsum
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at hlog
  have hsq : ‖r-1‖^2 ≤ ∑ i, (r i - 1)^2 := by
    apply (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Pi.sub_apply,Pi.one_apply,Real.norm_eq_abs]
    apply (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr
    rw [sq_abs]
    exact Finset.single_le_sum (f := fun j => (r j - 1)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hwlog : Real.log (w r) = ((d:ℝ)-1) * Real.log (∏ i,r i) := by
    simp only [RadialLaw.weight,equal,Finset.prod_pow,Real.log_pow,Nat.cast_sub (by omega :
      1 ≤ d),Nat.cast_one]
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hneg := Real.log_nonpos (Finset.prod_nonneg fun i _ => (hp i).le) (h1.2 _ hr)
  have hcomp : d * (-Real.log (∏ i, r i)) ≤ 2 * (-Real.log (w r)) := by
    rw [hwlog]
    nlinarith
  have hquad : ‖r-1‖^2 ≤ 2*((k:ℝ)+1)*(-Real.log (∏ i,r i)) := by
    refine hsq.trans ?_
    rw [mul_comm,← div_le_iff₀ (by positivity)]
    linarith only [hlog,hsum]
  refine ⟨hh, (le_div_iff₀ (by linarith : 0 < (d:ℝ))).mpr ?_,
    (le_div_iff₀ (by linarith : 0 < (d:ℝ))).mpr ?_⟩
  · have hs : (k:ℝ) - ∑ i,r i ≤ -Real.log (∏ i,r i) := by
      linarith only [hlog,div_nonneg (Finset.sum_nonneg (s := Finset.univ)
        (f := fun i => (r i - 1)^2) (fun _ _ => sq_nonneg _))
          (by positivity : 0 ≤ 2*((k:ℝ)+1))]
    linarith only [hcomp,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) d)]
  · linarith only [mul_le_mul_of_nonneg_left hcomp (by positivity : 0 ≤ (k:ℝ)+1),
      mul_le_mul_of_nonneg_right hquad (Nat.cast_nonneg (α := ℝ) d)]

lemma transverse (hP : Admissible P) (h1 : AtOne P) (hp : Polytope P)
    (b : Basis (Fin k) ℝ (Radii k)) (I : Finset (Fin k))
    (hf : ∀ r ∈ P, ∑ j, r j = (k:ℝ) → ∀ i ∉ I, b.repr (r-1) i = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ P, ∀ i ∉ I,
      |coeff b i (r-1)| ≤ C * ((k:ℝ)-∑ j,r j) := by
  let Q : Radii k →ₗ[ℝ] Radii k := LinearMap.pi fun i => if i ∈ I then 0 else coeff b i
  have hz (r) (hr : r ∈ P) (h : ∑ j, r j = (k:ℝ)) : Q (r-1) = 0 := by
    ext i
    by_cases hi : i ∈ I
    · simp [Q,hi]
    · simpa [Q,hi,coeff_eq] using hf r hr h i hi
  obtain ⟨S,hS⟩ := hp
  obtain ⟨C,hC,hh⟩ := PolyFace.transverse_bound S hS Q (fun _ => sum_le hP h1) hz
  refine ⟨C,hC,fun r hr i hi => le_trans ?_ (hh r hr)⟩
  simpa [Q,hi,Real.norm_eq_abs] using norm_le_pi_norm (Q (r-1)) i


def contract (r : Radii k) := (2:ℝ)⁻¹ • r + (2:ℝ)⁻¹ • (1 : Radii k)

/-- The normalized squared displacement, multiplied by the original weight,
is bounded by a constant times the weight halfway to the maximizer. -/
theorem outer_control (hP : Admissible P) (h1 : AtOne P) (hp : Polytope P)
    (b : Basis (Fin k) ℝ (Radii k)) (I : Finset (Fin k))
    (hf : ∀ r ∈ P, ∑ j, r j = (k:ℝ) → ∀ i ∉ I, b.repr (r-1) i = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ r ∈ P, ∀ i,
      RadialLaw.weight (equal k d) r * (coeff b i (r-1))^2 ≤
        C * size I d i ^ 2 * RadialLaw.weight (equal k d) (contract r) := by
  obtain ⟨M,hM,hb⟩ := coord_bound b
  obtain ⟨T,hT,ht⟩ := transverse hP h1 hp b I hf
  let U := M^2 * 4 * ((k:ℝ)+1) + 4 * T^2
  have hu : 0 < U := by unfold U; positivity
  refine ⟨17*U,by positivity,?_⟩
  intro d hd r hr i
  let W := RadialLaw.weight (equal k d)
  let a := W (Leverage.halfway 1 r)
  have ha : 0 ≤ a := Leverage.weight_nonneg (hP.nonneg _ (Leverage.halfway_mem hP h1.1 hr))
  have hw : 0 ≤ W r := Leverage.weight_nonneg (hP.nonneg _ hr)
  change W r * _ ≤ _ * a
  rcases hw.eq_or_lt with hz|hz
  · rw [← hz,zero_mul]
    positivity
  let H := -Real.log (W r)
  have hsq : Real.sqrt (W r) ≤ a := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨ha,?_⟩
    have h := Leverage.weight_halfway (d := d) (hP.nonneg _ h1.1) (hP.nonneg _ hr)
    rwa [show RadialLaw.weight (equal k d) 1 = 1 by simp [RadialLaw.weight],mul_one] at h
  have hcost : W r * (1+H^2) ≤ 17*a :=
    (weight_log_sq hw (Leverage.weight_le_one hP h1 hr)).trans
      (mul_le_mul_of_nonneg_left hsq (by norm_num))
  have he : 0 ≤ H ∧ (k:ℝ) - ∑ j,r j ≤ 2*H/d ∧
      ‖r-1‖^2 ≤ 4*((k:ℝ)+1)*H/d := geometry hP h1 hd hr hz
  have hh : (coeff b i (r-1))^2 ≤ U * size I d i ^ 2 * (1+H^2) := by
    have hd' : (0:ℝ) < d := by positivity
    rw [square]
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi]
      have hc := pow_le_pow_left₀ (abs_nonneg _) (hb i (r-1)) 2
      rw [sq_abs,mul_pow] at hc
      refine (hc.trans (mul_le_mul_of_nonneg_left he.2.2 (sq_nonneg _))).trans ?_
      rw [← mul_div_assoc,← div_eq_mul_inv U,div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hd'.le
      have hy : H ≤ 1+H^2 := by nlinarith [sq_nonneg (H-1/2)]
      have hU : M^2*4*((k:ℝ)+1) ≤ U := le_add_of_nonneg_right (by positivity)
      linarith only [mul_le_mul hU hy he.1 hu.le]
    · rw [ite_eq_right hi]
      have hc := pow_le_pow_left₀ (abs_nonneg _)
        ((ht r hr i hi).trans (mul_le_mul_of_nonneg_left he.2.1 hT.le)) 2
      rw [sq_abs,mul_pow,div_pow,mul_pow] at hc
      refine hc.trans ?_
      rw [← mul_div_assoc,← div_eq_mul_inv U,div_mul_eq_mul_div]
      have hU : 4*T^2 ≤ U := le_add_of_nonneg_left (by positivity)
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linarith only [mul_le_mul hU (le_add_of_nonneg_left zero_le_one) (sq_nonneg H) hu.le]
  refine (mul_le_mul_of_nonneg_left hh hw).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hcost (show 0 ≤ U*size I d i ^ 2 by positivity)]

end BlockMax.FaceScale
