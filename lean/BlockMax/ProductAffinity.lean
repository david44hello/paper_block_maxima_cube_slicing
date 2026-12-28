-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.FaceAffinity

@[expose] public section
noncomputable section

open MeasureTheory Filter Real Set
open scoped Classical
namespace BlockMax.FaceAffinity
open FaceDensity PrefixLaw BlockFaces FixedRate

variable {k d : ℕ} {m : Fin k → ℕ}

def toll (a : Option Bool) : ℝ := if a = none then 0 else 2
def cost (C : ℝ) (d : ℕ) (A : Labels m) (t : Coord m) :=
  2*(C/d) + toll (label A.1 t) + toll (label A.2 t)
def factor (k : ℕ) (C : ℝ) := exp (-(k*(2*C+4)))

lemma factor_pos (k : ℕ) (C : ℝ) : 0 < factor k C := exp_pos _

lemma exp_pair (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1/2) (a e : Option Bool) :
    exp (-(2*x+toll a+toll e)) ≤ if a = none ∧ e = none then 1-x else 1/4 := by
  split
  · rename_i h
    simp only [toll,h.1,h.2,ite_true,add_zero]
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have hm := mul_le_mul_of_nonneg_right (add_one_le_exp (2*x)) (show 0 ≤ 1-x by linarith)
    nlinarith
  · rename_i h
    have ht : 2 ≤ 2*x+toll a+toll e := by
      unfold toll
      split <;> split <;> first | linarith | tauto
    have he : 4 ≤ exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
      nlinarith [add_one_le_exp 1]
    rw [exp_neg,one_div]
    exact (inv_le_inv₀ (exp_pos _) (by norm_num)).mpr (he.trans (exp_le_exp.mpr ht))

lemma total_cost (C : ℝ) (hd : 0 < d) (A : Labels (equal k d)) :
    (∑ a, cost C d A a) = k * (2*C+4) := by
  have h (D : Tags (equal k d)) (i : Fin k) (j : Fin (equal k d i)) :
      toll (label D ⟨i,j⟩) = if j = (D i).1 then 2 else 0 := by
    by_cases he : j = (D i).1 <;> simp [label,toll,he]
  rw [Fintype.sum_sigma]
  have hs (i : Fin k) : (∑ j : Fin (equal k d i), cost C d A ⟨i,j⟩) = 2*C+4 := by
    simp only [cost,h,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Fintype.sum_ite_eq']
    unfold equal
    field_simp
    ring
  simp_rw [hs]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma prod_cost {C : ℝ} (hC : 0 < C) (hd : 0 < d) (A : Labels (equal k d))
    (i : Coord (equal k d)) :
    factor k C ≤ ∏ a ∈ Finset.univ.erase i, exp (-cost C d A a) := by
  rw [← exp_sum,Finset.sum_neg_distrib, factor,exp_le_exp,neg_le_neg_iff,
    ← total_cost C hd A]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) ?_
  intro a _ _
  unfold cost toll
  split <;> split <;> positivity

def prodAt {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι)
    (h : ℝ → ℝ) (f : ι → ℝ → ℝ) (x : ι → ℝ) :=
  h (x i) * ∏ j ∈ Finset.univ.erase i, f j (x j)

lemma factored {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι)
    {h : ℝ → ℝ} {f : ι → ℝ → ℝ} (hh : Integrable h) (hf : ∀ j, Integrable (f j)) :
    Integrable (prodAt i h f) ∧ (∫ x, prodAt i h f x) =
      (∫ x, h x) * ∏ j ∈ Finset.univ.erase i, (∫ x,f j x) := by
  let g := fun j => if j = i then h else f j
  have hi (j) : Integrable (g j) := by unfold g; split; exact hh; exact hf j
  have he : prodAt i h f = fun x => ∏ j,g j (x j) := by
    funext x
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),prodAt]
    have ht : g i = h := by simp [g]
    rw [ht]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => by
      simp only [g,ite_eq_right (Finset.mem_erase.mp hj).1])
  rw [he,volume_pi,integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ) g]
  refine ⟨Integrable.fintype_prod hi,?_⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have ht : g i = h := by simp [g]
  rw [ht]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => by
    simp only [g,ite_eq_right (Finset.mem_erase.mp hj).1])


private lemma pointwise {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : z^2 = x*y) (ε : ℝ) :
    2*ε*z ≤ min x y + ε^2*(x+y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h]
    by_cases hh : y = 0
    · have hz : z = 0 := by nlinarith
      simp [hz,hh,le_antisymm (h.trans hh.le) hx]
    have hp := lt_of_le_of_ne hy (Ne.symm hh)
    apply le_of_mul_le_mul_right _ hp
    linarith only [sq_nonneg (z-ε*y),hxy,mul_nonneg (sq_nonneg ε) (mul_nonneg hx hy)]
  · rw [min_eq_right h]
    by_cases hh : x = 0
    · have hz : z = 0 := by nlinarith
      simp [hz,hh,le_antisymm (h.trans hh.le) hy]
    have hp := lt_of_le_of_ne hx (Ne.symm hh)
    apply le_of_mul_le_mul_right _ hp
    linarith only [sq_nonneg (z-ε*x),hxy,mul_nonneg (sq_nonneg ε) (mul_nonneg hx hy)]

/-- Transfer product affinity to an overlap integral, replacing one
coordinate by a common nonnegative, possibly unnormalized, density. -/
theorem weighted_overlap {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι)
    {h : ℝ → ℝ} (hh : Integrable h) (hn : ∀ x, 0 ≤ h x)
    {f g : ι → ℝ → ℝ} (hf : ∀ j, Integrable (f j)) (hg : ∀ j, Integrable (g j))
    (hf0 : ∀ j x, 0 ≤ f j x) (hg0 : ∀ j x, 0 ≤ g j x)
    (hf1 : ∀ j, ∫ x,f j x = 1) (hg1 : ∀ j, ∫ x,g j x = 1)
    (hz : ∀ j, Integrable (fun x => √(f j x) * √(g j x)))
    {c : ℝ} (hc : 0 ≤ c)
    (hu : c ≤ ∏ j ∈ Finset.univ.erase i, (∫ x, √(f j x) * √(g j x))) :
    Integrable (fun x => min (prodAt i h f x) (prodAt i h g x)) ∧
    c^2 / 2 * (∫ x, h x) ≤ ∫ x, min (prodAt i h f x) (prodAt i h g x) := by
  let z := fun j x => √(f j x) * √(g j x)
  let X := prodAt i h f
  let Y := prodAt i h g
  let Z := prodAt i h z
  obtain ⟨hi,he⟩ := factored i hh hf
  obtain ⟨hj,hh'⟩ := factored i hh hg
  obtain ⟨hk,hk'⟩ := factored i hh hz
  change Integrable X at hi
  change Integrable Y at hj
  change Integrable Z at hk
  have hm : Integrable (fun x => min (X x) (Y x)) := hi.inf hj
  refine ⟨hm,?_⟩
  have h₁ : (∫ x,X x) = ∫ x,h x := by simpa [X,hf1] using he
  have h₂ : (∫ x,Y x) = ∫ x,h x := by simpa [Y,hg1] using hh'
  have h₃ : (∫ x,h x) * c ≤ ∫ x,Z x :=
    (mul_le_mul_of_nonneg_left hu (integral_nonneg hn)).trans_eq hk'.symm
  have hxy : Integrable (fun x => X x + Y x) := hi.add hj
  have hp : (∫ x,c*Z x) ≤ ∫ x, min (X x) (Y x) + (c/2)^2*(X x + Y x) := by
    apply integral_mono (hk.const_mul _) (hm.add (hxy.const_mul _))
    intro x
    have heq : (Z x)^2 = X x * Y x := by
      unfold Z X Y prodAt z
      rw [mul_pow,← Finset.prod_pow,mul_mul_mul_comm (h (x i)) _ (h (x i)),← sq,
        ← Finset.prod_mul_distrib]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => by
        rw [mul_pow,sq_sqrt (hf0 _ _),sq_sqrt (hg0 _ _)])
    have hx : 0 ≤ X x := mul_nonneg (hn _) (Finset.prod_nonneg fun j _ => hf0 _ _)
    have hy : 0 ≤ Y x := mul_nonneg (hn _) (Finset.prod_nonneg fun j _ => hg0 _ _)
    change c*Z x ≤ min (X x) (Y x) + (c/2)^2 * (X x + Y x)
    linarith only [pointwise hx hy heq (c/2)]
  rw [integral_const_mul,integral_add hm (hxy.const_mul _),integral_const_mul,integral_add hi hj,
    h₁,h₂] at hp
  change _ ≤ ∫ x, min (X x) (Y x)
  linarith only [hp,mul_le_mul_of_nonneg_left h₃ hc]

end BlockMax.FaceAffinity
