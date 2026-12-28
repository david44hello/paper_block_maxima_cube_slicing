-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Spanner
public import BlockMax.FaceCov
import all BlockMax.Leverage

@[expose] public section
noncomputable section

open MeasureTheory Set Module
namespace BlockMax.HighLevel
open FaceScale
variable {k d : ℕ} {P : Set (Radii k)}
local notation "w" => RadialLaw.weight (equal k d)

def region (P : Set (Radii k)) (d : ℕ) :=
  {r ∈ P | Real.exp (-1) ≤ RadialLaw.weight (equal k d) r}

lemma compact (hP : Admissible P) (d : ℕ) : IsCompact (region P d) :=
  hP.compact.inter_right (isClosed_le (continuous_const (y := Real.exp (-1)))
    (by unfold RadialLaw.weight; fun_prop : Continuous (RadialLaw.weight (equal k d))))

lemma one (h1 : AtOne P) (d : ℕ) : (1:Radii k) ∈ region P d := by
  refine ⟨h1.1,?_⟩
  simp [RadialLaw.weight]

lemma pos (hP : Admissible P) (hd : 2 ≤ d) {x : Radii k} (hx : x ∈ P) (hw : 0 < w x)
    (i) : 0 < x i := by
  refine (show 0 ≤ x i from hP.nonneg _ hx i).lt_of_ne fun he => hw.ne' ?_
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by
    rw [← he,zero_pow (show equal k d i - 1 ≠ 0 by unfold equal; omega)])

lemma log_mixture {x y : Radii k} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = 1) :
    a * Real.log (w x) + b * Real.log (w y) ≤ Real.log (w (a • x + b • y)) := by
  have hc (i) := strictConcaveOn_log_Ioi.concaveOn.2
    (show x i ∈ Ioi 0 from hx i) (show y i ∈ Ioi 0 from hy i) ha hb he
  have hz (i) : 0 < (a • x + b • y) i :=
    convex_Ioi (0:ℝ) (hx i) (hy i) ha hb he
  have hw (t : Radii k) (ht : ∀ i,0 < t i) :
      Real.log (w t) = ∑ i, (↑(d-1):ℝ)*Real.log (t i) := by
    rw [RadialLaw.weight,Real.log_prod (fun i _ => (pow_pos (ht i) _).ne')]
    simp [equal,Real.log_pow]
  rw [hw x hx,hw y hy,hw _ hz,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have h := hc i
  simp only [smul_eq_mul] at h
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (d-1))]

lemma convex (hP : Admissible P) (hd : 2 ≤ d) : Convex ℝ (region P d) := by
  intro x hx y hy a b ha hb he
  have hp := (Real.exp_pos _).trans_le hx.2
  have hq := (Real.exp_pos _).trans_le hy.2
  have hx' := pos hP hd hx.1 hp
  have hy' := pos hP hd hy.1 hq
  have hz (i) : 0 < (a • x + b • y) i := convex_Ioi (0:ℝ) (hx' i) (hy' i) ha hb he
  have hpos : 0 < w (a • x + b • y) := Finset.prod_pos fun i _ => pow_pos (hz i) _
  refine ⟨hP.convex hx.1 hy.1 ha hb he,(Real.le_log_iff_exp_le hpos).mp ?_⟩
  refine le_trans ?_ (log_mixture hx' hy' ha hb he)
  have hx0 := (Real.le_log_iff_exp_le hp).mpr hx.2
  have hy0 := (Real.le_log_iff_exp_le hq).mpr hy.2
  linarith only [he,mul_le_mul_of_nonneg_left hx0 ha,mul_le_mul_of_nonneg_left hy0 hb]

theorem basis (hP : Admissible P) (h1 : AtOne P) (hk : 1 ≤ k) (hd : 2 ≤ d) :
    ∃ b : Basis (Fin k) ℝ (Radii k), (∀ i, 1 + b i ∈ region P d) ∧
      ∀ r ∈ region P d, ∀ i, |coeff b i (r-1)| ≤ 1 := by
  let S := (fun r : Radii k => r-1) '' region P d
  have hs : IsCompact S := (compact hP d).image (continuous_id.sub continuous_const)
  let c := 1 / (2 * ((k:ℝ)+1) * d)
  have hc : 0 < c := by unfold c; positivity
  have hbox (i) : Pi.single i (-c) ∈ S := by
    refine ⟨1 + Pi.single i (-c),?_,add_sub_cancel_left _ _⟩
    apply Level.box_subset_level (show 1 ≤ d by omega)
      (show Icc 0 (1:Radii k) ⊆ P from fun r hr => hP.down _ h1.1 _ hr.1 hr.2)
    change 1 + Pi.single i (-c) ∈ Icc (fun _ => 1-c) (1 : Radii k)
    constructor <;> intro j <;> by_cases hj : j = i <;> simp [hj] <;> linarith
  obtain ⟨b,hb,hu⟩ := Spanner.basis hk hs (neg_ne_zero.mpr hc.ne') hbox
  refine ⟨b,fun i => ?_,fun r hr i => hu (r-1) ⟨r,hr,rfl⟩ i⟩
  obtain ⟨r,hr,he⟩ := hb i
  rwa [← he,add_sub_cancel]

theorem coeff_bound (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d)
    (b : Basis (Fin k) ℝ (Radii k))
    (hu : ∀ r ∈ region P d, ∀ i, |coeff b i (r-1)| ≤ 1)
    {r : Radii k} (hr : r ∈ P) (hp : 0 < w r) (i : Fin k) :
    |coeff b i (r-1)| ≤ 1 - Real.log (w r) := by
  let T := 1 - Real.log (w r)
  have hT : 1 ≤ T := by unfold T; linarith only [Real.log_nonpos hp.le (Leverage.weight_le_one hP h1 hr)]
  have hT0 := zero_lt_one.trans_le hT
  let a := T⁻¹
  have ha : 0 < a := inv_pos.mpr hT0
  have hb : 0 ≤ 1-a := sub_nonneg.mpr (inv_le_one_of_one_le₀ hT)
  let z := a • r + (1-a) • (1:Radii k)
  have hz : z ∈ P := hP.convex hr h1.1 ha.le hb (add_sub_cancel _ _)
  have hr' := pos hP hd hr hp
  have hz' (j) : 0 < z j := by
    simp only [z,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]
    exact add_pos_of_pos_of_nonneg (mul_pos ha (hr' j)) hb
  have hh : z ∈ region P d := by
    have hw : 0 < w z := Finset.prod_pos fun j _ => pow_pos (hz' j) _
    refine ⟨hz,(Real.le_log_iff_exp_le hw).mp ?_⟩
    refine le_trans ?_ (log_mixture hr' (show ∀ j, 0 < (1:Radii k) j from fun _ => one_pos)
      ha.le hb (add_sub_cancel _ _))
    rw [show w 1 = 1 by simp [RadialLaw.weight],Real.log_one,mul_zero,add_zero]
    rw [show a = T⁻¹ from rfl,le_inv_mul_iff₀ hT0]
    unfold T
    linarith
  have h := hu _ hh i
  have he : z-1 = a • (r-1) := by unfold z; rw [sub_smul,one_smul,smul_sub]; abel
  rw [he,map_smul,smul_eq_mul,abs_mul,abs_of_pos ha] at h
  exact (inv_mul_le_iff₀ hT0).mp h |>.trans_eq (mul_one _)

end BlockMax.HighLevel
