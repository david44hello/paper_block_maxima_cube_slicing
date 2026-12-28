-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.UpperMatrix
public import BlockMax.LeaveOne

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace BlockMax.UpperMatrix
open PairLaw PairSlice Scalar
variable {d : ℕ} {b c : ℝ}

private lemma line {l r : ℝ} (hlr : l < r) (a : ℝ) :
    (∫ x in Icc l r, 3 * (x - a)^2) / (r-l) =
      ((r-l)/2)^2 + 3 * ((l+r)/2-a)^2 := by
  have hh (x : ℝ) : HasDerivAt (fun y => (y-a)^3) (3*(x-a)^2) x := by
    convert ((hasDerivAt_id' x).sub_const a).pow 3 using 1
    norm_num
  have hi : IntervalIntegrable (fun x => 3*(x-a)^2) volume l r :=
    (show Continuous (fun x : ℝ => 3*(x-a)^2) by fun_prop).intervalIntegrable l r
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hlr.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hh x) hi,
    div_eq_iff (sub_pos.mpr hlr).ne']
  ring

private lemma box_coord {l r : Fin d → ℝ} (hl : ∀ i, l i < r i) (i : Fin d) (f : ℝ → ℝ) :
    (∫ x, f (x i) ∂uniform (Icc l r)) =
      (∫ t in Icc (l i) (r i), f t) / (r i-l i) := by
  have hg (g : Fin d → ℝ → ℝ) :
      (∫ x, ∏ j,g j (x j) ∂uniform (Icc l r)) =
        ∏ j, (∫ t in Icc (l j) (r j),g j t) / (r j-l j) := by
    rw [uniform,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
      Real.volume_Icc_pi_toReal (show l ≤ r from fun j => (hl j).le),
      Finset.prod_div_distrib,div_eq_inv_mul]
    congr 1
    rw [← pi_univ_Icc,volume_pi,Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod (E := fun _ : Fin d => ℝ) g
  have h := hg (fun j t => if j = i then f t else 1)
  simp only [Fintype.prod_ite_eq'] at h
  rw [h, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    have hh := sub_pos.mpr (hl j)
    simp only [ite_eq_right hj,setIntegral_const,smul_eq_mul,mul_one,Measure.real,
      Real.volume_Icc,ENNReal.toReal_ofReal hh.le,div_self hh.ne']
  · simp

def left (b c x : ℝ) := max (-b-x) (x-c)
def right (b c x : ℝ) := min (b-x) (x+c)
def centerErr (b c x : ℝ) := (left b c x + right b c x)/2 - direction x * H b c
def sectionBox (b c : ℝ) (s : Fin d → ℝ) :=
  PairSlice.slice (fun _ => b) (fun _ => c) s

lemma bounds_eq (b c x : ℝ) :
    right b c x - left b c x = (R b c - max |x| |H b c|) * 2 := by
  simp only [right,left,R,H,abs_eq_max_neg]
  grind

lemma centerErr_small (b c x : ℝ) : |centerErr b c x| ≤ |H b c| := by
  simp only [centerErr,direction,left,right,H,abs_eq_max_neg]
  split <;> simp only [one_mul,neg_mul] <;> grind

lemma centerErr_zero {b c x : ℝ} (h : |H b c| ≤ |x|) : centerErr b c x = 0 := by
  simp only [centerErr,direction,left,right,H,abs_eq_max_neg] at *
  split <;> simp only [one_mul,neg_mul] <;> grind

theorem conditional_square (b c : ℝ) (s : Fin d → ℝ)
    (hv : 0 < volume (sectionBox b c s)) (i : Fin d) :
    (∫ t, 3 * (t i - direction (s i) * H b c)^2 ∂uniform (sectionBox b c s)) =
      ℓ b c (s i)^2 + 3 * centerErr b c (s i)^2 := by
  let l := fun j => left b c (s j)
  let r := fun j => right b c (s j)
  have he : sectionBox b c s = Icc l r := by
    rw [sectionBox,PairSlice.slice_eq_pi,← pi_univ_Icc]
    simp_rw [PairSlice.slice_eq_Icc]
    rfl
  rw [he] at hv ⊢
  have hl (j) : l j < r j := by
    rw [Real.volume_Icc_pi] at hv
    exact sub_pos.mp (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mp hv.ne' j (Finset.mem_univ _))))
  have hℓ : ℓ b c (s i) = (r i - l i)/2 := by
    have ht : r i - l i = _ := bounds_eq b c (s i)
    rw [ℓ,posPart_eq_self.mpr (by linarith only [ht,hl i])]
    linarith only [ht]
  rw [box_coord hl i (fun t => 3*(t-direction (s i)*H b c)^2),line (hl i),hℓ]
  rfl


open ReadBlock LeaveOne

lemma allowance_pos (d : ℕ) (b c : ℝ) : 0 < allowance d b c := by
  unfold allowance
  positivity

lemma bias_le (b c : ℝ) (i : Fin d) (s : Fin d → ℝ) :
    (d:ℝ) * (3 * centerErr b c (s i)^2 / weight i s ^ 2) ≤ 48 * allowance d b c := by
  have ht : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have hp := allowance_pos d b c
  have hw := LeaveOne.weight_pos i s
  have he := pow_le_pow_left₀ (abs_nonneg _) (centerErr_small b c (s i)) 2
  rw [sq_abs,sq_abs] at he
  have hh : H b c ^ 2 ≤ ((b-1)^2+(c-1)^2)/2 := by
    unfold H
    linarith only [sq_nonneg (b+c-2)]
  have h4 : H b c ^ 4 ≤ (b-1)^4+(c-1)^4 := by
    linarith only [pow_le_pow_left₀ (sq_nonneg _) hh 2,
      sq_nonneg ((b-1)^2-(c-1)^2),sq_nonneg ((b-1)^2+(c-1)^2)]
  rcases le_or_gt |H b c| |s i| with hr|hr
  · rw [centerErr_zero hr]
    simpa using (mul_nonneg (by norm_num : (0:ℝ) ≤ 48) hp.le)
  rw [div_eq_mul_inv,← inv_pow]
  rcases le_or_gt |H b c| (1/4) with h|h
  · have hlow : (1:ℝ)/2 ≤ weight i s := by linarith only [sub_abs_le i s,hr,h]
    have hinv : (weight i s)⁻¹ ^ 2 ≤ 4 := by
      have hc := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/2) hlow
      rw [one_div,one_div] at hc
      exact (pow_le_pow_left₀ (by positivity) hc 2).trans (by norm_num)
    have hu : (d:ℝ)*H b c^2 ≤ allowance d b c := by
      unfold allowance
      linarith only [mul_le_mul_of_nonneg_left h4 (sq_nonneg (d:ℝ)),
        sq_nonneg ((d:ℝ)*H b c^2-1),sq_nonneg ((d:ℝ)*H b c^2)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left he
      (by norm_num : (0:ℝ) ≤ 3)) hinv (sq_nonneg _) (by positivity)) ht).trans ?_
    linarith only [hu,hp]
  · have hz := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) h.le 2
    rw [sq_abs] at hz
    have hu : H b c^2 ≤ 16 * ((b-1)^4+(c-1)^4) := by
      linarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg (H b c)),h4]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left he
      (by norm_num : (0:ℝ) ≤ 3)) (inv_sq_le_dim i s) (sq_nonneg _) (by positivity)) ht).trans ?_
    unfold allowance
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (d:ℝ))]

end BlockMax.UpperMatrix
