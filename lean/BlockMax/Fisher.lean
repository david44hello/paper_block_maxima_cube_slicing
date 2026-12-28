-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Exceptional
public import BlockMax.SymbolScale

@[expose] public section
noncomputable section

open MeasureTheory Finset
namespace BlockMax.FaceChannel
open Symbols Channel

def fisher (d : ℕ) (a b : Option Bool) (r s : ℝ) : ℝ :=
  ∑ j : Fin (scales d + 1), velocity d j a b r s ^ 2 / mass d j a b r s

/-- Weighted Cauchy–Schwarz pays for the zero symbol from the positive symbols. -/
private lemma combine {d : ℕ} (a b : Option Bool) (r s : ℝ) {K : ℝ}
    (hb : ∀ j < scales d, (velocity d (j+1) a b r s / mesh (j+1))^2 ≤ K) :
    fisher d a b r s ≤ 260 * (scales d:ℝ) * K := by
  let p := fun j => mass d j a b r s
  let q := fun j => velocity d j a b r s
  let X := fun j => q (j+1) / mesh (j+1)
  let S := range (scales d)
  have hx : (∑ j ∈ S, X j ^ 2) ≤ (scales d:ℝ) * K := by
    simpa only [S,sum_const,card_range,nsmul_eq_mul] using
      sum_le_sum (s := S) (f := fun j => X j ^ 2) (g := fun _ => K)
        (fun j hj => hb j (mem_range.mp hj))
  have hc : (∑ j ∈ S, mesh (j+1) * X j) = -(q 0) := by
    have h : ∑ j ∈ range (scales d+1), q j = 0 := centered d a b r s
    rw [sum_range_succ'] at h
    rw [← eq_neg_of_add_eq_zero_left h]
    exact sum_congr rfl fun j _ => mul_div_cancel₀ _ (mesh_pos _).ne'
  have hq : q 0 ^ 2 ≤ (scales d:ℝ) * K := by
    have hcs := sum_mul_sq_le_sq_mul_sq S (fun j => mesh (j+1)) X
    rw [hc,neg_sq] at hcs
    exact hcs.trans ((mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
      (sum_mesh_sq_le_one _)).trans hx)
  have hp0 : 1/256 ≤ p 0 := by
    have h := floor (d := d) (Nat.zero_le _) a b r s
    norm_num [mesh] at h
    exact h
  have h₀ : q 0 ^ 2 / p 0 ≤ 256 * ((scales d:ℝ) * K) := by
    refine le_trans (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hp0) ?_
    linarith only [hq]
  have hm : (∑ j ∈ S, q (j+1) ^ 2 / p (j+1)) ≤ 4 * ((scales d:ℝ) * K) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hp : mesh (j+1)^2/4 ≤ p (j+1) := floor (d := d) (mem_range.mp hj) a b r s
    have hh := mesh_pos (j+1)
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hp).trans_eq
      (by unfold X; rw [div_pow]; ring)
  change (∑ j : Fin (scales d+1), q j ^ 2 / p j) ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun j => q j ^ 2 / p j),sum_range_succ']
  unfold S at hm
  linarith only [hm,h₀]

theorem ordinary_fisher (d : ℕ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    fisher d none none r s ≤ 260 * (scales d:ℝ) * (s⁻¹)^2 := by
  refine combine _ _ _ _ fun j hj => ?_
  have hh := mesh_pos (j+1)
  rw [← sq_abs (_ / _),abs_div,abs_of_pos hh]
  exact pow_le_pow_left₀ (by positivity)
    ((div_le_div_of_nonneg_right (ordinary hj hr hs) hh.le).trans_eq (by field_simp)) _

/-- The cost of any single coordinate, including an endpoint, grows at most
linearly with dimension times the squared shifted second radius. -/
theorem exceptional_fisher {d : ℕ} (hd : 0 < d) (a b : Option Bool) (r : ℝ) {s : ℝ}
    (hs : 0 ≤ s) : fisher d a b r s ≤ (260 * 4096) * d * (2+s)^2 := by
  let L := scales d
  have h : fisher d a b r s ≤ 260 * (L:ℝ) * ((2+s) / mesh L ^ 2)^2 := by
    refine combine _ _ _ _ fun j hj => ?_
    have hh := mesh_pos (j+1)
    have hL := mesh_pos L
    rw [← sq_abs (_ / _),abs_div,abs_of_pos hh]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    refine (div_le_div_of_nonneg_right (exceptional hj a b r hs) hh.le).trans ?_
    rw [show (2+s)/mesh (j+1)/mesh (j+1) = (2+s)/mesh (j+1)^2 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hL.le (mesh_antitone hj) 2)
  have hL : (L:ℝ) ≤ 2 ^ L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  have hdim : (2:ℝ)^(L*8) ≤ d := by
    exact_mod_cast ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.div_mul_le_self (Nat.log 2 d) 8)).trans (Nat.pow_log_le_self 2 hd.ne'))
  have hfreq : (L:ℝ) * ((2:ℝ)^L)^4 ≤ d := by
    refine (mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ ((2:ℝ)^L)^4)).trans ?_
    rw [← pow_mul,← pow_add]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show L+L*4 ≤ L*8 by omega)).trans hdim
  refine h.trans ?_
  rw [mesh,pow_add,inv_pow,div_inv_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hfreq (sq_nonneg (2+s))]

end BlockMax.FaceChannel
