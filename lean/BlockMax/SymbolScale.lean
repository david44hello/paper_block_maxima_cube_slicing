-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Channel
public import BlockMax.ExpStep

@[expose] public section
noncomputable section

open Filter
namespace BlockMax.Symbols
open Exponential Estimate

lemma time_nonneg (d a : ℕ) : 0 ≤ time d a := by unfold time; positivity

lemma time_le {d : ℕ} (a : Fin d) : time d a ≤ scales d := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from lt_of_le_of_lt (Nat.zero_le _) a.isLt)
  exact (div_le_iff₀ hd).mpr (mul_le_mul_of_nonneg_left
    (by exact_mod_cast a.isLt : (a.val:ℝ)+1 ≤ d) (by positivity))

/-- The maximal dyadic frequency, including the bound for the exceptional indices. -/
lemma dyadic_le {d : ℕ} (hd : 0 < d) :
    (2:ℝ) ^ scales d ≤ (d:ℝ) ^ (1/8:ℝ) ∧ (2:ℝ) ^ (4*scales d) ≤ (d:ℝ) := by
  have h : (2:ℕ) ^ (scales d * 8) ≤ d :=
    (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self (Nat.log 2 d) 8)).trans
      (Nat.pow_log_le_self 2 hd.ne')
  constructor
  · rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num),
      Real.rpow_ofNat,← pow_mul]
    exact_mod_cast h
  · exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
      4*scales d ≤ scales d*8)).trans h

lemma scales_bound {d : ℕ} (hd : 0 < d) :
    1 + (scales d:ℝ) ≤ (d:ℝ) ^ (1/8:ℝ) := by
  refine le_trans ?_ (dyadic_le hd).1
  rw [add_comm]
  exact_mod_cast Nat.lt_two_pow_self (n := scales d)

/-- Both additive losses vanish even after paying for all scales. -/
theorem eventually_small {C c ε η : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop,
      centralRadius d ≤ mesh (scales d) / 4 ∧
      centralRadius d ^ 2 * (1 + (scales d:ℝ)) ≤ ε ∧
      tailRate C c d * (1 + (scales d:ℝ)) ≤ η := by
  have h₁ := (tendsto_rpow_neg_atTop (show (0:ℝ) < 5/24 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₂ := (tendsto_rpow_neg_atTop (show (0:ℝ) < 13/24 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₃ := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3/4) c hc).comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul C
  filter_upwards [eventually_gt_atTop 0,
    h₁.eventually (gt_mem_nhds (show (0:ℝ) < 1/32 by norm_num)),
    h₂.eventually (gt_mem_nhds hε),h₃.eventually (gt_mem_nhds (by simpa using hη : C*0 < η))]
    with d hd ha hb he
  have hd' : 0 < (d:ℝ) := by positivity
  have hδ : 0 ≤ centralRadius d := by unfold centralRadius; positivity
  refine ⟨?_,?_,?_⟩
  · have H : centralRadius d * 2 ^ scales d ≤ 1/32 := by
      refine (mul_le_mul_of_nonneg_left (dyadic_le hd).1 hδ).trans ?_
      rw [centralRadius,← Real.rpow_add hd',show -(1/3:ℝ) + 1/8 = -(5/24) by norm_num]
      exact le_of_lt ha
    rw [mesh,pow_add,← one_div,le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
    linarith only [H]
  · refine (mul_le_mul_of_nonneg_left (scales_bound hd) (sq_nonneg _)).trans ?_
    rw [centralRadius,sq,← Real.rpow_add hd',← Real.rpow_add hd',
      show -(1/3:ℝ) + -(1/3) + 1/8 = -(13/24) by norm_num]
    exact le_of_lt hb
  · refine (mul_le_mul_of_nonneg_left (scales_bound hd) (mul_nonneg hC (Real.exp_pos _).le)).trans ?_
    change C * (((d:ℝ) ^ (1/6:ℝ)) ^ (3/4:ℝ) *
      Real.exp (-c * (d:ℝ) ^ (1/6:ℝ))) < η at he
    rw [← Real.rpow_mul hd'.le,show (1/6:ℝ) * (3/4) = 1/8 by norm_num] at he
    linarith only [he]

end BlockMax.Symbols
