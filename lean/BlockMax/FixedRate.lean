-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

open Filter
namespace BlockMax.FixedRate

def rate (d : ℕ) := (d:ℝ)*Real.log d
def step (d : ℕ) := (Real.sqrt (rate d))⁻¹

lemma rate_le (d : ℕ) : rate d ≤ (d:ℝ)^2 := by
  rw [rate,sq]
  exact mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)

lemma step_sq_inv {d : ℕ} (h : 0 < rate d) : (step d)⁻¹ ^ 2 = rate d := by
  rw [step,inv_inv,Real.sq_sqrt h.le]

theorem eventually_rate :
    ∀ᶠ d : ℕ in atTop, 4 ≤ d ∧ 0 < rate d ∧ 0 < step d ∧ step d ≤ 1/4 ∧
      d * step d ^ 2 * (1+Real.log (3/step d)) ≤ 5 := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 16,ht.eventually (eventually_ge_atTop 1)] with d hd hl
  change 1 ≤ Real.log d at hl
  have hd' : (16:ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0:ℝ) < d := by positivity
  have hlog : 0 < Real.log d := by linarith
  have hr : 16 ≤ rate d := hd'.trans (le_mul_of_one_le_right hpos.le hl)
  have hp : 0 < rate d := by linarith
  have hs : 4 ≤ Real.sqrt (rate d) := (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith)
  refine ⟨by omega,hp,by unfold step; positivity,?_,?_⟩
  · simpa only [step,one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) hs
  have hb := Real.sqrt_le_iff.mpr ⟨hpos.le,rate_le d⟩
  have hm : Real.log (3/step d) ≤ 3 + Real.log d := by
    rw [step,div_inv_eq_mul,Real.log_mul (by norm_num) (by positivity)]
    exact add_le_add (Real.log_le_self (by norm_num)) (Real.log_le_log (by positivity) hb)
  have hx : (d:ℝ) * step d ^ 2 = (Real.log d)⁻¹ := by
    rw [step,inv_pow,Real.sq_sqrt hp.le,rate]
    field_simp
  rw [hx,inv_mul_le_iff₀ hlog]
  linarith only [hm,hl]

end BlockMax.FixedRate
