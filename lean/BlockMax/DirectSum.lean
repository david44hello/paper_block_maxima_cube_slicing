-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-! Version 1.00. Finite sum estimates and observation counts for Sections 2 and 5. -/

@[expose] public section
noncomputable section

namespace BlockMax.DirectSum

open Filter

/-- For `0 ≤ x ≤ y` and `0 < y`, bound the log increment using the right endpoint. -/
private lemma log_step {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hxy : x ≤ y) :
    Real.log (y + x) - Real.log y ≤ 2 * (x / (y + x)) := by
  rw [← Real.log_div (by positivity) hy.ne']
  calc
    _ ≤ (y + x) / y - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = x / y := by rw [add_div, div_self hy.ne', add_sub_cancel_left]
    _ ≤ _ := by
      rw [← mul_div_assoc, div_le_div_iff₀ hy (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hxy hx]

/-- Telescope the log increments for any number of steps of size `0 ≤ x ≤ 1`. -/
private lemma log_le_twice_sum (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.log (1 + x * n) ≤
      2 * ∑ j ∈ Finset.range n, x / (1 + x * ((j : ℝ) + 1)) := by
  have h := Finset.sum_range_sub (fun j : ℕ => Real.log (1 + x * j)) n
  simp only [Nat.cast_zero, mul_zero, add_zero, Real.log_one, sub_zero] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Nat.cast_add_one, mul_add, mul_one, ← add_assoc]
  exact log_step hx (by positivity) (hx1.trans (le_add_of_nonneg_right (by positivity)))

/-- For positive `m`, bound its logarithm by the log of the next dyadic power. -/
private lemma log_nat_le {m : ℕ} (hm : 0 < m) :
    Real.log m ≤ ((Nat.log 2 m : ℝ) + 1) * Real.log 2 := by
  have h : (m : ℝ) < 2 ^ (Nat.log 2 m + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  simpa only [Real.log_pow, Nat.cast_add_one] using Real.log_le_log (by positivity) h.le

/-- §2. For positive `m`, the dyadic batch count fits within the fourth-root cutoff. -/
theorem direct_count_le {m : ℕ} (hm : 0 < m) :
    (2 : ℕ) ^ (Nat.log 2 m / 4) ≤ ⌊(m : ℝ) ^ (1 / 4 : ℝ)⌋₊ := by
  apply Nat.le_floor
  rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num),
    Real.rpow_ofNat]
  have h : ((2 : ℕ) ^ (Nat.log 2 m / 4)) ^ 4 ≤ m := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans
      (Nat.pow_log_le_self 2 hm.ne')
  exact_mod_cast h

/-- §2. Half-size batches give the direct information sum for all sufficiently
large block sizes. The proof uses `m ≥ 2^12`. -/
theorem eventually_direct_information_sum :
    ∀ᶠ m : ℕ in atTop,
      ((m / 2 : ℕ) : ℝ) *
        (∑ j ∈ Finset.range ((2 : ℕ) ^ (Nat.log 2 m / 4)), 1 / ((j : ℝ) + 2)) ≥
      (m : ℝ) * Real.log m / 32 := by
  filter_upwards [eventually_ge_atTop (2 ^ 12 : ℕ)] with m hm
  let d := Nat.log 2 m / 4
  have h12 : 12 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) hm
  have hfloor : 3 * ((Nat.log 2 m : ℝ) + 1) ≤ 16 * (d : ℝ) := by
    exact_mod_cast (show 3 * (Nat.log 2 m + 1) ≤ 16 * d by omega)
  have hhalf : (m : ℝ) ≤ 3 * ((m / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ 3 * (m / 2) by omega)
  have hsum := log_le_twice_sum ((2 : ℕ) ^ d) (x := 1) (by norm_num) le_rfl
  simp only [one_mul, Nat.cast_pow, Nat.cast_ofNat,
    show ∀ a : ℝ, 1 + (a + 1) = a + 2 by intro a; ring] at hsum
  have hd : (d : ℝ) * Real.log 2 ≤ Real.log (1 + (2 : ℝ) ^ d) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (le_add_of_nonneg_left zero_le_one)
  have hlog := Real.log_natCast_nonneg m
  calc
    (m : ℝ) * Real.log m / 32 ≤ 3 * ((m / 2 : ℕ) : ℝ) * Real.log m / 32 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hhalf hlog) (by norm_num)
    _ = ((m / 2 : ℕ) : ℝ) * (3 * Real.log m / 32) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [log_nat_le (m := m) (by omega), hd, hsum,
        mul_le_mul_of_nonneg_right hfloor (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]

/-- §5. For every `m`, natural division gives exactly the prescribed scale count. -/
theorem midpoint_count_eq (m : ℕ) :
    Nat.log 2 m / 8 = ⌊Real.logb 2 m / 8⌋₊ := by
  rw [Nat.floor_div_ofNat]
  congr 1
  simpa only [Nat.cast_ofNat] using (Real.natFloor_logb_natCast 2 m).symm

/-- §5. Summing over the `m` scalar observations gives the midpoint information
sum for all sufficiently large block sizes. The proof uses `m ≥ 2^56`. -/
theorem eventually_midpoint_information_sum :
    ∀ᶠ m : ℕ in atTop,
      let L := Nat.log 2 m / 8
      (∑ j ∈ Finset.range m, (L : ℝ) / (1 + (L : ℝ) * ((j : ℝ) + 1) / m)) ≥
        (m : ℝ) * Real.log (Real.log m) / 4 := by
  filter_upwards [eventually_ge_atTop (2 ^ 56 : ℕ)] with m hm
  let L := Nat.log 2 m / 8
  have hm1 : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hm0 : 0 < (m : ℝ) := zero_lt_one.trans hm1
  have h56 : 56 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) hm
  have hL : (7 : ℝ) ≤ L := by exact_mod_cast (show 7 ≤ L by omega)
  have hfloor : (Nat.log 2 m : ℝ) + 1 ≤ 8 * (1 + (L : ℝ)) := by
    exact_mod_cast (show Nat.log 2 m + 1 ≤ 8 * (1 + L) by omega)
  have htwo : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : Real.log m ≤ (1 + (L : ℝ)) ^ 2 := by
    calc
      _ ≤ ((Nat.log 2 m : ℝ) + 1) * Real.log 2 := log_nat_le (by omega)
      _ ≤ (Nat.log 2 m : ℝ) + 1 := mul_le_of_le_one_right (by positivity) htwo
      _ ≤ 8 * (1 + (L : ℝ)) := hfloor
      _ ≤ _ := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
  have hloglog := Real.log_le_log (Real.log_pos hm1) hlog
  rw [Real.log_pow, Nat.cast_ofNat] at hloglog
  have hLm : (L : ℝ) ≤ m := by
    exact_mod_cast (Nat.div_le_self (Nat.log 2 m) 8).trans (Nat.log_le_self 2 m)
  have hsum := log_le_twice_sum m (x := (L : ℝ) / m) (by positivity)
    ((div_le_one hm0).2 hLm)
  rw [div_mul_cancel₀ _ hm0.ne'] at hsum
  calc
    (m : ℝ) * Real.log (Real.log m) / 4 = m * (Real.log (Real.log m) / 4) := by ring
    _ ≤ m * ∑ j ∈ Finset.range m, ((L : ℝ) / m) / (1 + (L : ℝ) / m * ((j : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hloglog, hsum]) hm0.le
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_div_assoc, mul_div_cancel₀ _ hm0.ne', div_mul_eq_mul_div]

end BlockMax.DirectSum
