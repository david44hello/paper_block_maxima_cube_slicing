-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# The log determinant at the midpoint scale

Version 1.00. Section 4 estimates for the detector and the two eigenvalue scales.
-/

@[expose] public section

noncomputable section

namespace BlockMax.ScaleDet

open Matrix
open Real (log posLog)

variable {k : ℕ} {Γ : Matrix (Fin k) (Fin k) ℝ}

/-- For Hermitian `Γ`, the determinant of `1 + t • Γ` factors at the eigenvalues of `Γ`. -/
theorem det_one_add_smul_eq_prod (hΓ : Γ.IsHermitian) (t : ℝ) :
    (1 + t • Γ).det = ∏ i, (1 + t * hΓ.eigenvalues i) := by
  calc
    _ = (Unitary.conjStarAlgAut ℝ _ (star hΓ.eigenvectorUnitary) (1 + t • Γ)).det := by
      rw [Unitary.conjStarAlgAut_apply, det_mul_right_comm, ← Unitary.coe_star,
        Unitary.coe_mul_star_self, one_mul]
    _ = _ := by
      rw [map_add, map_one, map_smul, hΓ.conjStarAlgAut_star_eigenvectorUnitary,
        ← diagonal_smul, ← diagonal_one, diagonal_add, det_diagonal]
      rfl

/-- For positive semidefinite `Γ` and `t ≥ 0`, the log determinant is a sum of logs
of strictly positive factors. -/
theorem logdet_one_add_smul_eq_sum (hΓ : Γ.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    log (1 + t • Γ).det = ∑ i, log (1 + t * hΓ.isHermitian.eigenvalues i) := by
  rw [det_one_add_smul_eq_prod hΓ.isHermitian]
  exact Real.log_prod fun i _ ↦
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht (hΓ.eigenvalues_nonneg i))).ne'

/-- A zero eigenvalue contributes zero to both sums at every scale. -/
theorem zero_eigenvalue_terms (t : ℝ) {μ : ℝ} (hμ : μ = 0) :
    log (1 + t * μ) = 0 ∧ posLog (t * μ) = 0 := by
  simp [hμ]

/-- The error in replacing `log (1 + x)` by the positive part of `log x` for `x ≥ 0`. -/
theorem log_one_add_sub_posLog {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ log (1 + x) - posLog x ∧ log (1 + x) - posLog x ≤ log 2 := by
  rcases le_total x 1 with h | h
  · rw [(Real.posLog_eq_zero_iff x).2 (by rwa [abs_of_nonneg hx]), sub_zero]
    exact ⟨Real.log_nonneg (by linarith), Real.log_le_log (by positivity) (by linarith)⟩
  · have hx' : 0 < x := lt_of_lt_of_le zero_lt_one h
    rw [Real.posLog_eq_log (by rwa [abs_of_nonneg hx])]
    refine ⟨sub_nonneg.mpr (Real.log_le_log hx' (by linarith)), sub_le_iff_le_add.mpr ?_⟩
    rw [← Real.log_mul (by norm_num) hx'.ne']
    exact Real.log_le_log (by positivity) (by linarith)

/-- For positive semidefinite `Γ`, the positive parts of the logs of its scaled eigenvalues
approximate the log determinant within `k * log 2` for every natural `m`. -/
theorem logdet_detector (hΓ : Γ.PosSemidef) (m : ℕ) :
    |log (1 + ((m : ℝ) * log m) • Γ).det -
      ∑ i, posLog (((m : ℝ) * log m) * hΓ.isHermitian.eigenvalues i)| ≤
        (k : ℝ) * log 2 := by
  have ht : 0 ≤ (m : ℝ) * log m := mul_nonneg (Nat.cast_nonneg m) (Real.log_natCast_nonneg m)
  have hterm (i : Fin k) := log_one_add_sub_posLog (mul_nonneg ht (hΓ.eigenvalues_nonneg i))
  rw [logdet_one_add_smul_eq_sum hΓ ht, ← Finset.sum_sub_distrib,
    abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ (hterm i).1)]
  exact (Finset.sum_le_sum fun i _ ↦ (hterm i).2).trans_eq (by simp)

/-- An eigenvalue between `c / x` and `C / x` contributes `log (log x)` up to constants
when `log x ≥ 1`. -/
private theorem leading_log_bounds {x μ c C : ℝ} (hx : 0 < x) (hlog : 1 ≤ log x)
    (hc : 0 < c) (hμ : c / x ≤ μ ∧ μ ≤ C / x) :
    log c + log (log x) ≤ log (1 + x * log x * μ) ∧
      log (1 + x * log x * μ) ≤ log (1 + C) + log (log x) := by
  have hl : 0 < log x := zero_lt_one.trans_le hlog
  have scale (a : ℝ) : x * log x * (a / x) = a * log x := by
    rw [mul_right_comm, mul_div_cancel₀ _ hx.ne']
  have hlo := mul_le_mul_of_nonneg_left hμ.1 (mul_pos hx hl).le
  have hhi := mul_le_mul_of_nonneg_left hμ.2 (mul_pos hx hl).le
  rw [scale] at hlo hhi
  have hpos := (mul_pos hc hl).trans_le hlo
  constructor
  · rw [← Real.log_mul hc.ne' hl.ne']
    exact Real.log_le_log (mul_pos hc hl) (hlo.trans (le_add_of_nonneg_left zero_le_one))
  · have hC := pos_of_mul_pos_left (hpos.trans_le hhi) hl.le
    rw [← Real.log_mul (by positivity) hl.ne', add_mul, one_mul]
    exact Real.log_le_log (by positivity) (add_le_add hlog hhi)

/-- At the smaller scale `0 ≤ μ ≤ C / x²`, the contribution is uniformly bounded. -/
private theorem small_log_bounds {x μ C : ℝ} (hx : 0 < x) (hlog : 0 ≤ log x)
    (hμ : 0 ≤ μ) (hμ' : μ ≤ C / x ^ 2) :
    0 ≤ log (1 + x * log x * μ) ∧ log (1 + x * log x * μ) ≤ log (1 + C) := by
  have hb : x * log x * μ ≤ C := calc
    _ ≤ (x * x) * (C / x ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.log_le_self hx.le) hx.le) hμ' hμ (by positivity)
    _ = C := by rw [← sq, mul_div_cancel₀ _ (by positivity)]
  exact ⟨Real.log_nonneg (le_add_of_nonneg_right (by positivity)),
    Real.log_le_log (by positivity) (add_le_add_right hb _)⟩

/-- For `m ≥ 3`, assume the eigenvalues on a set of size `d` lie in `[c/m, C/m]`
with `c > 0` and the rest are at most `C/m²`. Positive semidefiniteness supplies
the lower bound zero off the set. The error is independent of `m`, `Γ` and the set. -/
theorem logdet_polytope (hΓ : Γ.PosSemidef) {m d : ℕ} (hm : 3 ≤ m)
    {c C : ℝ} (hc : 0 < c) (s : Finset (Fin k)) (hs : s.card = d)
    (hlead : ∀ i ∈ s, c / m ≤ hΓ.isHermitian.eigenvalues i ∧
      hΓ.isHermitian.eigenvalues i ≤ C / m)
    (hsmall : ∀ i ∉ s, hΓ.isHermitian.eigenvalues i ≤ C / (m : ℝ) ^ 2) :
    |log (1 + ((m : ℝ) * log m) • Γ).det - (d : ℝ) * log (log m)| ≤
      max (-((d : ℝ) * log c)) ((k : ℝ) * log (1 + C)) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hm'
  have hl : 1 ≤ log m :=
    (Real.le_log_iff_exp_le hx).2 (Real.exp_one_lt_three.le.trans hm')
  have hterm (i : Fin k) :
      (if i ∈ s then log c + log (log m) else 0) ≤
        log (1 + (m : ℝ) * log m * hΓ.isHermitian.eigenvalues i) ∧
      log (1 + (m : ℝ) * log m * hΓ.isHermitian.eigenvalues i) ≤
        log (1 + C) + (if i ∈ s then log (log m) else 0) := by
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi, ite_eq_left hi]
      exact leading_log_bounds hx hl hc (hlead i hi)
    · rw [ite_eq_right hi, ite_eq_right hi, add_zero]
      exact small_log_bounds hx (Real.log_natCast_nonneg m)
        (hΓ.eigenvalues_nonneg i) (hsmall i hi)
  have hlo := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hterm i).1
  have hhi := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hterm i).2
  rw [Finset.sum_ite_mem_eq s (fun _ ↦ log c + log (log m))] at hlo
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem_eq s (fun _ ↦ log (log m))] at hhi
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hs, nsmul_eq_mul,
    mul_add] at hlo hhi
  rw [logdet_one_add_smul_eq_sum hΓ (mul_nonneg hx.le (Real.log_natCast_nonneg m))]
  refine abs_le.mpr ⟨?_, (sub_le_iff_le_add.mpr hhi).trans (le_max_right _ _)⟩
  refine (neg_le_neg (le_max_left _ _)).trans ?_
  rw [neg_neg]
  exact le_sub_iff_add_le.mpr hlo

open Filter in
/-- If the positive semidefinite matrices eventually have the two eigenvalue scales
with fixed `c > 0`, `C` and `d`, the same bound holds even when the index set varies. -/
theorem eventually_logdet_polytope (Γ : ℕ → Matrix (Fin k) (Fin k) ℝ)
    {d : ℕ} {c C : ℝ} (hc : 0 < c)
    (hscale : ∀ᶠ (m : ℕ) in atTop, ∃ (hΓ : (Γ m).PosSemidef) (s : Finset (Fin k)),
      s.card = d ∧
      (∀ i ∈ s, c / m ≤ hΓ.isHermitian.eigenvalues i ∧
        hΓ.isHermitian.eigenvalues i ≤ C / m) ∧
      (∀ i ∉ s, hΓ.isHermitian.eigenvalues i ≤ C / (m : ℝ) ^ 2)) :
    ∀ᶠ (m : ℕ) in atTop,
      |log (1 + ((m : ℝ) * log m) • Γ m).det - (d : ℝ) * log (log m)| ≤
        max (-((d : ℝ) * log c)) ((k : ℝ) * log (1 + C)) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), hscale] with m hm h
  obtain ⟨hΓ, s, hs, hlead, hsmall⟩ := h
  exact logdet_polytope hΓ hm hc s hs hlead hsmall

end BlockMax.ScaleDet

end
