-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Rigidity
public import BlockMax.CubeGap

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace BlockMax

variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

def logMean (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) : ℝ :=
  ∫ x, Real.log (permitted P i x) ∂uniform (body P m)

def second (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) : ℝ :=
  ∫ x, (permitted P i x)^2 ∂uniform (body P m)

/-- Dual total correlation in conditional-cube coordinates. -/
def dual (P : Set (Radii k)) (m : Fin k → ℕ) : ℝ :=
  Real.log (volume.real (body P m)) - ∑ i, (m i : ℝ) * (Real.log 2 + logMean P m i)

def loss (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) : ℝ :=
  Real.log (second P m i) - 2 * logMean P m i

/-- The diagonal covariance formula as a separate geometric assertion. -/
def CovFormula (P : Set (Radii k)) (m : Fin k → ℕ) : Prop :=
  cov (body P m) = Matrix.diagonal (fun j : Coord m => second P m j.1 / 3)

lemma var_formula (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    widthVar P m i = second P m i - (meanWidth P m i)^2 := by
  let _ := hP.uniform_probability hm
  have he := hP.permitted_memLp hm i
  have hv : widthVar P m i = variance (permitted P i) (uniform (body P m)) := by
    rw [variance_eq_integral he.aemeasurable]
    rfl
  rw [hv, variance_eq_sub he]
  rfl

lemma second_pos (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    0 < second P m i := by
  have hv := Admissible.widthVar_nonneg P m i
  rw [var_formula hP hm] at hv
  exact lt_of_lt_of_le (sq_pos_of_pos (hP.meanWidth_pos hm i)) (sub_nonneg.mp hv)

lemma log_second_bound (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    Real.log (second P m i) - 2 * Real.log (meanWidth P m i) ≤ v P m i := by
  have hp := second_pos hP hm i
  have hb := sq_pos_of_pos (hP.meanWidth_pos hm i)
  have hl := Real.log_le_sub_one_of_pos (div_pos hp hb)
  rw [Real.log_div hp.ne' hb.ne', Real.log_pow, Nat.cast_ofNat] at hl
  rwa [v, var_formula hP hm, sub_div, div_self hb.ne']

lemma cost_le (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k)
    {C : ℝ} (hc : Real.log (meanWidth P m i) - logMean P m i ≤ C * v P m i) :
    loss P m i ≤ (1 + 2 * C) * v P m i := by
  unfold loss
  linarith [log_second_bound hP hm i]

lemma dimension (m : Fin k → ℕ) : (Fintype.card (Coord m) : ℝ) = ∑ i, (m i : ℝ) := by
  simp [Coord, Fintype.card_sigma]

theorem CovFormula.logdet (h : CovFormula P m) (hP : Admissible P) (hm : ∀ i, 0 < m i) :
    Real.log (cov (body P m)).det =
      ∑ i, (m i : ℝ) * (Real.log (second P m i) - Real.log 3) := by
  unfold CovFormula at h
  rw [h, Matrix.det_diagonal, Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (div_pos (second_pos hP hm i)
    (by norm_num : (0 : ℝ) < 3)).ne')]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Real.log_pow, Real.log_div (second_pos hP hm i).ne' (by norm_num)]

/-- Equation (2.2), with no normalization required, given the diagonal covariance formula. -/
theorem direct_cost (hP : Admissible P) (hm : ∀ i, 0 < m i) (h : CovFormula P m) :
    gap (body P m) = 2 * dual P m - ∑ i, (m i : ℝ) * loss P m i := by
  have h12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12:ℝ) = 2^2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Nat.cast_ofNat]
  rw [gap, h.logdet hP hm, dimension, h12, dual, Finset.sum_mul, mul_sub,
    Finset.mul_sum, sub_sub, ← Finset.sum_add_distrib, sub_sub, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by unfold loss; ring

end BlockMax
