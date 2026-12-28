-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Prior
public import BlockMax.Normalization
public import BlockMax.Level
-- The midpoint weight comparison and change of variables are private lemmas.
import all BlockMax.Leverage

/-!
# Uniform normalization for equal blocks

Version 1.00. Contraction toward the product maximizer bounds the mean log deficit.
The supporting simplex and the width variance estimate control the opposite side.
-/

@[expose] public section
noncomputable section
namespace BlockMax.Normalizer

open MeasureTheory Filter

variable {k d : ℕ} {P : Set (Radii k)}

local notation "μ" => uniform (body P (equal k d))
local notation "w" => RadialLaw.weight (equal k d)

/-- The tangent bound at one applied to the square root of a nonnegative weight. -/
private lemma entropy_le_sqrt {t : ℝ} (ht : 0 ≤ t) :
    t * -Real.log t ≤ 2 * Real.sqrt t := by
  calc
    _ = 2 * Real.sqrt t * Real.negMulLog (Real.sqrt t) := by
      simp only [Real.negMulLog_eq_neg, Real.log_sqrt ht]
      conv_lhs => lhs; rw [← Real.sq_sqrt ht]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      ((Real.negMulLog_le_one_sub_self (Real.sqrt_nonneg t)).trans
        (sub_le_self _ (Real.sqrt_nonneg t)))

/-- For admissible `P` normalized at one, contraction controls the log deficit
even at points where the radial weight vanishes. -/
private lemma entropy_le_halfway (hP : Admissible P) (h1 : AtOne P)
    {r : Radii k} (hr : r ∈ P) :
    w r * -Real.log (w r) ≤ 2 * w (Leverage.halfway 1 r) := by
  refine (entropy_le_sqrt (Leverage.weight_nonneg (hP.nonneg _ hr))).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨?_, ?_⟩) (by norm_num))
  · exact Leverage.weight_nonneg (hP.nonneg _ (Leverage.halfway_mem hP h1.1 hr))
  · have h := Leverage.weight_halfway (d := d) (hP.nonneg _ h1.1) (hP.nonneg _ hr)
    rwa [show w 1 = 1 by simp [RadialLaw.weight], mul_one] at h

/-- For positive equal block sizes and admissible `P` normalized at one,
the mean negative log weight is bounded solely in terms of the block count. -/
theorem mean_neg_log_weight_le (hP : Admissible P) (h1 : AtOne P) (hd : 0 < d) :
    (∫ x, -Real.log (w (radius x)) ∂μ) ≤ 2 * 2 ^ k := by
  have hm : ∀ i, 0 < equal k d i := fun _ => hd
  have hw : Continuous w := by unfold RadialLaw.weight; fun_prop
  have hc : Continuous (Leverage.halfway (1 : Radii k)) := by
    unfold Leverage.halfway
    fun_prop
  have hlog : Continuous (fun r => w r * -Real.log (w r)) := by
    simp only [mul_neg]
    exact (Real.continuous_mul_log.comp hw).neg
  rw [RadialLaw.integral_uniform_weight hm hP (f := fun r => -Real.log (w r))
    hw.measurable.log.neg, div_le_iff₀ (RadialLaw.integral_weight_pos hm hP)]
  calc
    _ ≤ ∫ r in P, 2 * w (Leverage.halfway 1 r) := by
      refine setIntegral_mono_on (hlog.continuousOn.integrableOn_compact hP.compact)
        ((continuous_const.mul (hw.comp hc)).continuousOn.integrableOn_compact hP.compact)
        hP.compact.measurableSet fun r hr => ?_
      exact entropy_le_halfway hP h1 hr
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (Leverage.integral_halfway_le hP h1.1 hw
        (fun r hr => Leverage.weight_nonneg (hP.nonneg r hr))) (by norm_num)

/-- For positive equal sizes on an admissible region, express the mean negative
log weight in terms of the mean log radii. -/
theorem mean_neg_log_weight_eq (hP : Admissible P) (hd : 0 < d) :
    (∫ x, -Real.log (w (radius x)) ∂μ) =
      -(((d : ℝ) - 1) * ∑ i, ∫ x, Real.log (radius x i) ∂μ) := by
  have hm : ∀ i, 0 < equal k d i := fun _ => hd
  have hpos : ∀ᵐ x ∂μ, ∀ i, 0 < radius x i :=
    ae_all_iff.mpr fun i => Independent.ae_radius_pos hP (hm i)
  rw [integral_neg, ← integral_finsetSum _ (fun i _ => LogWidth.integrable_log_radius hP hm i),
    ← integral_const_mul]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hpos] with x hx
  simp only [RadialLaw.weight, equal, Finset.prod_pow, Real.log_pow,
    Real.log_prod (fun i _ => (hx i).ne'), Nat.cast_sub hd, Nat.cast_one]

/-- For admissible `P` normalized at one and `d ≥ 2`, the sum of mean log radii
has a lower bound of order `1 / (d - 1)`. -/
theorem sum_mean_log_radius_lower (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d) :
    -(2 * 2 ^ k) / ((d : ℝ) - 1) ≤ ∑ i, ∫ x, Real.log (radius x i) ∂μ := by
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  have h := mean_neg_log_weight_le hP h1 (show 0 < d by omega)
  rw [mean_neg_log_weight_eq hP (by omega)] at h
  exact (div_le_iff₀ (sub_pos.mpr hd')).mpr (by linarith only [h])

/-- For admissible `P` and positive block sizes, apply the log tangent inequality
to the squared width and use that it dominates the squared radius. -/
theorem twice_mean_log_radius_le_log_second {m : Fin k → ℕ} (hP : Admissible P)
    (hm : ∀ i, 0 < m i) (i : Fin k) :
    2 * (∫ x, Real.log (radius x i) ∂uniform (body P m)) ≤ Real.log (second P m i) := by
  let _ := hP.uniform_probability hm
  have hs := second_pos hP hm i
  have hl := (LogWidth.integrable_log_radius hP hm i).const_mul (2 : ℝ)
  have hb := (hP.permitted_memLp hm i).integrable_sq.div_const (second P m i)
  have h : (∫ x, 2 * Real.log (radius x i) - Real.log (second P m i) ∂uniform (body P m)) ≤
      ∫ x, permitted P i x ^ 2 / second P m i - 1 ∂uniform (body P m) := by
    refine integral_mono_ae (hl.sub (integrable_const _)) (hb.sub (integrable_const _)) ?_
    filter_upwards [hP.ae_body m, Independent.ae_radius_pos hP (hm i)] with x hx hr
    have hrb : radius x i ≤ permitted P i x := hP.le_width hx i
    have hp := sq_pos_of_pos (hr.trans_le hrb)
    have ht := Real.log_le_sub_one_of_pos (div_pos hp hs)
    rw [Real.log_div hp.ne' hs.ne', Real.log_pow, Nat.cast_ofNat] at ht
    exact (sub_le_sub (mul_le_mul_of_nonneg_left (Real.log_le_log hr hrb)
      (by norm_num : (0 : ℝ) ≤ 2)) le_rfl).trans ht
  rw [integral_sub hl (integrable_const _), integral_sub hb (integrable_const _),
    integral_const_mul, integral_div] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  change _ ≤ second P m i / second P m i - 1 at h
  rw [div_self hs.ne', sub_self] at h
  exact sub_nonpos.mp h

/-- For admissible `P` normalized at one and equal sizes `d ≥ 2`, the
normalizer is bounded below uniformly in the region and block size. -/
theorem normalizer_lower (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d) :
    -(8 * 2 ^ k) ≤ normalizer P (equal k d) := by
  have hm : ∀ i, 0 < equal k d i := fun _ => show 0 < d by omega
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  calc
    _ ≤ (d : ℝ) * (2 * (-(2 * 2 ^ k) / ((d : ℝ) - 1))) := by
      rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (by linarith : 0 < (d : ℝ) - 1)]
      linarith only [mul_le_mul_of_nonneg_right hd' (show 0 ≤ (2 : ℝ) ^ k by positivity)]
    _ ≤ (d : ℝ) * (2 * ∑ i, ∫ x, Real.log (radius x i) ∂μ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sum_mean_log_radius_lower hP h1 hd) (by norm_num)) (by positivity)
    _ ≤ _ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (twice_mean_log_radius_le_log_second hP hm i) (by positivity)

/-- For admissible `P` normalized at one and positive equal sizes, the
supporting simplex bounds the sum of the mean radii by the number of blocks. -/
theorem sum_mean_radius_le (hP : Admissible P) (h1 : AtOne P) (hd : 0 < d) :
    (∑ i, ∫ x, radius x i ∂μ) ≤ (k : ℝ) := by
  have hm : ∀ i, 0 < equal k d i := fun _ => hd
  let _ := hP.uniform_probability hm
  have hi (i : Fin k) : Integrable (fun x => radius x i) μ :=
    (hP.continuous_l2 hm ((continuous_apply i).comp continuous_radius)).integrable
      (by norm_num)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  calc
    _ ≤ ∫ _x, (k : ℝ) ∂μ := by
      refine integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i)) (integrable_const _) ?_
      filter_upwards [hP.ae_body (equal k d)] with x hx
      simpa only [Pi.one_apply, div_one] using
        Level.sum_div_le_of_prod_max hP.convex h1.1 (fun _ => zero_lt_one)
          (by simpa using h1.2) (show radius x ∈ P from hx)
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

/-- For admissible `P` and equal sizes `d ≥ 4`, the width variance bound gives
an affine upper bound in terms of the mean radius. -/
private lemma log_second_upper (hP : Admissible P) (hd : 4 ≤ d) (i : Fin k) :
    (d : ℝ) * Real.log (second P (equal k d) i) ≤
      8 + 2 * ((∫ x, radius x i ∂μ) * ((d : ℝ) + 1) - d) := by
  have hm : ∀ i, 0 < equal k d i := fun _ => show 0 < d by omega
  have hd' : (0 : ℝ) < d := by positivity
  have hv : v P (equal k d) i * d ≤ 8 :=
    (le_div_iff₀ hd').mp (Prior.v_le hP (m := equal k d) (fun _ => hd) i)
  have hb : (∫ x, radius x i ∂μ) * ((d : ℝ) + 1) = meanWidth P (equal k d) i * d := by
    rw [Prior.mean_radius hP (hm i)]
    simp only [equal, mul_assoc, div_mul_cancel₀ _ (by positivity : (d : ℝ) + 1 ≠ 0)]
  have hs := log_second_bound hP hm i
  have hl := Real.log_le_sub_one_of_pos (hP.meanWidth_pos hm i)
  linarith only [hv, hb, mul_le_mul_of_nonneg_left hs hd'.le,
    mul_le_mul_of_nonneg_left hl hd'.le]

/-- For admissible `P` normalized at one and equal sizes `d ≥ 4`, the
normalizer is at most ten times the block count. -/
theorem normalizer_upper (hP : Admissible P) (h1 : AtOne P) (hd : 4 ≤ d) :
    normalizer P (equal k d) ≤ 10 * (k : ℝ) := by
  calc
    _ ≤ ∑ i, (8 + 2 * ((∫ x, radius x i ∂μ) * ((d : ℝ) + 1) - d)) :=
      Finset.sum_le_sum fun i _ => log_second_upper hP hd i
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right (sum_mean_radius_le hP h1 (show 0 < d by omega))
        (by positivity : 0 ≤ (d : ℝ) + 1)]

/-- Explicit uniform bound for admissible `P` normalized at one and equal sizes `d ≥ 4`. -/
theorem abs_normalizer_le (hP : Admissible P) (h1 : AtOne P) (hd : 4 ≤ d) :
    |normalizer P (equal k d)| ≤ max (8 * 2 ^ k) (10 * (k : ℝ)) :=
  abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (normalizer_lower hP h1 (by omega)),
    (normalizer_upper hP h1 hd).trans (le_max_right _ _)⟩

/-- Section 4 uniform normalization for any fixed positive number of equal blocks. -/
theorem uniform_normalizer : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ d : ℕ in atTop, ∀ P : Set (Radii k), Admissible P → AtOne P →
      |normalizer P (equal k d)| ≤ C := by
  intro k _
  refine ⟨max (8 * 2 ^ k) (10 * (k : ℝ)), ?_, ?_⟩
  · exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  · filter_upwards [eventually_ge_atTop 4] with d hd
    exact fun _ hP h1 => abs_normalizer_le hP h1 hd

end BlockMax.Normalizer
