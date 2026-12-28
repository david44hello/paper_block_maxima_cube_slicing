-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.CubeGap

@[expose] public section
noncomputable section

namespace BlockMax.CubeMid

open MeasureTheory Set Real CubeGap

/-! # Midpoint comparisons for boxes

Version 1.00. The slice has signed half-widths `a i - |s i|`. Taking positive parts
in the volume formula gives a product of triangular densities, including at the boundary.
-/

/-- The nonnegative half-length of the one-dimensional slice at midpoint `u`. -/
def tent (b u : ℝ) : ℝ := (b - |u|)⁺

/-- The scalar midpoint density for an interval of positive half-width `b`. -/
def triangle (b u : ℝ) : ℝ := tent b u / b ^ 2

section Geometry

variable {ι : Type} {a : ι → ℝ}

/-- Signed half-widths describe the entire slice, including empty slices. -/
theorem slice_symm (a s : ι → ℝ) :
    slice (Icc (-a) a) s = Icc (-(fun i => a i - |s i|)) (fun i => a i - |s i|) := by
  ext t
  simp only [slice, mem_ofPred_eq, mem_Icc, Pi.le_def, Pi.neg_apply, Pi.add_apply,
    Pi.sub_apply, ← forall_and]
  apply forall_congr'
  intro i
  rcases le_total 0 (s i) with hi | hi
  · rw [abs_of_nonneg hi]
    grind
  · rw [abs_of_nonpos hi]
    grind

variable [Fintype ι]

/-- For positive half-widths the midpoint density factors at every point. -/
theorem midDensity_symm (ha : ∀ i, 0 < a i) (s : ι → ℝ) :
    midDensity (Icc (-a) a) s = ∏ i, triangle (a i) (s i) := by
  rw [midDensity, slice_symm, volume_real_symm ha, Measure.real, volume_symm,
    ENNReal.toReal_prod, ← Finset.prod_pow, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only [triangle, tent]
  rcases le_total 0 (a i - |s i|) with h | h
  · rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) h), posPart_eq_self.mpr h]
    ring_nf
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h),
      posPart_eq_zero.mpr h]
    simp

/-- For a positive box, a nonzero midpoint density forces all slice half-widths positive. -/
theorem slice_pos (ha : ∀ i, 0 < a i) {s : ι → ℝ} (hs : midDensity (Icc (-a) a) s ≠ 0) :
    ∀ i, 0 < a i - |s i| := by
  rw [midDensity_symm ha] at hs
  intro i
  by_contra! h
  apply hs
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by
    simp [triangle, tent, posPart_eq_zero.mpr h])

variable [DecidableEq ι]

/-- For positive half-widths the density times the slice gap vanishes everywhere. -/
theorem weighted_gap_symm (ha : ∀ i, 0 < a i) (s : ι → ℝ) :
    midDensity (Icc (-a) a) s * gap (slice (Icc (-a) a) s) = 0 := by
  by_cases hs : midDensity (Icc (-a) a) s = 0
  · rw [hs, zero_mul]
  rw [slice_symm, gap_symm (a := fun i => a i - |s i|) (slice_pos ha hs), mul_zero]

/-- The combined gap vanishes for a symmetric box of positive half-widths. -/
theorem combined_symm (ha : ∀ i, 0 < a i) : combined (Icc (-a) a) = 0 := by
  simp only [combined, gap_symm ha, weighted_gap_symm ha, integral_zero, mul_zero, sub_zero]

end Geometry

/-- The combined gap is zero for a coordinate box and arbitrary block sizes. -/
theorem combined_body_of_box {k : ℕ} {P : Set (Radii k)} (hP : Box P) (m : Fin k → ℕ) :
    combined (body P m) = 0 := by
  obtain ⟨a, ha, rfl⟩ := hP
  rw [body_Icc (fun i => (ha i).le)]
  exact combined_symm (fun c : Coord m => ha c.1)

section Scalar

variable {b : ℝ}

/-- A transform vanishing at zero is supported on the two slopes of the tent. -/
private theorem support_tent_comp {g : ℝ → ℝ} (hg0 : g 0 = 0) :
    Function.support (fun u => g (tent b u)) ⊆ Ioc (-b) b := by
  intro u hu
  have h : |u| < b := by
    by_contra! h
    have hz : tent b u = 0 := posPart_eq_zero.mpr (sub_nonpos.mpr h)
    exact hu ((congrArg g hz).trans hg0)
  exact ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩

/-- The slice half-length is continuous for any width. -/
theorem continuous_tent (b : ℝ) : Continuous (tent b) := by
  change Continuous (fun u : ℝ => max (b - |u|) 0)
  fun_prop

/-- Continuous transforms of the tent vanishing at zero are integrable. -/
private theorem integrable_tent_comp (b : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) :
    Integrable (fun u => g (tent b u)) := by
  apply (integrableOn_iff_integrable_of_support_subset (support_tent_comp hg0)).mp
  exact (hg.comp (continuous_tent b)).integrableOn_Ioc

/-- For positive height, reflection and substitution reduce both slopes to one integral. -/
private theorem integral_tent_comp (hb : 0 < b) {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : g 0 = 0) :
    (∫ u, g (tent b u)) = 2 * ∫ t in (0 : ℝ)..b, g t := by
  have hc : Continuous (fun u => g (tent b u)) := hg.comp (continuous_tent b)
  have hr : (∫ u in (0 : ℝ)..b, g (tent b u)) = ∫ t in (0 : ℝ)..b, g t := by
    calc
      _ = ∫ u in (0 : ℝ)..b, g (b - u) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hb.le] at hu
        dsimp only [tent]
        rw [abs_of_nonneg hu.1, posPart_eq_self.mpr (sub_nonneg.mpr hu.2)]
      _ = _ := by rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  have hl : (∫ u in (-b)..0, g (tent b u)) = ∫ t in (0 : ℝ)..b, g t := by
    refine Eq.trans ?_ hr
    simpa only [tent, abs_neg, neg_zero] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := b) (fun u => g (tent b u))).symm
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (support_tent_comp hg0),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-b) 0) (hc.intervalIntegrable 0 b), hl, hr, two_mul]

/-- The logarithmic moment on a single slope of positive height. -/
private theorem integral_mul_log (hb : 0 < b) :
    (∫ x in (0 : ℝ)..b, x * log x) = b ^ 2 / 2 * log b - b ^ 2 / 4 := by
  let v := fun x : ℝ => x * (x * log x) / 2 - x ^ 2 / 4
  have hv : Continuous v :=
    (continuous_id.mul Real.continuous_mul_log |>.div_const 2).sub
      ((continuous_id.pow 2).div_const 4)
  have hd : ∀ x ∈ Ioo (0 : ℝ) b, HasDerivAt v (x * log x) x := by
    intro x hx
    have h := (((hasDerivAt_id' x).mul (Real.hasDerivAt_mul_log hx.1.ne')).div_const 2).sub
      (((hasDerivAt_id' x).pow 2).div_const 4)
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le hv.continuousOn hd
    (Real.continuous_mul_log.intervalIntegrable _ _)]
  dsimp [v]
  ring

/-- For any width the triangular density is integrable. -/
theorem integrable_triangle (b : ℝ) : Integrable (triangle b) :=
  (integrable_tent_comp b (g := fun x => x) continuous_id rfl).div_const _

/-- For positive half-width the triangular density has mass one. -/
theorem integral_triangle (hb : 0 < b) : (∫ u, triangle b u) = 1 := by
  unfold triangle
  rw [integral_div, integral_tent_comp hb (g := fun x => x) continuous_id rfl, integral_id]
  field_simp
  ring

/-- The density absorbs the logarithmic singularity at both endpoints. -/
theorem integrable_triangle_log_tent (b : ℝ) :
    Integrable (fun u => triangle b u * log (tent b u)) := by
  simp_rw [triangle, div_mul_eq_mul_div]
  exact (integrable_tent_comp b Real.continuous_mul_log (by simp)).div_const _

/-- For positive half-width the expected log half-length is `log b - 1/2`. -/
theorem integral_triangle_log_tent (hb : 0 < b) :
    (∫ u, triangle b u * log (tent b u)) = log b - 1 / 2 := by
  simp_rw [triangle, div_mul_eq_mul_div]
  rw [integral_div, integral_tent_comp hb Real.continuous_mul_log (by simp), integral_mul_log hb]
  field_simp
  ring

end Scalar

section Product

variable {ι : Type} [Fintype ι] {a : ι → ℝ}

/-- The midpoint density of a positive box is integrable over the full space. -/
theorem integrable_midDensity_symm (ha : ∀ i, 0 < a i) :
    Integrable (midDensity (Icc (-a) a)) := by
  rw [funext (midDensity_symm ha), volume_pi]
  exact Integrable.fintype_prod (f := fun i => triangle (a i))
    (fun i => integrable_triangle (a i))

/-- For positive half-widths, the product density has mass one. -/
theorem integral_midDensity_symm (ha : ∀ i, 0 < a i) :
    (∫ s, midDensity (Icc (-a) a) s) = 1 := by
  rw [funext (midDensity_symm ha),
    integral_fintype_prod_volume_eq_prod (E := fun _ : ι => ℝ) (fun i => triangle (a i))]
  exact Finset.prod_eq_one fun i _ => integral_triangle (ha i)

/-- With positive widths, a single weighted log half-length has its scalar integral. -/
theorem coord_log_tent_symm (ha : ∀ i, 0 < a i) (i : ι) :
    Integrable (fun s => midDensity (Icc (-a) a) s * log (tent (a i) (s i))) ∧
    (∫ s, midDensity (Icc (-a) a) s * log (tent (a i) (s i))) = log (a i) - 1 / 2 := by
  classical
  let f := fun (j : ι) (u : ℝ) =>
    triangle (a j) u * (if j = i then log (tent (a j) u) else 1)
  have he : (fun s => midDensity (Icc (-a) a) s * log (tent (a i) (s i))) =
      (fun s : ι → ℝ => ∏ j, f j (s j)) := by
    funext s
    simp only [f, Finset.prod_mul_distrib, Fintype.prod_ite_eq', midDensity_symm ha]
  rw [he]
  constructor
  · rw [volume_pi]
    apply Integrable.fintype_prod (f := f)
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [f, ite_true] using integrable_triangle_log_tent (a i)
    · simpa only [f, ite_eq_right hj, mul_one] using integrable_triangle (a j)
  · rw [integral_fintype_prod_volume_eq_prod (E := fun _ : ι => ℝ) f,
      Finset.prod_eq_single i]
    · simpa only [f, ite_true] using integral_triangle_log_tent (ha i)
    · intro j _ hj
      simpa only [f, ite_eq_right hj, mul_one] using integral_triangle (ha j)
    · simp

/-- Integrate an affine function of the sum of log slice half-lengths on a positive box.
Only values at midpoints with nonzero density are required. -/
private theorem integral_affine_log_tent (ha : ∀ i, 0 < a i) (c d : ℝ) (g : (ι → ℝ) → ℝ)
    (hg : ∀ s, midDensity (Icc (-a) a) s ≠ 0 →
      g s = c * (∑ i, log (tent (a i) (s i))) + d) :
    Integrable (fun s => midDensity (Icc (-a) a) s * g s) ∧
    (∫ s, midDensity (Icc (-a) a) s * g s) =
      c * ((∑ i, log (a i)) - (Fintype.card ι : ℝ) / 2) + d := by
  let p := midDensity (Icc (-a) a)
  let f := fun (i : ι) (s : ι → ℝ) => p s * log (tent (a i) (s i))
  have hf : ∀ i ∈ Finset.univ, Integrable (f i) := fun i _ => (coord_log_tent_symm ha i).1
  have hsum : (∫ s, ∑ i, f i s) = (∑ i, log (a i)) - (Fintype.card ι : ℝ) / 2 := by
    rw [integral_finsetSum _ hf]
    simp only [f, p, (coord_log_tent_symm ha _).2, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  have he : (fun s => midDensity (Icc (-a) a) s * g s) =
      (fun s => c * (∑ i, f i s) + p s * d) := by
    funext s
    dsimp only [f, p]
    rw [← Finset.mul_sum]
    by_cases hs : midDensity (Icc (-a) a) s = 0
    · simp [hs]
    rw [hg s hs]
    ring
  have h₁ := (integrable_finsetSum _ hf).const_mul c
  have h₂ := (integrable_midDensity_symm ha).mul_const d
  rw [he]
  refine ⟨h₁.add h₂, ?_⟩
  rw [integral_add h₁ h₂, integral_const_mul, hsum, integral_mul_const,
    integral_midDensity_symm ha, one_mul]

end Product

section Gains

variable {ι : Type} [Fintype ι] {a : ι → ℝ}

/-- For positive widths, expand the log density wherever the density is nonzero. -/
theorem log_midDensity_symm (ha : ∀ i, 0 < a i) {s : ι → ℝ}
    (hs : midDensity (Icc (-a) a) s ≠ 0) :
    log (midDensity (Icc (-a) a) s) =
      (∑ i, log (tent (a i) (s i))) - 2 * ∑ i, log (a i) := by
  rw [midDensity_symm ha] at hs ⊢
  have h := Finset.prod_ne_zero_iff.mp hs
  rw [Real.log_prod h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have ht : tent (a i) (s i) ≠ 0 := (div_ne_zero_iff.mp (h i hi)).1
  rw [triangle, Real.log_div ht (pow_ne_zero _ (ha i).ne'), Real.log_pow]
  norm_num

/-- The entropy integrand of a positive box is integrable with the stated integral. -/
theorem integral_midDensity_mul_log_symm (ha : ∀ i, 0 < a i) :
    Integrable (fun s => midDensity (Icc (-a) a) s * log (midDensity (Icc (-a) a) s)) ∧
    (∫ s, midDensity (Icc (-a) a) s * log (midDensity (Icc (-a) a) s)) =
      -(∑ i, log (a i)) - (Fintype.card ι : ℝ) / 2 := by
  have h := integral_affine_log_tent ha 1 (-(2 * ∑ i, log (a i)))
    (fun s => log (midDensity (Icc (-a) a) s)) (fun _ hs => by
      rw [log_midDensity_symm ha hs, one_mul, sub_eq_add_neg])
  exact ⟨h.1, h.2.trans (by ring)⟩

/-- For positive half-widths the entropy is the sum of their logs plus half the dimension. -/
theorem midEntropy_symm (ha : ∀ i, 0 < a i) :
    midEntropy (Icc (-a) a) = (∑ i, log (a i)) + (Fintype.card ι : ℝ) / 2 := by
  rw [midEntropy, (integral_midDensity_mul_log_symm ha).2]
  ring

variable [DecidableEq ι]

/-- For positive widths the diagonal covariance gives an explicit log determinant. -/
theorem log_det_cov_symm (ha : ∀ i, 0 < a i) :
    log (cov (Icc (-a) a)).det =
      2 * (∑ i, log (a i)) - (Fintype.card ι : ℝ) * log 3 := by
  have hp : 0 < ∏ i, a i := Finset.prod_pos fun i _ => ha i
  rw [det_cov_symm ha, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Finset.prod_pow, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_prod (fun i _ => (ha i).ne')]
  norm_num

/-- For positive half-widths the log determinant of triple covariance is twice their log sum. -/
theorem log_det_three_cov_symm (ha : ∀ i, 0 < a i) :
    log ((3 : ℝ) • cov (Icc (-a) a)).det = 2 * ∑ i, log (a i) := by
  have hp : 0 < (cov (Icc (-a) a)).det := by
    rw [det_cov_symm ha]
    exact Finset.prod_pos fun i _ => div_pos (pow_pos (ha i) _) (by norm_num)
  rw [Matrix.det_smul, Real.log_mul (by positivity) hp.ne', Real.log_pow, log_det_cov_symm ha]
  ring

/-- The entropy gain is zero for every symmetric box with positive half-widths. -/
theorem entropyGain_symm (ha : ∀ i, 0 < a i) : entropyGain (Icc (-a) a) = 0 := by
  rw [entropyGain, midEntropy_symm ha, log_det_three_cov_symm ha]
  ring

/-- On a positive box, the weighted slice log determinant is integrable and its integral
is the log determinant of the original covariance minus the dimension. -/
theorem integral_log_det_slice_symm (ha : ∀ i, 0 < a i) :
    Integrable (fun s => midDensity (Icc (-a) a) s * log (cov (slice (Icc (-a) a) s)).det) ∧
    (∫ s, midDensity (Icc (-a) a) s * log (cov (slice (Icc (-a) a) s)).det) =
      log (cov (Icc (-a) a)).det - (Fintype.card ι : ℝ) := by
  have h := integral_affine_log_tent ha 2 (-((Fintype.card ι : ℝ) * log 3))
    (fun s => log (cov (slice (Icc (-a) a) s)).det) (fun s hs => by
      have hp := slice_pos ha hs
      rw [slice_symm, log_det_cov_symm (a := fun i => a i - |s i|) hp, sub_eq_add_neg]
      simp only [tent, posPart_eq_self.mpr (hp _).le])
  rw [log_det_cov_symm ha]
  exact ⟨h.1, h.2.trans (by ring)⟩

/-- The covariance gain is zero for every symmetric box with positive half-widths. -/
theorem covarianceGain_symm (ha : ∀ i, 0 < a i) : covarianceGain (Icc (-a) a) = 0 := by
  rw [covarianceGain, (integral_log_det_slice_symm ha).2]
  ring

end Gains

section Blocks

variable {k : ℕ} {P : Set (Radii k)}

/-- The entropy gain is zero for a coordinate box and arbitrary block sizes. -/
theorem entropyGain_body_of_box (hP : Box P) (m : Fin k → ℕ) :
    entropyGain (body P m) = 0 := by
  obtain ⟨a, ha, rfl⟩ := hP
  rw [body_Icc (fun i => (ha i).le)]
  exact entropyGain_symm (fun c : Coord m => ha c.1)

/-- The covariance gain is zero for a coordinate box and arbitrary block sizes. -/
theorem covarianceGain_body_of_box (hP : Box P) (m : Fin k → ℕ) :
    covarianceGain (body P m) = 0 := by
  obtain ⟨a, ha, rfl⟩ := hP
  rw [body_Icc (fun i => (ha i).le)]
  exact covarianceGain_symm (fun c : Coord m => ha c.1)

end Blocks

end BlockMax.CubeMid
