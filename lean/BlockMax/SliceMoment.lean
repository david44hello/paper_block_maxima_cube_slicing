-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.ConditionalDet
public import BlockMax.CompactMean
public import BlockMax.PivotFiber
public import BlockMax.Ridge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
namespace BlockMax.SliceMoment
open PivotFiber MidpointLaw ConditionalDet
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Set (ι → ℝ)} {k : ℕ}

omit [DecidableEq ι] in
lemma centered (hk : MeasurableSet K) (s : ι → ℝ) (i : ι) :
    (∫ t, t i ∂uniform (slice K s)) = 0 := by
  let g := (slice K s).indicator (fun t => t i)
  have hg (t : ι → ℝ) : g (-t) = -g t := by
    have hs : -t ∈ slice K s ↔ t ∈ slice K s := by simp [slice,sub_eq_add_neg,and_comm]
    by_cases ht : t ∈ slice K s <;> simp [g,ht,hs]
  have h := integral_neg_eq_self g volume
  simp_rw [hg, integral_neg] at h
  have hz : ∫ t, g t = 0 := by linarith
  rw [uniform,integral_smul_measure,← integral_indicator (measurableSet_slice hk s),hz,smul_zero]

omit [DecidableEq ι] in
lemma quad_integral (hk : IsCompact K) (hv : 0 < volume K)
    (h0 : ∀ i, ∫ x, x i ∂uniform K = 0) (M : Matrix ι ι ℝ) :
    (M * ((3:ℝ) • cov K)).trace = 3 * ∫ x, x ⬝ᵥ (M *ᵥ x) ∂uniform K := by
  let _ := MidpointLaw.uniform_probability hv hk.measure_lt_top
  let f (i j : ι) (x : ι → ℝ) := M i j * (x j * x i)
  have hi (i j) : Integrable (f i j) (uniform K) := by
    have hc : Continuous (f i j) := by unfold f; fun_prop
    exact CompactMean.integrable (μ := uniform K) hk
      (Measure.ae_smul_measure (ae_restrict_mem hk.measurableSet) _) hc
  have he (x : ι → ℝ) : x ⬝ᵥ (M *ᵥ x) = ∑ i, ∑ j, f i j x := by
    simp only [dotProduct,mulVec,Finset.mul_sum,f]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j),Finset.mul_sum,diag_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.smul_apply,smul_eq_mul,cov,of_apply,covariance,h0,sub_zero,
    f,integral_const_mul]
  ring

def pivot (K : Set (ι → ℝ)) := (3:ℝ) • cov K

def updated (K : Set (ι → ℝ)) (B : Matrix (Fin k) ι ℝ) :=
  1 + B * pivot K * Bᵀ

def localCost (K : Set (ι → ℝ)) (B : Matrix (Fin k) ι ℝ) (x : ι → ℝ) :=
  Real.log (updated K B).det + 2 * Ridge.quad (updated K B) (B *ᵥ x)

def widthCost (K : Set (ι → ℝ)) (B : Matrix (Fin k) ι ℝ) (x : ι → ℝ) :=
  ∑ j, ∑ i, B j i ^ 2 * (half K i x)^2

omit [DecidableEq ι] in
lemma gram (hp : (pivot K).PosDef) (B : Matrix (Fin k) ι ℝ) :
    (updated K B-1).PosSemidef := by
  rw [updated,add_sub_cancel_left]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hp.posSemidef.mul_mul_conjTranspose_same B

omit [DecidableEq ι] in
lemma updated_pos (hp : (pivot K).PosDef) (B : Matrix (Fin k) ι ℝ) :
    (updated K B).PosDef :=
  PosDef.one.add_posSemidef (by simpa [updated] using gram hp B)

omit [DecidableEq ι] in
lemma local_mean_le (hk : IsCompact K) (hv : 0 < volume K)
    (h0 : ∀ i, ∫ x, x i ∂uniform K = 0) (B : Matrix (Fin k) ι ℝ) :
    (∫ x, localCost K B x ∂uniform K) ≤ Real.log (updated K B).det + k := by
  let _ := MidpointLaw.uniform_probability hv hk.measure_lt_top
  have hp : (pivot K).PosDef := (cov_posDef hk hv).smul (by norm_num : (0:ℝ) < 3)
  let A := (updated K B)⁻¹
  let f := fun x => Ridge.quad (updated K B) (B *ᵥ x)
  have hf : Integrable f (uniform K) := CompactMean.integrable (μ := uniform K) hk
    (Measure.ae_smul_measure (ae_restrict_mem hk.measurableSet) _)
    ((Ridge.quad_cont _).comp B.mulVecLin.continuous_of_finiteDimensional)
  have he (x) : f x = x ⬝ᵥ ((Bᵀ*A*B) *ᵥ x) := by
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_transpose_mulVec,dotProduct_comm]
    rfl
  have htr : (A * (B * pivot K * Bᵀ)).trace = 3 * ∫ x, f x ∂uniform K := by
    simp_rw [he]
    rw [← quad_integral hk hv h0]
    change _ = (Bᵀ * A * B * pivot K).trace
    rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc A,trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  have hu : (A * (B * pivot K * Bᵀ)).trace ≤ (k:ℝ) :=
    (trace_observation_le_card hp B).trans_eq (by simp)
  change (∫ x, Real.log (updated K B).det + 2 * f x ∂uniform K) ≤ _
  rw [integral_add (integrable_const _) (hf.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul]
  linarith only [htr,hu,Nat.cast_nonneg (α := ℝ) k]


/-- A diagonal matrix of the expected squared half-lengths gives a lower
bound on the determinant, with an additional term for any linear observation. -/
theorem slice_lower (hk : IsCompact K) (hc : Convex ℝ K) (hv : 0 < volume K)
    (h0 : ∀ i, ∫ x, x i ∂uniform K = 0) (B : Matrix (Fin k) ι ℝ) :
    (∑ i, ∫ x, Real.log ((half K i x)^2) ∂uniform K) +
        (∫ x, localCost K B x ∂uniform K) ≤
      Real.log (pivot K).det + (∫ x, widthCost K B x ∂uniform K) + k := by
  let _ := MidpointLaw.uniform_probability hv hk.measure_lt_top
  let D := fun i => ∫ x, half K i x ^ 2 ∂uniform K
  have hD (i) : 0 < D i := integral_half_sq_pos hk hc hv i
  have hp : (pivot K).PosDef := (cov_posDef hk hv).smul (by norm_num : (0:ℝ)<3)
  have ht : ((pivot K)⁻¹ * diagonal D).trace ≤ Fintype.card ι := by
    simpa [trace,mul_diagonal,pivot,D] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => inv_diag hk hc hv i)
  have hl := logdet_observation_le hp (PosDef.diagonal hD) ht B
  rw [det_diagonal,Real.log_prod (fun i _ => (hD i).ne')] at hl
  have he : (B * diagonal D * Bᵀ).trace = ∫ x, widthCost K B x ∂uniform K := by
    have hi (j i) (_ : i ∈ Finset.univ) := (integrable_half_sq hk hv i).const_mul (B j i ^ 2)
    unfold widthCost
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (hi j))]
    unfold trace
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ (hi j),diag_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul,mul_diagonal,transpose_apply]
    unfold D
    ring
  have hh : (∑ i, ∫ x, Real.log ((half K i x)^2) ∂uniform K) ≤ ∑ i, Real.log (D i) :=
    Finset.sum_le_sum fun i _ => (Real.le_log_iff_exp_le (hD i)).mpr
      (exp_integral_log_half_sq_le hk hc hv i)
  rw [he] at hl
  have hm := local_mean_le hk hv h0 B
  unfold updated at hm
  linarith only [hl,hh,hm]

end BlockMax.SliceMoment
