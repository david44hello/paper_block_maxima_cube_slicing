-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.PivotComplete

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
namespace BlockMax.PivotGain
open PairLaw MidpointLaw PivotFiber Scalar
variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

/-- The clipped relative error in predicting a half-length. -/
def risk (y q : ℝ) := min 1 ((y/q - 1)^2)

lemma risk_nn (y q : ℝ) : 0 ≤ risk y q := le_min zero_le_one (sq_nonneg _)
lemma risk_le (y q : ℝ) : risk y q ≤ 1 := min_le_left _ _

lemma risk_upper {y a : ℝ} (hy : 0 < y) (ha : 0 < a) :
    risk y (Real.sqrt a) ≤ (y^2 / a - 1) - Real.log (y^2) + Real.log a := by
  have hs := Real.sqrt_pos.mpr ha
  have he := Real.log_le_sub_one_of_pos (div_pos hy hs)
  rw [Real.log_div hy.ne' hs.ne',Real.log_sqrt ha.le] at he
  have hx : (y / Real.sqrt a)^2 = y^2 / a := by rw [div_pow,Real.sq_sqrt ha.le]
  refine (min_le_right _ _).trans ?_
  rw [Real.log_pow,Nat.cast_ofNat]
  linarith only [he,hx]

lemma clipped_integrable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {y q : X → ℝ} (hy : Measurable y) (hq : Measurable q) :
    Integrable (fun x => risk (y x) (q x)) μ := by
  refine Integrable.of_bound (by apply Measurable.aestronglyMeasurable; unfold risk; fun_prop) 1 (ae_of_all _ fun x => ?_)
  exact (Real.norm_of_nonneg (risk_nn _ _)).le.trans (risk_le _ _)

private lemma jensen_gap {ι : Type} [Fintype ι] [DecidableEq ι] {S : Set (ι → ℝ)}
    (hk : IsCompact S) (hc : Convex ℝ S) (hv : 0 < volume S) (a : ι) :
    let Q := ∫ t, half S a t ^ 2 ∂uniform S
    (∫ t, Real.log (half S a t ^ 2) ∂uniform S) +
      (∫ t, risk (half S a t) (Real.sqrt Q) ∂uniform S) ≤ Real.log Q := by
  intro Q
  let _ := uniform_probability hv hk.measure_lt_top
  have hQ : 0 < Q := integral_half_sq_pos hk hc hv a
  have hf := integrable_half_sq hk hv a
  have hl := integrable_log_half_sq hk a
  have hm := measurable_half hk.measurableSet a
  have hr := clipped_integrable (μ := uniform S) hm (measurable_const (a := Real.sqrt Q))
  have hu : Integrable (fun x => half S a x ^ 2 / Q - 1) (uniform S) :=
    (hf.div_const _).sub (integrable_const _)
  have he : (∫ t, half S a t ^ 2 / Q - 1 ∂uniform S) = 0 := by
    rw [integral_sub (hf.div_const _) (integrable_const _),integral_div,integral_const,
      probReal_univ,one_smul,show (∫ t, half S a t ^ 2 ∂uniform S) = Q from rfl,
      div_self hQ.ne',sub_self]
  rw [← integral_add hl hr]
  refine (integral_mono_ae (hl.add hr) (hu.add (integrable_const (Real.log Q))) ?_).trans_eq ?_
  · filter_upwards [ae_half_pos hk hc a] with t ht
    simp only [Pi.add_apply]
    linarith only [risk_upper ht hQ]
  · change (∫ t, half S a t ^ 2 / Q - 1 + Real.log Q ∂uniform S) = _
    rw [integral_add hu (integrable_const _),he,integral_const,probReal_univ,one_smul,zero_add]

def length (P : Set (Radii k)) (a : Coord m) (p : Pair (Coord m)) :=
  ℓ (permitted P a.1 p.1) (permitted P a.1 p.2) (mid p a)

def predict (P : Set (Radii k)) (a : Coord m) (s : Point m) :=
  Real.sqrt (∫ t, length P a (PairLaw.join (s,t)) ^ 2 ∂uniform (slice (body P m) s))

def error (P : Set (Radii k)) (a : Coord m) (p : Pair (Coord m)) :=
  risk (length P a p) (predict P a (mid p))

lemma meas_length (hP : Admissible P) (a : Coord m) : Measurable (length P a) := by
  have h := Independent.measurable_permitted (m := m) hP a.1
  have hx : Measurable (fun p : Pair (Coord m) => permitted P a.1 p.1) := h.comp measurable_fst
  have hy : Measurable (fun p : Pair (Coord m) => permitted P a.1 p.2) := h.comp measurable_snd
  have hz := (measurable_pi_apply a).comp (show Measurable (mid (ι := Coord m)) from meas_split.fst)
  exact ((((hx.add hy).div_const _).sub (hz.abs.max ((hx.sub hy).div_const _).abs))).posPart

lemma meas_predict (hP : Admissible P) (a : Coord m) : Measurable (predict P a) :=
  (measurable_uniform_slice_integral (hP.body_compact m).measurableSet
    (((meas_length hP a).comp meas_join).pow_const 2)).sqrt

lemma meas_error (hP : Admissible P) (a : Coord m) : Measurable (error P a) := by
  have hy := meas_length hP a
  have hq : Measurable (fun p : Pair (Coord m) => predict P a (mid p)) :=
    (meas_predict hP a).comp meas_split.fst
  unfold error risk
  fun_prop

lemma int_error (hP : Admissible P) (hm : ∀ i, 0 < m i) (a : Coord m) :
    Integrable (error P a) (pairs (body P m)) := by
  let _ := hP.uniform_probability hm
  let _ : IsProbabilityMeasure (pairs (body P m)) := by unfold pairs; infer_instance
  exact clipped_integrable (meas_length hP a) ((meas_predict hP a).comp meas_split.fst)

lemma gain_local (hP : Admissible P) {s : Point m} (hv : 0 < volume (slice (body P m) s))
    (a : Coord m) :
    let S := slice (body P m) s
    (∫ t, logLength P a (PairLaw.join (s,t)) ∂uniform S) +
      (∫ t, error P a (PairLaw.join (s,t)) ∂uniform S) ≤
        Real.log (∫ t, half S a t ^ 2 ∂uniform S) := by
  intro S
  have hk := isCompact_slice (hP.body_compact m) s
  have hs : ∀ᵐ t ∂uniform S, t ∈ S :=
    Measure.ae_smul_measure (ae_restrict_mem hk.measurableSet) _
  have he : ∀ᵐ t ∂uniform S, length P a (PairLaw.join (s,t)) = half S a t := by
    filter_upwards [hs] with t ht
    have hm : mid (PairLaw.join (s,t)) = s := congrArg Prod.fst (split_join (s,t))
    rw [length,hm,half,show S = slice (body P m) s from rfl,slice_coord hP ht,PairSlice.half_length]
    rfl
  have hq : predict P a s = Real.sqrt (∫ t, half S a t ^ 2 ∂uniform S) :=
    congrArg Real.sqrt (integral_congr_ae (he.mono fun _ h => congrArg (· ^ 2) h))
  have hl := integral_congr_ae (hs.mono fun t ht => length_join hP ht a)
  rw [hl]
  refine le_trans (add_le_add_right (le_of_eq ?_) _)
    (jensen_gap hk (convex_slice (hP.body_convex _) s) hv a)
  apply integral_congr_ae
  filter_upwards [he] with t ht
  rw [error,ht,show mid (PairLaw.join (s,t)) = s from congrArg Prod.fst (split_join (s,t)),hq]


/-- The gain over the sum of the average log lengths dominates a sum
of bounded prediction errors under the original pair law. -/
theorem pivot_gain (hP : Admissible P) (hm : ∀ i, 0 < m i) :
    (∑ i,(m i:ℝ)*Symbols.avgLogLength P m i) +
      (∑ a, ∫ p, error P a p ∂pairs (body P m)) ≤ pivotMean (body P m) := by
  let K := body P m
  have hk := hP.body_compact m
  have hv := hP.volume_pos hm
  have hb (a : Coord m) : Integrable (logLength P a) (pairs K) ∧
      (∫ p, logLength P a p ∂pairs K) = Symbols.avgLogLength P m a.1 :=
    ScalarMean.logLength_mean hP hm a.1 a.2
  have hl a := integral_pairs hk hv (logLength_meas hP a) (hb a).1
  have he a := integral_pairs hk hv (meas_error hP a) (int_error hP hm a)
  have hs : (∑ a : Coord m, ∫ p, logLength P a p ∂pairs K) =
      ∑ i,(m i:ℝ)*Symbols.avgLogLength P m i := by
    simp_rw [fun a => (hb a).2]
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← hs,show pivotMean K = ∫ s,Real.log ((3:ℝ) • cov (slice K s)).det ∂midLaw K from
    (integral_midLaw hk.measurableSet _).symm]
  unfold K
  simp_rw [fun a => (hl a).2,fun a => (he a).2]
  have h₁ := integrable_finsetSum Finset.univ (fun a _ => (hl a).1)
  have h₂ := integrable_finsetSum Finset.univ (fun a _ => (he a).1)
  rw [← integral_finsetSum _ (fun a _ => (hl a).1),← integral_finsetSum _ (fun a _ => (he a).1),
    ← integral_add h₁ h₂]
  apply integral_mono_ae (h₁.add h₂) (pivot_integrable hk hv)
  filter_upwards [ae_slice_volume hk.measurableSet] with s h
  simp only [Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  exact (Finset.sum_le_sum fun a _ => gain_local hP h.1 a).trans
    (sum_log_integral_half_sq_le_log_det (isCompact_slice hk s)
      (convex_slice (hP.body_convex _) s) h.1)

end BlockMax.PivotGain
