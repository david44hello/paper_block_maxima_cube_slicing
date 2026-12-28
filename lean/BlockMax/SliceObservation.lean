-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.SliceMoment
public import BlockMax.JointLower
public import BlockMax.Pivots
public import BlockMax.ScalarMean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped ENNReal
namespace BlockMax.SliceMoment
open MidpointLaw PairLaw JointBudget
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {K : Set (ι → ℝ)}

omit [DecidableEq ι] in
/-- An integrable upper bound for conditional means gives integrability
of a nonnegative measurable function under the original pair law. -/
theorem transfer (hk : IsCompact K) (hv : 0 < volume K) {f : Pair ι → ℝ}
    (hf : Measurable f) (hn : ∀ p, 0 ≤ f p)
    {g : (ι → ℝ) → ℝ} (hg : Integrable g (midLaw K))
    (hu : ∀ᵐ s ∂midLaw K, Integrable (fun t => f (PairLaw.join (s,t))) (uniform (slice K s)) ∧
      (∫ t, f (PairLaw.join (s,t)) ∂uniform (slice K s)) ≤ g s) :
    Integrable f (pairs K) ∧ (∫ p, f p ∂pairs K) ≤ ∫ s, g s ∂midLaw K := by
  have h0 : 0 ≤ᵐ[midLaw K] g := hu.mono fun s h => (integral_nonneg fun t => hn _).trans h.2
  have he : (∫⁻ p, ENNReal.ofReal (f p) ∂pairs K) ≤ ENNReal.ofReal (∫ s,g s ∂midLaw K) := by
    rw [pairs,lintegral_uniform_prod hk hv hf.ennreal_ofReal,
      ofReal_integral_eq_lintegral_ofReal hg h0]
    refine lintegral_mono_ae ?_
    filter_upwards [hu] with s h
    exact (ofReal_integral_eq_lintegral_ofReal h.1
      (ae_of_all _ fun t => hn _)).symm.le.trans (ENNReal.ofReal_le_ofReal h.2)
  have hi := (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
    (ae_of_all _ hn)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae h0)] at he
  exact ⟨hi,he⟩

omit [DecidableEq ι] in
theorem slice_gram (hk : IsCompact K) (s : ι → ℝ) (B : Matrix (Fin k) ι ℝ) :
    (updated (slice K s) B - 1).PosSemidef := by
  by_cases h : 0 < volume (slice K s)
  · exact gram ((cov_posDef (isCompact_slice hk s) h).smul (by norm_num : (0:ℝ)<3)) B
  have hz : uniform (slice K s) = 0 := by
    rw [uniform,Measure.restrict_eq_zero.mpr (not_lt.mp h |>.antisymm bot_le),smul_zero]
  have hc : cov (slice K s) = 0 := by
    ext i j
    simp [cov,covariance,hz]
  simpa [updated,pivot,hc] using (PosSemidef.zero : (0 : Mat k).PosSemidef)

lemma pos_of_gram {M : Mat k} (h : (M-1).PosSemidef) : M.PosDef := by
  simpa only [add_sub_cancel] using PosDef.one.add_posSemidef h

omit [DecidableEq ι] in
theorem measurable_updated (hk : MeasurableSet K) {B : (ι → ℝ) → Matrix (Fin k) ι ℝ}
    (hb : Measurable B) :
    Measurable (fun s => updated (slice K s) (B s)) := by
  have hm : Measurable (fun s => pivot (slice K s)) :=
    (measurable_const (a := (3:ℝ))).smul (measurable_cov_slice hk)
  have he := RandomMatrix.sandwich hb hm
  apply Measurable.of_eval_matrix
  intro i j
  exact measurable_const.add (he.eval_matrix (i := i) (j := j))

variable {d : ℕ} {P : Set (Radii k)}
local notation "dim" => equal k d
local notation "ν" => pairs (body P dim)

abbrev Observer (k d : ℕ) :=
  Point (equal k d) → Matrix (Fin k) (Coord (equal k d)) ℝ

def observation (P : Set (Radii k)) (B : Observer k d) (s : Point dim) :=
  updated (slice (body P dim) s) (B s)

def costWidth (P : Set (Radii k)) (B : Observer k d) (p : Pair (Coord dim)) :=
  ∑ j, ∑ i, B (mid p) j i ^ 2 *
    (Scalar.ℓ (permitted P i.1 p.1) (permitted P i.1 p.2) (mid p i))^2

lemma costWidth_join (hP : Admissible P) (B : Observer k d) (s : Point dim)
    {t : Point dim} (ht : t ∈ slice (body P dim) s) :
    costWidth P B (PairLaw.join (s,t)) = widthCost (slice (body P dim) s) (B s) t := by
  have hm : mid (PairLaw.join (s,t)) = s := congrArg Prod.fst (split_join (s,t))
  unfold costWidth widthCost
  rw [hm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [PivotFiber.half,slice_coord hP ht,PairSlice.half_length]
  rfl

lemma measurable_costWidth (hP : Admissible P) {B : Observer k d} (hb : Measurable B) :
    Measurable (costWidth P B) := by
  refine Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun i _ => ?_
  have h := Independent.measurable_permitted (m := dim) hP i.1
  have hm : Measurable (mid (ι := Coord dim)) := meas_split.fst
  have hx : Measurable (fun p : Pair (Coord dim) => permitted P i.1 p.1) := h.comp measurable_fst
  have hy : Measurable (fun p : Pair (Coord dim) => permitted P i.1 p.2) := h.comp measurable_snd
  have hz := (measurable_pi_apply i).comp hm
  have hu := ((hb.comp hm).eval_matrix (i := j) (j := i))
  have hℓ : Measurable (fun p : Pair (Coord dim) =>
      Scalar.ℓ (permitted P i.1 p.1) (permitted P i.1 p.2) (mid p i)) := by
    unfold Scalar.ℓ Scalar.R Scalar.H
    exact ((((hx.add hy).div_const _).sub (hz.abs.max ((hx.sub hy).div_const _).abs))).posPart
  exact (hu.pow_const 2).mul (hℓ.pow_const 2)

lemma meas_observed {B : Observer k d} {M : Point dim → Mat k} (hb : Measurable B)
    (hm : Measurable M) : Measurable (observed d M B) := by
  have h : Measurable (mid (ι := Coord dim)) := meas_split.fst
  exact (RandomMatrix.det (hm.comp h)).log.add
    (measurable_const.mul (RandomMatrix.quad (hm.comp h) (RandomMatrix.action (hb.comp h)
      meas_split.snd)))

end BlockMax.SliceMoment
