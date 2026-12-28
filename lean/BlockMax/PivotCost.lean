-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.ActualPivots
public import BlockMax.Normalizer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
namespace BlockMax.PivotCost
open Symbols Survival
variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

lemma correction_le (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k)
    {C : ℝ} (hc : Real.log (meanWidth P m i) - logMean P m i ≤ C * v P m i) :
    correction P m i ≤ (4+8*C)*v P m i := by
  let μ := uniform (body P m)
  let _ := hP.uniform_probability hm
  let b := relativeWidth P m i
  have hm₀ : Measurable b := (Independent.measurable_permitted hP i).div_const _
  have hid : IdentDistrib Prod.fst Prod.snd (μ.prod μ) (μ.prod μ) :=
    ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, by
      rw [Measure.map_fst_prod,Measure.map_snd_prod]⟩
  have he : (∫ p, b p.1 ∂μ.prod μ) = 1 := by
    rw [integral_fun_fst b,probReal_univ,one_smul]
    exact relwidth_mean hP hm i
  have hlog : (∫ p, Real.log (b p.1) ∂μ.prod μ) =
      logMean P m i - Real.log (meanWidth P m i) := by
    rw [integral_fun_fst (fun x => Real.log (b x)),probReal_univ,one_smul]
    exact (LogWidth.logMean_sub_log_meanWidth hP hm i).symm
  have hv : variance (b ∘ Prod.fst) (μ.prod μ) = v P m i := by
    rw [variance_eq_integral (hm₀.comp measurable_fst).aemeasurable]
    simp only [Function.comp_apply,he]
    rw [integral_fun_fst (fun x => (b x-1)^2),probReal_univ,one_smul]
    exact relwidth_square hP hm i
  have hq := (Scalar.integral_phi_q (hid.comp hm₀)
    (Measure.quasiMeasurePreserving_fst.ae (relwidth_pos hP hm i)) he
    ((relwidth_mem hP hm i).integrable_sq.comp_fst μ)
    ((LogWidth.integrable_log_permitted_div_meanWidth hP hm i).comp_fst μ)).2.2
  have heq (x y : ℝ) : Scalar.q (x / meanWidth P m i) (y / meanWidth P m i) = Scalar.q x y := by
    have hp := hP.meanWidth_pos hm i
    unfold Scalar.q
    rcases le_total x y with he | he
    · rw [min_eq_left he,max_eq_right he,min_eq_left (div_le_div_of_nonneg_right he hp.le),
        max_eq_right (div_le_div_of_nonneg_right he hp.le),div_div_div_cancel_right₀ hp.ne']
    · rw [min_eq_right he,max_eq_left he,min_eq_right (div_le_div_of_nonneg_right he hp.le),
        max_eq_left (div_le_div_of_nonneg_right he hp.le),div_div_div_cancel_right₀ hp.ne']
  rw [hv] at hq
  change (∫ p, Scalar.phi (Scalar.q (b p.1) (b p.2)) ∂μ.prod μ) ≤
    4*(v P m i - 2*(∫ p,Real.log (b p.1) ∂μ.prod μ)) at hq
  rw [hlog] at hq
  refine le_trans (le_of_eq ?_) (hq.trans (by linarith only [hc]))
  exact integral_congr_ae (ae_of_all _ fun _ => congrArg Scalar.phi (heq _ _).symm)

lemma width_cost (hP : Admissible P) (hm : ∀ i, 0 < m i)
    {C : ℝ} (hc : ∀ i, Real.log (meanWidth P m i) - logMean P m i ≤ C * v P m i) :
    normalizer P m - (5+10*C)*BlockMax.price P m ≤
      (Fintype.card (Coord m):ℝ) + ∑ i,(m i:ℝ) * avgLogLength P m i := by
  rw [normalizer,BlockMax.price,Finset.mul_sum,← Finset.sum_sub_distrib,
    dimension,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := add_le_add (cost_le hP hm i (hc i)) (correction_le hP hm i (hc i))
  unfold BlockMax.loss at hh
  unfold avgLogLength
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (m i))]

theorem uniform (k : ℕ) (hk : 1 ≤ k) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ d : ℕ in atTop, ∀ P : Set (Radii k), Admissible P → AtOne P →
    -B ≤ (Fintype.card (Coord (equal k d)):ℝ) +
      ∑ i,(d:ℝ) * avgLogLength P (equal k d) i := by
  obtain ⟨C,N,h⟩ := log_cost
  obtain ⟨D,hD,hn⟩ := Normalizer.uniform_normalizer k hk
  refine ⟨D+(5+10*|C|)*(k*8),by positivity,?_⟩
  filter_upwards [hn,eventually_ge_atTop N,eventually_ge_atTop 4] with d hnorm hN hd
  intro P hP h1
  have hm : ∀ i, 0 < equal k d i := fun _ => show 0 < d by omega
  have hC := h k hk P hP (equal k d) (fun _ => hN)
  have hb := width_cost hP hm (C := |C|) (fun i => (hC i).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Admissible.v_nonneg _ _ _)))
  have hp : BlockMax.price P (equal k d) ≤ k * (8:ℝ) := by
    refine le_trans (b := ∑ _ : Fin k, (8:ℝ)) ?_ (by simp)
    refine Finset.sum_le_sum fun i _ => ?_
    have hh := Prior.v_le hP (m := equal k d) (fun _ => hd) i
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq
      (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hm i).ne'))
  refine le_trans ?_ hb
  linarith only [(abs_le.mp (hnorm P hP h1)).1,
    mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 5+10*|C|)]

end BlockMax.PivotCost
