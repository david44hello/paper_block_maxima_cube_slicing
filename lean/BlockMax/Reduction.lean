-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.LogCost
public import BlockMax.RealBatch
public import BlockMax.ExpLoss
public import BlockMax.ConditionalCube

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
namespace BlockMax

/-- An exponential bound for the two-sided weighted width tail at an absolute threshold. -/
def TailEstimate : Prop :=
  ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∃ N : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ P : Set (Radii k),
    Admissible P → ∀ m : Fin k → ℕ, (∀ i, N ≤ m i) →
      ∀ i, weightedTail P m i ≤ Estimate.tailRate C c (m i) * v P m i

def FilteredVariance : Prop :=
  ∃ N : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ P : Set (Radii k), ∀ hP : Admissible P,
    ∀ m : Fin k → ℕ, ∀ hm : (∀ i, 0 < m i), (∀ i, N ≤ m i) →
      ∀ i, ∀ j < Exponential.count (m i), RealBatch.ProjectedBL hP hm i j

def ExponentialBudget : Prop :=
  ∃ N : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ P : Set (Radii k), Admissible P →
    ∀ m : Fin k → ℕ, (∀ i, N ≤ m i) → Exponential.Chain P m

section
variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ} {C c : ℝ}

lemma cost_bound (hP : Admissible P) (hm : ∀ i, 0 < m i) (hC : 0 ≤ C) (hc : 0 < c)
    (i : Fin k) (hb : 32^12 ≤ (m i : ℝ))
    (ht : weightedTail P m i ≤ Estimate.tailRate C c (m i) * v P m i) :
    Real.log (meanWidth P m i) - logMean P m i ≤ (2+C) * v P m i := by
  have hδ := (Inverse.paper_scale_bounds (q := 0) hb (by positivity)).2.2.1
  have h1 : Exponential.centralRadius (m i) ≤ 1/2 := hδ.trans (by norm_num)
  have hrate : Estimate.tailRate C c (m i) ≤ C :=
    mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith : -c ≤ 0) (by positivity)))
  rw [add_mul]
  exact (log_cost_from_tail hP hm i h1).trans (add_le_add le_rfl
    (ht.trans (mul_le_mul_of_nonneg_right hrate (Admissible.v_nonneg _ _ _))))

open Exponential in
lemma prefix_step (hP : Admissible P) (hm : ∀ i, 0 < m i) (hC : 0 ≤ C)
    (hb : ∀ i, 32^12 ≤ (m i:ℝ) ∧ ∀ j : ℕ, (j:ℝ) < (m i:ℝ) ^ (1/4:ℝ) →
      5 * Estimate.tailRate (C+3) (min c (1/32768)) (m i) * (2+(j:ℝ)) ≤ 1/2)
    (ht : ∀ i, weightedTail P m i ≤ Estimate.tailRate C c (m i) * v P m i)
    (hbl : ∀ i, ∀ j < count (m i), RealBatch.ProjectedBL hP hm i j) :
    Step P m stepConstant := by
  refine step_of_tails hP hm (fun i => (hb i).1) ?_
  intro i j hj a ha
  have hr := RealBatch.retain_all_prefixes hP hm i (hbl i) j hj a ha
  rw [scaled_variance hP hm i] at hr
  have hs : (∫ x in {x | centralRadius (m i) < |scaled P i x - 1|},
      (scaled P i x - 1)^2 ∂law P m) ≤ Estimate.tailRate C c (m i) * v P m i := by
    rw [ExpLoss.integral_scaled_tail hP]
    apply le_trans _ (ht i)
    exact setIntegral_mono_on (relwidth_square_integrable hP hm i).integrableOn
      (weightedTail_integrable hP hm i).integrableOn (widthBad_measurable hP m i)
      fun x _ => le_add_of_nonneg_right (abs_nonneg _)
  have hsum := ExpLoss.directsum hP i (C := C) (c := c) hC hs j hj a ha
  refine ⟨hr,Estimate.tailRate (C+3) (min c (1/32768)) (m i), ?_, ?_,
    (hb i).2 j (count_bound (hm i) hj ha).2⟩
  · have hmeas : MeasurableSet (Estimate.outside (centralRadius (m i)) (scaled (m := m) P i)) := by
      have hs' : Measurable (scaled P i : Experiment m → ℝ) :=
        ((Independent.measurable_permitted hP i).comp measurable_fst).div_const _
      exact measurableSet_lt measurable_const (hs'.sub_const _).abs
    rw [widthTail, Estimate.loss, integral_indicator hmeas]
    apply hs.trans
    apply mul_le_mul_of_nonneg_right _ (Admissible.v_nonneg _ _ _)
    exact mul_le_mul (by linarith : C ≤ C+3) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity)))
      (Real.exp_pos _).le (by positivity)
  · have hs' := Estimate.measurableSet_typical (m := (m i : ℝ))
      (q := (j * size (m i) + a : ℕ)) (priorSum_measurable P m i j a)
    have hm' := (past_le P m i j a) _ hs'.compl
    rw [sumTail, Estimate.loss, integral_indicator hm']
    simpa only [Estimate.typical, Set.compl_ofPred, not_le, Estimate.tailRate] using hsum

end

/-- A uniform logarithmic cost follows solely from the weighted tail estimate. -/
def LogEstimate : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ P : Set (Radii k),
    Admissible P → ∀ m : Fin k → ℕ, (∀ i, N ≤ m i) →
      ∀ i, Real.log (meanWidth P m i) - logMean P m i ≤ C * v P m i

theorem log_of_weighted (ht : TailEstimate) : LogEstimate := by
  obtain ⟨C,c,hC,hc,N,h⟩ := ht
  refine ⟨2+C,max N (32^12),?_⟩
  intro k hk P hP m hm i
  have hh (j) : 32^12 ≤ m j := (le_max_right _ _).trans (hm j)
  exact cost_bound hP (fun j => lt_of_lt_of_le (by norm_num) (hh j)) hC hc i
    (by exact_mod_cast hh i) (h k hk P hP m (fun j => (le_max_left _ _).trans (hm j)) i)

/-- The direct comparison with the conditional information budget, projection of the
variance inequality, and weighted tail estimate explicitly separated. -/
theorem direct_reduction (ht : TailEstimate) (hf : FilteredVariance)
    (hb : ExponentialBudget) : DirectClaim := by
  obtain ⟨C,c,hC,hc,N,h⟩ := ht
  obtain ⟨N₁,h₁⟩ := hf
  obtain ⟨N₂,h₂⟩ := hb
  have hl := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Estimate.eventually_absorption (C := C+3) (by positivity)
      (show 0 < min c (1/32768) by positivity))
  obtain ⟨M,hM⟩ := eventually_atTop.1 hl
  refine Exponential.direct_of_estimates (C := 2+C) Exponential.stepConstant_pos
    (max 1 (max N (max N₁ (max N₂ M)))) ?_
  intro k hk P hP m hm
  have hpos (i) : 0 < m i := by have := hm i; omega
  have hn := h k hk P hP m (fun i => by have := hm i; omega)
  have hsize (i) := hM (m i) (by have := hm i; omega)
  exact ⟨ConditionalCube.covFormula hP hpos,
    fun i => cost_bound hP hpos hC hc i (hsize i).1 (hn i),
    h₂ k hk P hP m (fun i => by have := hm i; omega),
    prefix_step hP hpos hC hsize hn (h₁ k hk P hP m hpos (fun i => by have := hm i; omega))⟩

end BlockMax
