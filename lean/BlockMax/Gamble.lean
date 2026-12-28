-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

namespace BlockMax.Gamble

/-! # A bounded binary test for one observation

The conditional probabilities are clipped before the test is formed. This keeps
the payoff bounds valid even at points negligible for the original law.
-/

open MeasureTheory ProbabilityTheory Set Filter Real

private def normalizer (q t : ℝ) : ℝ := 1 - q + q * exp t

private lemma normalizer_pos {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    0 < normalizer q t := by
  unfold normalizer
  rcases hq.1.eq_or_lt with h | h
  · simp [← h]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hq.2) (mul_pos h (exp_pos _))

/-- Hoeffding's bound for the log normalizer of a Bernoulli law, including both endpoints. -/
theorem log_normalizer_le {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    log (1 - q + q * exp u) ≤ q * u + u ^ 2 / 8 := by
  let H (t : ℝ) := q * t + t ^ 2 / 8 - log (normalizer q t)
  let D (t : ℝ) := q + t / 4 - q * exp t / normalizer q t
  -- The second derivative of the gap is a square for every tilt.
  let S (t : ℝ) := ((1 - q - q * exp t) / (2 * normalizer q t)) ^ 2
  have hz (t : ℝ) : HasDerivAt (normalizer q) (q * exp t) t :=
    ((hasDerivAt_exp t).const_mul q).const_add (1 - q)
  have hd (t : ℝ) : HasDerivAt H (D t) t := by
    have hi := hasDerivAt_id' t
    convert! ((hi.const_mul q).add ((hi.pow 2).div_const 8)).sub
      ((hz t).log (normalizer_pos hq t).ne') using 1
    unfold D
    ring
  have hs (t : ℝ) : HasDerivAt D (S t) t := by
    have h := (normalizer_pos hq t).ne'
    convert! (((hasDerivAt_id' t).div_const 4).const_add q).sub
      (((hasDerivAt_exp t).const_mul q).div (hz t) h) using 1
    unfold S
    field_simp
    unfold normalizer
    ring
  have hc : ConvexOn ℝ univ H := convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => (hs t).hasDerivWithinAt)
    (fun _ _ => sq_nonneg _)
  have h0 : IsMinOn H univ 0 := by
    apply hc.isMinOn_of_rightDeriv_eq_zero (by simp)
    rw [(hd 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)]
    simp [D, normalizer]
  have hu : H 0 ≤ H u := h0 (mem_univ u)
  simpa [H, normalizer] using hu

private def stake (q u : ℝ) : ℝ := (exp u - 1) / normalizer q u

private lemma outcome_bounds {q u : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hu : |u| ≤ 4) :
    |u - log (normalizer q u)| ≤ 4 ∧ |log (normalizer q u)| ≤ 4 := by
  have hz := normalizer_pos hq u
  rw [abs_le] at hu
  rw [abs_le, abs_le]
  rcases le_total 0 u with h | h
  · have he := one_le_exp_iff.mpr h
    have hl : 0 ≤ log (normalizer q u) := by
      apply log_nonneg
      unfold normalizer
      nlinarith [hq.1]
    have hr : log (normalizer q u) ≤ u := by
      rw [log_le_iff_le_exp hz]
      unfold normalizer
      nlinarith [hq.2]
    constructor <;> constructor <;> linarith
  · have he := exp_le_one_iff.mpr h
    have hl : u ≤ log (normalizer q u) := by
      rw [le_log_iff_exp_le hz]
      unfold normalizer
      nlinarith [hq.2]
    have hr : log (normalizer q u) ≤ 0 := by
      rw [log_le_iff_le_exp hz, exp_zero]
      unfold normalizer
      nlinarith [hq.1]
    constructor <;> constructor <;> linarith

private lemma stake_bound {q u : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hu : |u| ≤ 4) :
    |stake q u| ≤ exp 4 := by
  obtain ⟨h₁, h₀⟩ := outcome_bounds hq hu
  have he : stake q u = exp (u - log (normalizer q u)) - exp (-log (normalizer q u)) := by
    rw [exp_sub, exp_neg, exp_log (normalizer_pos hq _), stake, sub_div, one_div]
  rw [he, abs_le]
  constructor
  · linarith [exp_pos (u - log (normalizer q u)),
      exp_le_exp.mpr (neg_le_abs _ |>.trans h₀)]
  · linarith [exp_pos (-log (normalizer q u)), exp_le_exp.mpr (le_abs_self _ |>.trans h₁)]

private lemma payoff_eq {q u b : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hb : b = 1 ∨ b = 0) :
    1 + stake q u * (b - q) = exp (u * b - log (normalizer q u)) := by
  have hz := normalizer_pos hq u
  rw [exp_sub, exp_log hz, stake]
  rcases hb with rfl | rfl
  · rw [mul_one]
    field_simp
    unfold normalizer
    ring
  · rw [mul_zero, exp_zero]
    field_simp
    unfold normalizer
    ring

variable {Ω : Type*} {F G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Set Ω}

omit m in
private lemma indicator_cases (E : Set Ω) (ω : Ω) :
    E.indicator (fun _ => (1 : ℝ)) ω = 1 ∨ E.indicator (fun _ => (1 : ℝ)) ω = 0 := by
  by_cases h : ω ∈ E <;> simp [h]

private lemma exists_version (hF : F ≤ m) (hE : MeasurableSet E) :
    ∃ q : Ω → ℝ, Measurable[F] q ∧ (∀ ω, q ω ∈ Icc (0 : ℝ) 1) ∧
      q =ᵐ[μ] μ⟦E | F⟧ := by
  refine ⟨fun ω => max 0 (min 1 ((μ⟦E | F⟧) ω)),
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable),
    fun ω => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
  have h : ∀ᵐ ω ∂μ, (μ⟦E | F⟧) ω ∈ Icc (0 : ℝ) 1 := by
    refine Convex.condExp_mem hF ((integrable_const (1 : ℝ)).indicator hE)
      isClosed_Icc (convex_Icc _ _) (Eventually.of_forall fun ω => ?_)
    rcases indicator_cases E ω with h | h <;> simp [h]
  filter_upwards [h] with ω hω
  rw [min_eq_right hω.2, max_eq_right hω.1]

/-- The global payoff bounds imply log integrability under any finite reference law. -/
theorem integrable_log_of_bounds {ν : Measure Ω} [IsFiniteMeasure ν] {r : Ω → ℝ}
    (hr : Measurable r) (hb : ∀ ω, r ω ∈ Icc (exp (-4)) (exp 4)) :
    Integrable (fun ω => log (r ω)) ν := by
  refine Integrable.of_bound hr.log.aestronglyMeasurable 4 (Eventually.of_forall fun ω => ?_)
  have h := (exp_pos _).trans_le (hb ω).1
  rw [Real.norm_eq_abs, abs_le, le_log_iff_exp_le h, log_le_iff_le_exp h]
  exact hb ω

private lemma integral_test {p q u z : Ω → ℝ} (hG : G ≤ m) (hE : MeasurableSet E)
    (hp : p =ᵐ[μ] μ⟦E | G⟧) (hu : Measurable[G] u) (hu4 : ∀ ω, |u ω| ≤ 4)
    (hz : Integrable z μ) (hsq : Integrable (fun ω => (p ω - q ω) ^ 2) μ)
    (hle : ∀ ω, 2 * (p ω - q ω) ^ 2 ≤ u ω * p ω - z ω) :
    2 * (∫ ω, (p ω - q ω) ^ 2 ∂μ) ≤
      ∫ ω, u ω * E.indicator (fun _ => (1 : ℝ)) ω - z ω ∂μ := by
  let b := E.indicator (fun _ => (1 : ℝ))
  have hb : Integrable b μ := (integrable_const _).indicator hE
  have hu' : AEStronglyMeasurable u μ := (hu.mono hG le_rfl).aestronglyMeasurable
  have hu4' : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ 4 := Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]
    exact hu4 ω
  have hub := hb.bdd_mul hu' hu4'
  have hup := (integrable_condExp.congr hp.symm).bdd_mul hu' hu4'
  -- Conditioning on G replaces the observed bit by p inside the weighted integral.
  have he : (∫ ω, u ω * b ω ∂μ) = ∫ ω, u ω * p ω ∂μ := by
    have hc : μ[u * b | G] =ᵐ[μ] u * μ[b | G] :=
      condExp_mul_of_stronglyMeasurable_left hu.stronglyMeasurable hub hb
    exact (integral_condExp hG (f := u * b)).symm.trans
      (integral_congr_ae (hc.trans (EventuallyEq.rfl.mul hp.symm)))
  rw [← integral_const_mul, integral_sub hub hz, he, ← integral_sub hup hz]
  exact integral_mono (hsq.const_mul 2) (hup.sub hz) hle

/-- For a measurable event and a bounded version of its probability given `G`,
the log gain dominates twice the mean squared error of any `G`-measurable
forecast `q` in the unit interval. -/
theorem binary_log_test_of_versions {p q : Ω → ℝ} (hG : G ≤ m) (hE : MeasurableSet E)
    (hp : Measurable[G] p) (hpI : ∀ ω, p ω ∈ Icc (0 : ℝ) 1) (hpμ : p =ᵐ[μ] μ⟦E | G⟧)
    (hq : Measurable[G] q) (hqI : ∀ ω, q ω ∈ Icc (0 : ℝ) 1) :
    ∃ a : Ω → ℝ, Measurable[G] a ∧ (∀ ω, |a ω| ≤ exp 4) ∧
      let r := fun ω => 1 + a ω * (E.indicator (fun _ => (1 : ℝ)) ω - q ω)
      Measurable r ∧ (∀ ω, r ω ∈ Icc (exp (-4)) (exp 4)) ∧
      Integrable (fun ω => log (r ω)) μ ∧
      2 * (∫ ω, (p ω - q ω) ^ 2 ∂μ) ≤ ∫ ω, log (r ω) ∂μ := by
  let u (ω : Ω) := 4 * (p ω - q ω)
  let z (ω : Ω) := log (normalizer (q ω) (u ω))
  let a (ω : Ω) := stake (q ω) (u ω)
  let b := E.indicator (fun _ => (1 : ℝ))
  let r (ω : Ω) := 1 + a ω * (b ω - q ω)
  have hd (ω : Ω) : |p ω - q ω| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(hpI ω).1, (hpI ω).2, (hqI ω).1, (hqI ω).2]
  have hu4 (ω : Ω) : |u ω| ≤ 4 := by
    rw [show u ω = 4 * (p ω - q ω) from rfl, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [hd ω]
  have hu : Measurable[G] u := measurable_const.mul (hp.sub hq)
  have hn : Measurable[G] (fun ω => normalizer (q ω) (u ω)) :=
    (measurable_const.sub hq).add (hq.mul hu.exp)
  have ha : Measurable[G] a := (hu.exp.sub measurable_const).div hn
  have hr : Measurable r := measurable_const.add ((ha.mono hG le_rfl).mul
    ((measurable_const.indicator hE).sub (hq.mono hG le_rfl)))
  have he (ω : Ω) : r ω = exp (u ω * b ω - z ω) :=
    payoff_eq (hqI ω) (indicator_cases E ω)
  have hb (ω : Ω) : r ω ∈ Icc (exp (-4)) (exp 4) := by
    rw [he, mem_Icc, exp_le_exp, exp_le_exp, ← abs_le]
    have h : |u ω - z ω| ≤ 4 ∧ |z ω| ≤ 4 := outcome_bounds (hqI ω) (hu4 ω)
    rcases (show b ω = 1 ∨ b ω = 0 from indicator_cases E ω) with h' | h'
    · simpa only [h', mul_one] using h.1
    · simpa only [h', mul_zero, zero_sub, abs_neg] using h.2
  refine ⟨a, ha, fun ω => stake_bound (hqI ω) (hu4 ω), hr, hb,
    integrable_log_of_bounds hr hb, ?_⟩
  have hz : Integrable z μ := by
    refine Integrable.of_bound (hn.log.mono hG le_rfl).aestronglyMeasurable 4
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact (outcome_bounds (hqI ω) (hu4 ω)).2
  have hdiff : MemLp (p - q) 2 μ := by
    refine MemLp.of_bound ((hp.sub hq).mono hG le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact hd ω
  change 2 * (∫ ω, (p ω - q ω) ^ 2 ∂μ) ≤ ∫ ω, log (r ω) ∂μ
  simp_rw [he, log_exp]
  apply integral_test hG hE hpμ hu hu4 hz hdiff.integrable_sq
  intro ω
  have hl : z ω ≤ q ω * u ω + (u ω) ^ 2 / 8 := log_normalizer_le (hqI ω) _
  unfold u at hl ⊢
  linarith only [hl]

/-- For nested σ-algebras, the mean conditional variance of the finer probability
is the mean squared change between the two conditional probabilities. -/
theorem integral_condVar_eq_sq (hFG : F ≤ G) (hG : G ≤ m) (E : Set Ω) :
    (∫ ω, (Var[μ⟦E | G⟧; μ | F]) ω ∂μ) =
      ∫ ω, ((μ⟦E | G⟧) ω - (μ⟦E | F⟧) ω) ^ 2 ∂μ := by
  let p := μ⟦E | G⟧
  calc
    _ = ∫ ω, (p ω - (μ[p | F]) ω) ^ 2 ∂μ := integral_condExp (hFG.trans hG)
    _ = _ := by
      have ht : μ[p | F] =ᵐ[μ] μ⟦E | F⟧ := condExp_condExp_of_le hFG hG
      apply integral_congr_ae
      filter_upwards [ht] with ω hω
      rw [hω]

/-- For a measurable event and `F ≤ G ≤ m` under a probability law, there is a
unit-interval forecast given `F` and a globally bounded stake given `G`. The
expected log payoff bounds twice the mean conditional variance from below. -/
theorem exists_binary_log_test (hFG : F ≤ G) (hG : G ≤ m) (hE : MeasurableSet E) :
    ∃ q a : Ω → ℝ, ∃ C : ℝ,
      Measurable[F] q ∧ (∀ ω, q ω ∈ Icc (0 : ℝ) 1) ∧ q =ᵐ[μ] μ⟦E | F⟧ ∧
      Measurable[G] a ∧ (∀ ω, |a ω| ≤ C) ∧ C = exp 4 ∧
      let r := fun ω => 1 + a ω * (E.indicator (fun _ => (1 : ℝ)) ω - q ω)
      Measurable r ∧ (∀ ω, 0 < r ω) ∧ (∀ ω, r ω ∈ Icc (exp (-4)) (exp 4)) ∧
      Integrable (fun ω => log (r ω)) μ ∧
      2 * (∫ ω, ((μ⟦E | G⟧) ω - (μ⟦E | F⟧) ω) ^ 2 ∂μ) ≤ (∫ ω, log (r ω) ∂μ) ∧
      2 * (∫ ω, (Var[μ⟦E | G⟧; μ | F]) ω ∂μ) ≤ ∫ ω, log (r ω) ∂μ := by
  obtain ⟨q, hq, hqI, hqμ⟩ := exists_version (μ := μ) (hFG.trans hG) hE
  obtain ⟨p, hp, hpI, hpμ⟩ := exists_version (μ := μ) hG hE
  obtain ⟨a, ha, ha4, hr, hb, hi, hgain⟩ :=
    binary_log_test_of_versions hG hE hp hpI hpμ (hq.mono hFG le_rfl) hqI
  have he : (∫ ω, (p ω - q ω) ^ 2 ∂μ) =
      ∫ ω, ((μ⟦E | G⟧) ω - (μ⟦E | F⟧) ω) ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hpμ, hqμ] with ω hpω hqω
    rw [hpω, hqω]
  rw [he] at hgain
  refine ⟨q, a, exp 4, hq, hqI, hqμ, ha, ha4, rfl, hr,
    fun ω => (exp_pos _).trans_le (hb ω).1, hb, hi, hgain, ?_⟩
  rw [integral_condVar_eq_sq hFG hG]
  exact hgain

end BlockMax.Gamble
