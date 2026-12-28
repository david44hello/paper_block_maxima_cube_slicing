-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

/-! # Variance from a symmetric Prékopa–Leindler inequality
Version 1.00. Compare the quadratic terms using two independent copies and a one-sided limit.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace BlockMax.Perturbation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {g A : Ω → ℝ}

/-- For any real argument the symmetric exponential dominates its quadratic truncation. -/
private lemma two_add_sq_le_exp_add_exp_neg (t : ℝ) :
    2 + t ^ 2 ≤ Real.exp t + Real.exp (-t) := by
  have hs : (t / 2) ^ 2 ≤ Real.sinh (t / 2) ^ 2 := by
    rw [sq_le_sq, Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  have hc := Real.cosh_two_mul (t / 2)
  rw [show 2 * (t / 2) = t by ring, Real.cosh_eq, Real.cosh_sq] at hc
  linarith only [hs, hc]

/-- For bounded measurable `g`, symmetrizing over two independent copies gives a
quadratic lower bound for the product of opposite exponential moments. -/
theorem one_add_sq_mul_variance_le_exp_product
    (hg : Measurable g) (hgb : ∃ M : ℝ, ∀ᵐ x ∂μ, |g x| ≤ M) (u : ℝ) :
    1 + u ^ 2 * variance g μ ≤
      (∫ x, Real.exp (u * g x) ∂μ) * (∫ x, Real.exp (-u * g x) ∂μ) := by
  obtain ⟨M, hM⟩ := hgb
  have hb : ∀ᵐ x ∂μ, g x ∈ Set.Icc (-M) M := hM.mono fun _ hx => abs_le.mp hx
  have hg₂ := memLp_of_bounded hb hg.aestronglyMeasurable 2
  let D := fun z : Ω × Ω => g z.1 + (-g) z.2
  have hD : MemLp D 2 (μ.prod μ) := (hg₂.comp_fst μ).add (hg₂.neg.comp_snd μ)
  have hv : 2 * variance g μ ≤ ∫ z, D z ^ 2 ∂μ.prod μ := by
    calc
      _ = variance D (μ.prod μ) := by
        unfold D
        rw [variance_add_prod hg₂ hg₂.neg, variance_neg, two_mul]
      _ ≤ _ := variance_le_expectation_sq hD.aestronglyMeasurable
  let F := fun (t : ℝ) (x : Ω) => Real.exp (t * g x)
  have hi (t : ℝ) : Integrable (F t) μ := integrable_exp_mul_of_mem_Icc hg.aemeasurable hb
  have hquad := hD.integrable_sq.const_mul (u ^ 2)
  have hpos := (hi u).mul_prod (hi (-u))
  have hneg := (hi (-u)).mul_prod (hi u)
  have hsym : (∫ z, 2 + u ^ 2 * D z ^ 2 ∂μ.prod μ) ≤
      ∫ z, F u z.1 * F (-u) z.2 + F (-u) z.1 * F u z.2 ∂μ.prod μ := by
    refine integral_mono ((integrable_const _).add hquad) (hpos.add hneg) ?_
    intro z
    dsimp [F, D]
    rw [← Real.exp_add, ← Real.exp_add, ← mul_pow,
      show u * g z.1 + -u * g z.2 = u * (g z.1 + -g z.2) by ring,
      show -u * g z.1 + u * g z.2 = -(u * (g z.1 + -g z.2)) by ring]
    exact two_add_sq_le_exp_add_exp_neg _
  rw [integral_add (integrable_const _) hquad, integral_const_mul,
    integral_add hpos hneg, integral_prod_mul (F u) (F (-u)),
    integral_prod_mul (F (-u)) (F u)] at hsym
  simp only [integral_const, probReal_univ, one_smul] at hsym
  change 1 + u ^ 2 * variance g μ ≤ (∫ x, F u x ∂μ) * (∫ x, F (-u) x ∂μ)
  linarith only [hsym, mul_le_mul_of_nonneg_left hv (sq_nonneg u)]

/-- On `[0,t]`, bound the exponential increment by the slope at the right endpoint. -/
private lemma exp_le_one_add_mul_exp {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.exp s ≤ 1 + s * Real.exp t := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-s)) (Real.exp_pos s).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith only [h, mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hst) hs]

/-- For measurable `A` with `0 ≤ A ≤ M` almost everywhere and `δ ≥ 0`, bound the
quadratic perturbation using the mean of `A` and the exponential at its upper bound. -/
theorem integral_exp_quadratic_le
    (hA : Measurable A) {M δ : ℝ} (hM : ∀ᵐ x ∂μ, A x ≤ M)
    (hA0 : ∀ᵐ x ∂μ, 0 ≤ A x) (hδ : 0 ≤ δ) (u : ℝ) :
    (∫ x, Real.exp (u ^ 2 * (A x + δ) / 2) ∂μ) ≤
      1 + u ^ 2 * (Real.exp (u ^ 2 * (M + δ) / 2) * ((∫ x, A x ∂μ) + δ) / 2) := by
  have hi : Integrable A μ :=
    .of_mem_Icc 0 M hA.aemeasurable (hA0.and hM)
  let c := u ^ 2 * Real.exp (u ^ 2 * (M + δ) / 2) / 2
  have hc : Integrable (fun x => c * (A x + δ)) μ :=
    (hi.add (integrable_const δ)).const_mul c
  calc
    _ ≤ ∫ x, 1 + c * (A x + δ) ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => (Real.exp_pos _).le)
        ((integrable_const _).add hc) ?_
      filter_upwards [hA0, hM] with x hx hxM
      calc
        _ ≤ 1 + u ^ 2 * (A x + δ) / 2 * Real.exp (u ^ 2 * (M + δ) / 2) :=
          exp_le_one_add_mul_exp (by positivity) (by gcongr)
        _ = _ := by unfold c; ring
    _ = _ := by
      rw [integral_add (integrable_const _) hc, integral_const_mul,
        integral_add hi (integrable_const δ)]
      simp only [integral_const, probReal_univ, one_smul, c]
      ring

/-- For bounded measurable `g` and nonnegative bounded measurable `A` under a probability
law, the symmetric Prékopa–Leindler product inequality for each `δ > 0` and all
sufficiently small positive `u` implies the Brascamp–Lieb variance bound. -/
theorem variance_le_integral_of_symmetric_pl
    (hg : Measurable g) (hA : Measurable A)
    (hgb : ∃ M : ℝ, ∀ᵐ x ∂μ, |g x| ≤ M)
    (hAb : ∃ M : ℝ, ∀ᵐ x ∂μ, |A x| ≤ M)
    (hA0 : ∀ᵐ x ∂μ, 0 ≤ A x)
    (hpl : ∀ δ : ℝ, 0 < δ → ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x, Real.exp (u * g x) ∂μ) * (∫ x, Real.exp (-u * g x) ∂μ) ≤
        (∫ x, Real.exp (u ^ 2 * (A x + δ) / 2) ∂μ) ^ 2) :
    variance g μ ≤ ∫ x, A x ∂μ := by
  obtain ⟨M, hM⟩ := hAb
  have hAM : ∀ᵐ x ∂μ, A x ≤ M := hM.mono fun _ hx => (le_abs_self _).trans hx
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let c := fun u : ℝ => Real.exp (u ^ 2 * (M + δ) / 2) * ((∫ x, A x ∂μ) + δ) / 2
  -- After subtracting one and cancelling u², the upper bound is continuous at zero.
  let b := fun u : ℝ => 2 * c u + u ^ 2 * (c u) ^ 2
  have hb : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 ((∫ x, A x ∂μ) + δ)) := by
    have hcont : Continuous b := by unfold b c; fun_prop
    have hzero : b 0 = (∫ x, A x ∂μ) + δ := by simp [b, c]; ring
    rw [← hzero]
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hb ?_
  filter_upwards [hpl δ hδ, self_mem_nhdsWithin] with u hu hu0
  have hpos : 0 < u := hu0
  have hupper := integral_exp_quadratic_le hA hAM hA0 hδ.le u
  apply le_of_mul_le_mul_left _ (pow_pos hpos 2)
  apply le_of_add_le_add_left (a := (1 : ℝ))
  calc
    _ ≤ _ := one_add_sq_mul_variance_le_exp_product hg hgb u
    _ ≤ _ := hu
    _ ≤ (1 + u ^ 2 * c u) ^ 2 :=
      pow_le_pow_left₀ (integral_nonneg fun x => (Real.exp_pos _).le) hupper 2
    _ = 1 + u ^ 2 * b u := by unfold b; ring

end BlockMax.Perturbation
