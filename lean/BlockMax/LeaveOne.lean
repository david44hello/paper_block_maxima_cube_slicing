-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import BlockMax.RampCost
public import BlockMax.BlockEstimator

@[expose] public section

noncomputable section

namespace BlockMax.LeaveOne

open MeasureTheory Filter Set BlockEstimator RampCost Scalar

/-! # Leave-one-out weights under the conditional midpoint law

Version 1.00. Separate one observation from the block and integrate its cost first.
The floor uses the full dimension, while the estimator sees one fewer observation.
-/

/-- Fit the radius on all coordinates except `i`, then apply the ramp at `s i`. -/
def weight {d : ℕ} (i : Fin d) (s : Fin d → ℝ) : ℝ :=
  match d, i, s with
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, s => W (n + 1) (estimate n (fun j => s (i.succAbove j))) (s i)

variable {n d k : ℕ} {b c : ℝ}

/-- In dimension `n + 1` the other observations are indexed by `i.succAbove`. -/
theorem weight_succ (i : Fin (n + 1)) (s : Fin (n + 1) → ℝ) :
    weight i s = W (n + 1) (estimate n (fun j => s (i.succAbove j))) (s i) := rfl

/-- The weight is measurable on the whole block. -/
@[fun_prop] theorem measurable_weight (i : Fin d) : Measurable (weight i) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    change Measurable (fun s : Fin (n + 1) → ℝ =>
      max (Real.sqrt (n + 1 : ℕ))⁻¹ (estimate n (fun j => s (i.succAbove j)) - |s i|))
    fun_prop

/-- The reciprocal square root of the block size is a pointwise lower bound. -/
theorem lower (i : Fin d) (s : Fin d → ℝ) : (Real.sqrt d)⁻¹ ≤ weight i s := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n => exact le_max_left _ _

/-- Every indexed weight is strictly positive. -/
theorem weight_pos (i : Fin d) (s : Fin d → ℝ) : 0 < weight i s := by
  have hd : 0 < d := i.pos
  exact lt_of_lt_of_le (by positivity) (lower i s)

/-- The lower clipping threshold gives a second bound near the center. -/
theorem sub_abs_le (i : Fin d) (s : Fin d → ℝ) : 7 / 8 - |s i| ≤ weight i s := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [weight_succ, W]
    exact le_max_of_le_right (sub_le_sub (estimate_mem n _).1 le_rfl)

private theorem W_upper (hd : 0 < d) {r : ℝ} (hr : r ≤ 9 / 8) (x : ℝ) :
    W d r x ≤ 9 / 8 := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact max_le ((inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr h1)).trans (by norm_num))
    ((sub_le_self _ (abs_nonneg x)).trans hr)

/-- The upper clipping threshold bounds every weight, including in dimension one. -/
theorem upper (i : Fin d) (s : Fin d → ℝ) : weight i s ≤ 9 / 8 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n => exact W_upper (Nat.succ_pos _) (estimate_mem n _).2 _

private theorem inv_bound {w : ℝ} (hd : 0 < d) (hw : (Real.sqrt d)⁻¹ ≤ w) :
    w⁻¹ ^ 2 ≤ (d : ℝ) := by
  have h : 0 < (Real.sqrt d)⁻¹ := by positivity
  have h' := one_div_le_one_div_of_le h hw
  rw [one_div, one_div, inv_inv] at h'
  exact (pow_le_pow_left₀ (inv_nonneg.mpr (h.le.trans hw)) h' 2).trans_eq
    (Real.sq_sqrt (by positivity))

/-- Each reciprocal square is bounded by the full dimension. -/
theorem inv_sq_le_dim (i : Fin d) (s : Fin d → ℝ) : (weight i s)⁻¹ ^ 2 ≤ (d : ℝ) :=
  inv_bound i.pos (lower i s)

private theorem length_le (hb : 0 < b) (c x : ℝ) : ℓ b c x ≤ b := by
  unfold ℓ
  refine max_le ?_ hb.le
  exact (sub_le_sub_left (le_max_right _ _) _).trans
    ((R_sub_abs_H b c).le.trans (min_le_left _ _))

private theorem ratio_bound {w : ℝ} (hb : 0 < b) (c x : ℝ) (hw : w⁻¹ ^ 2 ≤ (d : ℝ)) :
    ℓ b c x ^ 2 / w ^ 2 ≤ b ^ 2 * d := by
  rw [div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul (pow_le_pow_left₀ (posPart_nonneg _) (length_le hb c x) _)
    hw (sq_nonneg _) (sq_nonneg _)

private theorem log_upper {w : ℝ} (hw : 0 < w) (h : w ≤ 9 / 8) :
    Real.log (w ^ 2) ≤ 2 := by
  linarith only [Real.log_le_sub_one_of_pos (pow_pos hw 2), pow_le_pow_left₀ hw.le h 2]

variable {μ : Measure (Fin d → ℝ)} [IsFiniteMeasure μ]

/-- The reciprocal square is integrable for any finite block measure. -/
theorem integrable_inv_sq (i : Fin d) :
    Integrable (fun s => (weight i s)⁻¹ ^ 2) μ := by
  apply (integrable_const (d : ℝ)).mono' (by fun_prop)
  exact ae_of_all _ fun s => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact inv_sq_le_dim i s

/-- The logarithmic term is bounded on every block of fixed dimension. -/
theorem integrable_log_sq (i : Fin d) :
    Integrable (fun s => Real.log (weight i s ^ 2)) μ := by
  apply (integrable_const (2 + (d : ℝ))).mono'
    ((measurable_weight i).pow_const 2).log.aestronglyMeasurable
  refine ae_of_all _ fun s => ?_
  rw [Real.norm_eq_abs, abs_le]
  have hp := weight_pos i s
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr (pow_pos hp 2))
  rw [Real.log_inv, ← inv_pow] at hl
  constructor
  · linarith only [hl, inv_sq_le_dim i s]
  · exact (log_upper hp (upper i s)).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- Positive first width suffices for integrability of the squared ratio. -/
theorem integrable_ratio (hb : 0 < b) (c : ℝ) (i : Fin d) :
    Integrable (fun s => ℓ b c (s i) ^ 2 / weight i s ^ 2) μ := by
  have hm := (continuous_ℓ b c).measurable
  apply (integrable_const (b ^ 2 * d)).mono'
    ((((hm.comp (measurable_pi_apply i)).pow_const 2).div
      ((measurable_weight i).pow_const 2)).aestronglyMeasurable)
  exact ae_of_all _ fun s => by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact ratio_bound hb c (s i) (inv_sq_le_dim i s)

/-- Integrability of the combined cost for a finite measure and positive first width. -/
theorem integrable_cost (hb : 0 < b) (c : ℝ) (i : Fin d) :
    Integrable (fun s => Real.log (weight i s ^ 2) + ℓ b c (s i) ^ 2 / weight i s ^ 2) μ :=
  (integrable_log_sq i).add (integrable_ratio hb c i)

private def marginal (b c : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (f b c x))

private theorem probability (hb : 0 < b) (hc : 0 < c) : IsProbabilityMeasure (marginal b c) := by
  constructor
  rw [marginal, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_trapezoid hb hc).1
      (ae_of_all _ (f_nonneg hb hc)), (trapezoid hb hc).1, ENNReal.ofReal_one]

/-- The block product law is a probability measure for any two positive widths. -/
theorem law_probability (d : ℕ) (hb : 0 < b) (hc : 0 < c) :
    IsProbabilityMeasure (law d b c) := by
  have := probability hb hc
  change IsProbabilityMeasure (Measure.pi (fun _ : Fin d => marginal b c))
  infer_instance

private theorem marginal_integral (hb : 0 < b) (hc : 0 < c) (g : ℝ → ℝ) :
    (∫ x, g x ∂marginal b c) = ∫ x, f b c x * g x := by
  have hm : Measurable (f b c) := ((continuous_ℓ b c).div_const _).measurable
  rw [marginal, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (f_nonneg hb hc _), smul_eq_mul]

/-- Under the product law, integrate the selected midpoint before the remaining block. -/
private theorem conditional_le (hb : 0 < b) (hc : 0 < c) (i : Fin (n + 1))
    (a : ℝ) (g : ℝ → ℝ → ℝ) (F : (Fin n → ℝ) → ℝ)
    (hg : Integrable (fun s => g (s i) (weight i s)) (law (n + 1) b c))
    (hF : Integrable F (law n b c))
    (h : ∀ y, a * (∫ x, f b c x * g x (W (n + 1) (estimate n y) x)) ≤ F y) :
    a * (∫ s, g (s i) (weight i s) ∂law (n + 1) b c) ≤ ∫ y, F y ∂law n b c := by
  have := probability hb hc
  have hμ := law_probability n hb hc
  let G := fun z : ℝ × (Fin n → ℝ) => g z.1 (W (n + 1) (estimate n z.2) z.1)
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => marginal b c) i
  have hi : Integrable G ((marginal b c).prod (law n b c)) :=
    (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp hg
  have he : (∫ s, g (s i) (weight i s) ∂law (n + 1) b c) =
      ∫ z, G z ∂(marginal b c).prod (law n b c) := hp.integral_comp' G
  rw [he, integral_prod_symm G hi, ← integral_const_mul]
  refine integral_mono (hi.integral_prod_right.const_mul a) hF fun y => ?_
  change a * (∫ x, G (x, y) ∂marginal b c) ≤ F y
  rw [marginal_integral hb hc]
  exact h y

private def cost (b c x w : ℝ) : ℝ := Real.log (w ^ 2) + ℓ b c x ^ 2 / w ^ 2

/-- At zero length the density vanishes, so splitting the logarithm is unnecessary. -/
private theorem split_cost (hd : 0 < d) (b c r x : ℝ) :
    f b c x * cost b c x (W d r x) =
      f b c x * phi (ℓ b c x ^ 2 / W d r x ^ 2) + f b c x +
        f b c x * Real.log (ℓ b c x ^ 2) := by
  by_cases hx : ℓ b c x = 0
  · simp [f, hx]
  rw [cost, phi, Real.log_div (pow_ne_zero _ hx) (pow_ne_zero _ (W_pos hd r x).ne')]
  ring

/-- For positive widths the exact log-length integral supplies the linear term. -/
private theorem cost_le_phi (hd : 0 < d) (hb : 0 < b) (hc : 0 < c) (r : ℝ) :
    (∫ x, f b c x * cost b c x (W d r x)) ≤ (b - 1) + (c - 1) +
      ∫ x, f b c x * phi (ℓ b c x ^ 2 / W d r x ^ 2) := by
  have hp := integrable_phi hd hb hc r
  obtain ⟨hf, _, hl⟩ := integrable_trapezoid hb hc
  simp_rw [split_cost hd]
  rw [integral_add (hp.fun_add hf) hl, integral_add hp hf, (trapezoid hb hc).1,
    (trapezoid_brackets hb hc).2]
  linarith only [(phi_q_bounds hb hc).1, Real.log_le_sub_one_of_pos hb,
    Real.log_le_sub_one_of_pos hc]

/-- For positive widths with `b ≤ k` and estimate at most `9/8`, the floor bounds the ratio. -/
private theorem cost_crude (hd : 0 < d) (hb : 0 < b) (hbk : b ≤ k) (hc : 0 < c)
    {r : ℝ} (hr : r ≤ 9 / 8) :
    (∫ x, f b c x * cost b c x (W d r x)) ≤ 2 + (k : ℝ) ^ 2 * d := by
  obtain ⟨hf, _, hl⟩ := integrable_trapezoid hb hc
  have hi : Integrable (fun x => f b c x * cost b c x (W d r x)) := by
    simp_rw [split_cost hd]
    exact ((integrable_phi hd hb hc r).add hf).add hl
  calc
    _ ≤ ∫ x, f b c x * (2 + (k : ℝ) ^ 2 * d) := by
      refine integral_mono hi (hf.mul_const _) fun x => mul_le_mul_of_nonneg_left ?_
        (f_nonneg hb hc x)
      have hw : (W d r x)⁻¹ ^ 2 ≤ (d : ℝ) := inv_bound hd (le_max_left _ _)
      exact add_le_add (log_upper (W_pos hd r x) (W_upper hd hr x))
        ((ratio_bound hb c x hw).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hbk 2) (Nat.cast_nonneg _)))
    _ = _ := by rw [integral_mul_const, (trapezoid hb hc).1, one_mul]

private def budget (d : ℕ) (b c : ℝ) : ℝ :=
  1 + (d : ℝ) ^ 2 * ((b - 1) ^ 4 + (c - 1) ^ 4)

/-- The fixed-width penalty plus the two scaled errors of a proposed radius. -/
private def risk (d : ℕ) (b c r : ℝ) : ℝ :=
  budget d b c + d * Real.log d * (r - R b c) ^ 2 + (d : ℝ) ^ 2 * (r - R b c) ^ 4

private def factor (k : ℕ) : ℝ := 65536 * (4 + (k : ℝ) ^ 2)

private theorem factor_large (k : ℕ) : 65536 * 4 ≤ factor k := by
  unfold factor
  linarith only [sq_nonneg (k : ℝ)]

private theorem log_large (hd : 3 ≤ d) : 1 ≤ Real.log d := by
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact (Real.le_log_iff_exp_le (by linarith : 0 < (d : ℝ))).mpr
    (Real.exp_one_lt_three.le.trans h)

private theorem one_le_budget (d : ℕ) (b c : ℝ) : 1 ≤ budget d b c :=
  le_add_of_nonneg_right (by positivity)

private theorem budget_le_risk (hd : 3 ≤ d) (b c r : ℝ) : budget d b c ≤ risk d b c r := by
  have hl : 0 ≤ Real.log d := zero_le_one.trans (log_large hd)
  unfold risk
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

private theorem quadratic_le (d : ℕ) (b c : ℝ) :
    d * ((b - 1) ^ 2 + (c - 1) ^ 2) ≤ 2 * budget d b c := by
  unfold budget
  linarith only [sq_nonneg ((d : ℝ) * (b - 1) ^ 2 - 1),
    sq_nonneg ((d : ℝ) * (c - 1) ^ 2 - 1),
    show 0 ≤ (d : ℝ) ^ 2 * ((b - 1) ^ 4 + (c - 1) ^ 4) by positivity]

/-- If either width deviates by more than one eighth, the penalty controls `d²`. -/
private theorem outside (d : ℕ) (h : 1 / 8 < |b - 1| ∨ 1 / 8 < |c - 1|) :
    (d : ℝ) ^ 2 ≤ 4096 * budget d b c := by
  have hx : 1 ≤ 4096 * ((b - 1) ^ 4 + (c - 1) ^ 4) := by
    rcases h with h | h
    · have hh := pow_le_pow_left₀ (by norm_num) h.le 4
      rw [Even.pow_abs (by norm_num : Even 4)] at hh
      linarith only [hh, show 0 ≤ (c - 1) ^ 4 by positivity]
    · have hh := pow_le_pow_left₀ (by norm_num) h.le 4
      rw [Even.pow_abs (by norm_num : Even 4)] at hh
      linarith only [hh, show 0 ≤ (b - 1) ^ 4 by positivity]
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (d : ℝ))]

/-- For positive widths the inverse square is controlled by the same radius errors. -/
private theorem inv_conditional (k : ℕ) (hd : 3 ≤ d) (hb : 0 < b) (hc : 0 < c) (r : ℝ) :
    (∫ x, f b c x * (W d r x)⁻¹ ^ 2) ≤ factor k * Real.log d * risk d b c r := by
  have hl := log_large hd
  have hl0 : 0 ≤ Real.log d := zero_le_one.trans hl
  have hB := budget_le_risk hd b c r
  have h1 := (one_le_budget d b c).trans hB
  have hR : risk d b c r ≤ Real.log d * risk d b c r :=
    le_mul_of_one_le_left (zero_le_one.trans h1) hl
  have he : d * (r - R b c) ^ 2 ≤ risk d b c r := by
    unfold risk
    linarith only [one_le_budget d b c, mul_le_mul_of_nonneg_right hl
      (show 0 ≤ d * (r - R b c) ^ 2 by positivity),
      show 0 ≤ (d : ℝ) ^ 2 * (r - R b c) ^ 4 by positivity]
  have hu := RampCost.inv_sq_le hd hb hc r
  rw [abs_sub_comm, sq_abs] at hu
  have hsum : Real.log d + d * (r - R b c) ^ 2 + d * ((b - 1) ^ 2 + (c - 1) ^ 2) ≤
      4 * (Real.log d * risk d b c r) := by
    linarith only [he, hB, hR, quadratic_le d b c, mul_le_mul_of_nonneg_left h1 hl0]
  linarith only [hu, hsum, mul_le_mul_of_nonneg_right (factor_large k)
    (mul_nonneg hl0 (zero_le_one.trans h1))]

/-- The cost at central widths uses the scalar ramp estimate and the exact log integral. -/
private theorem central_cost (k : ℕ) (hd : 3 ≤ d) (hb : 0 < b) (hc : 0 < c)
    (h : ¬(1 / 8 < |b - 1| ∨ 1 / 8 < |c - 1|)) (r : ℝ) :
    d * (∫ x, f b c x * cost b c x (W d r x)) ≤
      d * ((b - 1) + (c - 1)) + factor k * risk d b c r := by
  rw [not_or, not_lt, not_lt, abs_le, abs_le] at h
  have hb' : b ∈ Icc (7 / 8 : ℝ) (9 / 8) := by constructor <;> linarith [h.1.1, h.1.2]
  have hc' : c ∈ Icc (7 / 8 : ℝ) (9 / 8) := by constructor <;> linarith [h.2.1, h.2.2]
  have hp := phi_central hd hb' hc' r
  rw [abs_sub_comm, sq_abs, Even.pow_abs (by norm_num : Even 4)] at hp
  have hB := budget_le_risk hd b c r
  have hr : 0 ≤ risk d b c r := zero_le_one.trans ((one_le_budget d b c).trans hB)
  have hsum : 1 + d * Real.log d * (r - R b c) ^ 2 + (d : ℝ) ^ 2 * (r - R b c) ^ 4 +
      d * ((b - 1) ^ 2 + (c - 1) ^ 2) ≤ 3 * risk d b c r := by
    unfold risk at hB ⊢
    linarith only [hB, one_le_budget d b c, quadratic_le d b c]
  have hs := mul_le_mul_of_nonneg_left (cost_le_phi (by omega : 0 < d) hb hc r)
    (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  linarith only [hs, hp, hsum, hr, mul_le_mul_of_nonneg_right (factor_large k) hr]

/-- Uniform bound at a fixed clipped estimate, also for widths arbitrarily close to zero. -/
private theorem cost_conditional (hd : 3 ≤ d) (hb : 0 < b) (hbk : b ≤ k) (hc : 0 < c)
    {r : ℝ} (hr : r ≤ 9 / 8) :
    d * (∫ x, f b c x * cost b c x (W d r x)) ≤
      d * ((b - 1) + (c - 1)) + factor k * risk d b c r := by
  by_cases h : 1 / 8 < |b - 1| ∨ 1 / 8 < |c - 1|
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hd2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd1]
    have hB := budget_le_risk hd b c r
    have hpen : (d : ℝ) ^ 2 ≤ 65536 * risk d b c r := by
      linarith only [outside d h, hB, one_le_budget d b c]
    have hu := mul_le_mul_of_nonneg_left (cost_crude (by omega : 0 < d) hb hbk hc hr) hd0
    unfold factor
    linarith only [hu, hd2, mul_nonneg hd0 (add_nonneg hb.le hc.le),
      mul_le_mul_of_nonneg_left hpen (show 0 ≤ 4 + (k : ℝ) ^ 2 by positivity)]
  · exact central_cost k hd hb hc h r

/-- Clipping gives finite moments for the estimator under every finite measure. -/
private theorem integrable_error (b c : ℝ) (p : ℕ) :
    Integrable (fun y => (estimate d y - R b c) ^ p) μ := by
  apply (integrable_const ((9 / 8 + |R b c|) ^ p)).mono' (by fun_prop)
  refine ae_of_all _ fun y => ?_
  rw [norm_pow, Real.norm_eq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  obtain ⟨hl, hu⟩ := estimate_mem d y
  rwa [abs_of_nonneg (by linarith : 0 ≤ estimate d y)]

/-- Separate the two estimator moments, keeping their sample size `n` distinct from `d`. -/
private theorem integral_risk (n d : ℕ) (hb : 0 < b) (hc : 0 < c) :
    Integrable (fun y => risk d b c (estimate n y)) (law n b c) ∧
    (∫ y, risk d b c (estimate n y) ∂law n b c) =
      budget d b c +
        d * Real.log d * (∫ y, (estimate n y - R b c) ^ 2 ∂law n b c) +
        (d : ℝ) ^ 2 * (∫ y, (estimate n y - R b c) ^ 4 ∂law n b c) := by
  have := law_probability n hb hc
  have h₀ : Integrable (fun _ => budget d b c) (law n b c) := integrable_const _
  have h₂ := (integrable_error (μ := law n b c) b c 2).const_mul (d * Real.log d)
  have h₄ := (integrable_error (μ := law n b c) b c 4).const_mul ((d : ℝ) ^ 2)
  refine ⟨(h₀.add h₂).add h₄, ?_⟩
  unfold risk
  rw [integral_add (h₀.fun_add h₂) h₄, integral_add h₀ h₂, integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_const_mul]

/-- Enlarging a sample size at least three by one multiplies either scale by at most four. -/
private theorem scales (hn : 3 ≤ n) (h : d = n + 1) :
    d * Real.log d ≤ 4 * (n * Real.log n) ∧ (d : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (d : ℝ) = n + 1 := by exact_mod_cast h
  have hd' : (d : ℝ) ≤ 2 * n := by linarith
  have hlog : Real.log d ≤ 2 * Real.log n := by
    have hd0 : (0 : ℝ) < d := by linarith
    have hsq : (d : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hd0 hsq
  have hlog0 : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
  constructor
  · linarith only [mul_le_mul hd' hlog hlog0 (by positivity)]
  · linarith only [pow_le_pow_left₀ (Nat.cast_nonneg d) hd' 2]

/-- Transfer the two moment bounds for `n ≥ 3` observations to the cost in dimension `n + 1`. -/
private theorem risk_bound {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hn : 3 ≤ n) (h : d = n + 1) (hb : 0 < b) (hc : 0 < c)
    (h₂ : n * Real.log n * (∫ y, (estimate n y - R b c) ^ 2 ∂law n b c) ≤ A * budget n b c)
    (h₄ : (n : ℝ) ^ 2 * (∫ y, (estimate n y - R b c) ^ 4 ∂law n b c) ≤ B * budget n b c) :
    (∫ y, risk d b c (estimate n y) ∂law n b c) ≤ (1 + 4 * A + 4 * B) * budget d b c := by
  have hm : budget n b c ≤ budget d b c := by
    have hnd : n ≤ d := by omega
    unfold budget
    gcongr
  obtain ⟨hs, ht⟩ := scales hn h
  have hs' := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ ∫ y, (estimate n y - R b c) ^ 2 ∂law n b c from
      integral_nonneg fun _ => sq_nonneg _)
  have ht' := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ ∫ y, (estimate n y - R b c) ^ 4 ∂law n b c from
      integral_nonneg fun _ => by positivity)
  rw [(integral_risk n d hb hc).2]
  linarith only [hs', ht', h₂, h₄, mul_le_mul_of_nonneg_left hm hA.le,
    mul_le_mul_of_nonneg_left hm hB.le]

/-- For widths in `(0, k]` and all sufficiently large blocks, one constant depending only
on `k` bounds the mean inverse square and the excess cost after the linear correction. -/
theorem bounds (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ b c : ℝ, 0 < b → b ≤ k → 0 < c → c ≤ k →
      ∀ i : Fin d,
      (∫ s, (weight i s)⁻¹ ^ 2 ∂law d b c) ≤
        C * Real.log d * (1 + (d : ℝ) ^ 2 * ((b - 1) ^ 4 + (c - 1) ^ 4)) ∧
      d * (∫ s, Real.log (weight i s ^ 2) + ℓ b c (s i) ^ 2 / weight i s ^ 2 ∂law d b c) ≤
        d * ((b - 1) + (c - 1)) + C * (1 + (d : ℝ) ^ 2 * ((b - 1) ^ 4 + (c - 1) ^ 4)) := by
  obtain ⟨A, hA, h₂⟩ := second_moment k
  obtain ⟨B, hB, h₄⟩ := fourth_moment k
  have hK : 0 < factor k := by unfold factor; positivity
  let D := 1 + 4 * A + 4 * B
  refine ⟨factor k * D, mul_pos hK (by unfold D; positivity), ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h₂.and h₄)
  filter_upwards [eventually_ge_atTop (N + 1), eventually_ge_atTop 4] with d hNd hd
    b c hb hbk hc hck i
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let d := n + 1
    have hd3 : 3 ≤ d := by omega
    have hn : 3 ≤ n := by omega
    have hμ := law_probability n hb hc
    have hν := law_probability (n + 1) hb hc
    obtain ⟨h₂', h₄'⟩ := hN n (by omega)
    have hR := risk_bound (d := d) hA hB hn rfl hb hc
      (h₂' b c hb hbk hc hck) (h₄' b c hb hbk hc hck)
    have hi := (integral_risk n d hb hc).1
    constructor
    · have h := conditional_le hb hc i 1 (fun _ w => w⁻¹ ^ 2)
        (fun y => factor k * Real.log d * risk d b c (estimate n y))
        (integrable_inv_sq i) (hi.const_mul _) (fun y => by
          rw [one_mul]
          exact inv_conditional k hd3 hb hc _)
      rw [one_mul, integral_const_mul] at h
      have hl : 0 ≤ Real.log d := zero_le_one.trans (log_large hd3)
      refine (h.trans (mul_le_mul_of_nonneg_left hR (mul_nonneg hK.le hl))).trans_eq ?_
      change factor k * Real.log d * (D * budget d b c) =
        factor k * D * Real.log d * budget d b c
      ring
    · let L := d * ((b - 1) + (c - 1))
      have hL : Integrable (fun _ => L) (law n b c) := integrable_const _
      have h := conditional_le hb hc i d (cost b c)
        (fun y => L + factor k * risk d b c (estimate n y))
        (integrable_cost hb c i) (hL.add (hi.const_mul _))
        (fun y => cost_conditional hd3 hb hbk hc (estimate_mem n y).2)
      rw [integral_add hL (hi.const_mul _), integral_const, probReal_univ, one_smul,
        integral_const_mul] at h
      refine h.trans (add_le_add le_rfl ?_)
      exact (mul_le_mul_of_nonneg_left hR hK.le).trans_eq (mul_assoc _ _ _).symm

end BlockMax.LeaveOne
