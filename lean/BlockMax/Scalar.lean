-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

noncomputable section

namespace BlockMax.Scalar

open MeasureTheory Set Real

/-! # Scalar midpoint density and averaged costs

Version 1.00. Exact trapezoid integrals and variance bounds for identically distributed widths.

For positive widths the plateau has height `min b b'` before normalization.
The two ramps traverse the same range in opposite directions. For two
identically distributed widths, the two averaged costs differ only in
the sign of the expected logarithmic remainder of their ratio.
-/

/-- Half the sum of the two widths. -/
def R (b b' : ℝ) : ℝ := (b + b') / 2

/-- Signed half-difference of the two widths. -/
def H (b b' : ℝ) : ℝ := (b - b') / 2

/-- Conditional half-length at a scalar midpoint coordinate `u`. -/
def ℓ (b b' u : ℝ) : ℝ := (R b b' - max |u| |H b b'|)⁺

/-- Scalar midpoint density for positive widths `b` and `b'`. -/
def f (b b' u : ℝ) : ℝ := ℓ b b' u / (b * b')

/-- Differential entropy of a real density with integrable `p log p`. -/
def h (p : ℝ → ℝ) : ℝ := -(∫ u, p u * log (p u))

section Pointwise

variable {b b' : ℝ}

/-- The rise from either end of the support to the plateau. -/
theorem R_sub_abs_H (b b' : ℝ) : R b b' - |H b b'| = min b b' := by
  unfold R H
  rcases le_total b b' with hle | hle
  · rw [min_eq_left hle, abs_of_nonpos (by linarith : (b - b') / 2 ≤ 0)]
    ring
  · rw [min_eq_right hle, abs_of_nonneg (by linarith : 0 ≤ (b - b') / 2)]
    ring

/-- The plateau length equals the difference of the ordered widths. -/
theorem two_mul_abs_H (b b' : ℝ) : 2 * |H b b'| = max b b' - min b b' := by
  have he := R_sub_abs_H b b'
  unfold R at he
  linarith [min_add_max b b']

/-- The half-length is continuous even at both ends of the support. -/
theorem continuous_ℓ (b b' : ℝ) : Continuous (ℓ b b') := by
  change Continuous (fun u : ℝ => max (R b b' - max |u| |H b b'|) 0)
  fun_prop

/-- The density is nonnegative for positive widths. -/
theorem f_nonneg (hb : 0 < b) (hb' : 0 < b') (u : ℝ) : 0 ≤ f b b' u :=
  div_nonneg (posPart_nonneg _) (mul_pos hb hb').le

/-- A transform vanishing at zero is supported inside the two outer endpoints. -/
theorem support_comp_ℓ (b b' : ℝ) {g : ℝ → ℝ} (hg0 : g 0 = 0) :
    Function.support (fun u => g (ℓ b b' u)) ⊆ Ioc (-R b b') (R b b') := by
  intro u hu
  have huR : |u| < R b b' := by
    by_contra! hle
    have hz : ℓ b b' u = 0 :=
      posPart_eq_zero.mpr (sub_nonpos.mpr (hle.trans (le_max_left _ _)))
    exact hu ((congrArg g hz).trans hg0)
  exact ⟨(abs_lt.mp huR).1, (abs_lt.mp huR).2.le⟩

/-- Continuous transforms of the half-length vanishing at zero are integrable. -/
theorem integrable_comp_ℓ (b b' : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) :
    Integrable (fun u => g (ℓ b b' u)) := by
  apply (integrableOn_iff_integrable_of_support_subset (support_comp_ℓ b b' hg0)).mp
  exact (hg.comp (continuous_ℓ b b')).integrableOn_Ioc

/-- On the plateau, positive widths give the smaller width as half-length. -/
theorem ℓ_plateau (hb : 0 < b) (hb' : 0 < b') {u : ℝ} (hu : |u| ≤ |H b b'|) :
    ℓ b b' u = min b b' := by
  rw [ℓ, max_eq_right hu, R_sub_abs_H, posPart_eq_self.mpr (le_min hb.le hb'.le)]

/-- Between either end of the plateau and the support boundary the slope has magnitude one. -/
theorem ℓ_ramp {u : ℝ} (hu : |H b b'| ≤ |u|) (huR : |u| ≤ R b b') :
    ℓ b b' u = R b b' - |u| := by
  rw [ℓ, max_eq_left hu, posPart_eq_self.mpr (sub_nonneg.mpr huR)]

/-- For positive widths, substituting the half-length on the falling ramp reverses its limits. -/
theorem integral_right_ramp (hb : 0 < b) (hb' : 0 < b') (g : ℝ → ℝ) :
    (∫ u in |H b b'|..R b b', g (ℓ b b' u)) = ∫ t in (0 : ℝ)..min b b', g t := by
  have hHR : |H b b'| ≤ R b b' := sub_nonneg.mp
    ((R_sub_abs_H b b').symm ▸ le_min hb.le hb'.le : 0 ≤ R b b' - |H b b'|)
  calc
    _ = ∫ u in |H b b'|..R b b', g (R b b' - u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hHR] at hu
      have hu0 := abs_of_nonneg ((abs_nonneg _).trans hu.1)
      dsimp only
      rw [ℓ_ramp (hu0.symm ▸ hu.1) (hu0.symm ▸ hu.2), hu0]
    _ = _ := by rw [intervalIntegral.integral_comp_sub_left, sub_self, R_sub_abs_H]

/-- For positive widths, reflection gives the same integral on the rising ramp. -/
theorem integral_left_ramp (hb : 0 < b) (hb' : 0 < b') (g : ℝ → ℝ) :
    (∫ u in (-R b b')..(-|H b b'|), g (ℓ b b' u)) = ∫ t in (0 : ℝ)..min b b', g t := by
  rw [← intervalIntegral.integral_comp_neg (fun u => g (ℓ b b' u))]
  simpa only [ℓ, abs_neg] using integral_right_ramp hb hb' g

/-- For positive widths the central interval contributes its length times the plateau value. -/
theorem integral_plateau (hb : 0 < b) (hb' : 0 < b') (g : ℝ → ℝ) :
    (∫ u in (-|H b b'|)..|H b b'|, g (ℓ b b' u)) = (max b b' - min b b') * g (min b b') := by
  calc
    _ = ∫ _ in (-|H b b'|)..|H b b'|, g (min b b') := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (neg_le_self (abs_nonneg _))] at hu
      exact congrArg g (ℓ_plateau hb hb' (abs_le.mpr hu))
    _ = _ := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, ← two_mul, two_mul_abs_H]

/-- Sum the plateau and two ramps for positive widths and continuous `g` vanishing at zero. -/
theorem integral_comp_ℓ (hb : 0 < b) (hb' : 0 < b') {g : ℝ → ℝ}
    (hg : Continuous g) (hg0 : g 0 = 0) :
    (∫ u, g (ℓ b b' u)) =
      (max b b' - min b b') * g (min b b') + 2 * ∫ t in (0 : ℝ)..min b b', g t := by
  have hc : Continuous (fun u => g (ℓ b b' u)) := hg.comp (continuous_ℓ b b')
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (support_comp_ℓ b b' hg0),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-R b b') (-|H b b'|)) (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-|H b b'|) |H b b'|) (hc.intervalIntegrable _ _),
    integral_left_ramp hb hb', integral_plateau hb hb', integral_right_ramp hb hb']
  ring

/-- The logarithmic contribution of one ramp of positive height `l`. -/
theorem integral_mul_log {l : ℝ} (hl : 0 < l) :
    (∫ x in (0 : ℝ)..l, x * log x) = l ^ 2 / 2 * log l - l ^ 2 / 4 := by
  let v := fun x : ℝ => x * (x * log x) / 2 - x ^ 2 / 4
  have hv : Continuous v :=
    (continuous_id.mul Real.continuous_mul_log |>.div_const 2).sub
      ((continuous_id.pow 2).div_const 4)
  have hd : ∀ x ∈ Ioo (0 : ℝ) l, HasDerivAt v (x * log x) x := by
    intro x hx
    have hn := hx.1.ne'
    have h := (((hasDerivAt_id' x).mul (Real.hasDerivAt_mul_log hn)).div_const 2).sub
      (((hasDerivAt_id' x).pow 2).div_const 4)
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl.le hv.continuousOn hd
    (Real.continuous_mul_log.intervalIntegrable _ _)]
  dsimp [v]
  ring

/-- The area of the unnormalized trapezoid for positive widths. -/
theorem integral_ℓ (hb : 0 < b) (hb' : 0 < b') : (∫ u, ℓ b b' u) = b * b' := by
  rw [integral_comp_ℓ hb hb' (g := fun x => x) continuous_id rfl, integral_id,
    ← min_mul_max b b']
  ring

/-- The unnormalized logarithmic moment for positive widths. -/
theorem integral_ℓ_mul_log (hb : 0 < b) (hb' : 0 < b') :
    (∫ u, ℓ b b' u * log (ℓ b b' u)) = b * b' * log (min b b') - min b b' ^ 2 / 2 := by
  rw [integral_comp_ℓ hb hb' Real.continuous_mul_log (by simp), integral_mul_log (lt_min hb hb'),
    ← min_mul_max b b']
  ring

/-- The entropy integrand for positive widths, including points of zero density. -/
theorem f_mul_log_eq (hb : 0 < b) (hb' : 0 < b') (u : ℝ) :
    f b b' u * log (f b b' u) =
      (ℓ b b' u * log (ℓ b b' u) - ℓ b b' u * log (b * b')) / (b * b') := by
  unfold f
  by_cases hn : ℓ b b' u = 0
  · simp [hn]
  rw [Real.log_div hn (mul_pos hb hb').ne']
  ring

/-- The logarithm of the squared half-length, weighted by the density. -/
theorem f_log_sq_eq (b b' u : ℝ) :
    f b b' u * log (ℓ b b' u ^ 2) =
      2 * (ℓ b b' u * log (ℓ b b' u)) / (b * b') := by
  unfold f
  rw [Real.log_pow]
  push_cast
  ring

/-- All three scalar integrands are integrable for positive widths. -/
theorem integrable_trapezoid (hb : 0 < b) (hb' : 0 < b') :
    Integrable (f b b') ∧ Integrable (fun u => f b b' u * log (f b b' u)) ∧
    Integrable (fun u => f b b' u * log (ℓ b b' u ^ 2)) := by
  have hi : Integrable (ℓ b b') := integrable_comp_ℓ b b' (g := fun x => x) continuous_id rfl
  have hj := integrable_comp_ℓ b b' Real.continuous_mul_log (by simp)
  simp_rw [f_mul_log_eq hb hb', f_log_sq_eq]
  exact ⟨hi.div_const _, (hj.sub (hi.mul_const _)).div_const _, (hj.const_mul _).div_const _⟩

/-- Normalization and both exact scalar formulas for any two positive widths. -/
theorem trapezoid (hb : 0 < b) (hb' : 0 < b') :
    (∫ u, f b b' u) = 1 ∧
    2 * h (f b b') = 2 * log (max b b') + min b b' / max b b' ∧
    (∫ u, f b b' u * log (ℓ b b' u ^ 2)) = 2 * log (min b b') - min b b' / max b b' := by
  have hl := lt_min hb hb'
  have hh := hb.trans_le (le_max_left b b')
  refine ⟨?_, ?_, ?_⟩
  · unfold f
    rw [integral_div, integral_ℓ hb hb', div_self (mul_pos hb hb').ne']
  · unfold h
    simp_rw [f_mul_log_eq hb hb']
    rw [integral_div, integral_sub (integrable_comp_ℓ b b' Real.continuous_mul_log (by simp))
      ((integrable_comp_ℓ b b' (g := fun x => x) continuous_id rfl).mul_const _),
      integral_mul_const, integral_ℓ hb hb', integral_ℓ_mul_log hb hb',
      ← min_mul_max b b', Real.log_mul hl.ne' hh.ne']
    field_simp
    ring
  · simp_rw [f_log_sq_eq]
    rw [integral_div, integral_const_mul, integral_ℓ_mul_log hb hb', ← min_mul_max b b']
    field_simp

/-- Remainder in the logarithm bound at one. -/
def phi (x : ℝ) : ℝ := x - 1 - log x

/-- The logarithmic remainder is nonnegative at a positive argument. -/
theorem phi_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ phi x :=
  sub_nonneg.mpr (Real.log_le_sub_one_of_pos hx)

/-- Squaring the argument adds an explicit square to twice the remainder. -/
theorem phi_sq (x : ℝ) : phi (x ^ 2) = (x - 1) ^ 2 + 2 * phi x := by
  unfold phi
  rw [Real.log_pow]
  norm_num
  ring

/-- For `0 < l ≤ h` the ratio remainder is controlled by the squared widths. -/
theorem phi_ratio_le {l h : ℝ} (hl : 0 < l) (hle : l ≤ h) :
    phi (l / h) ≤ 2 * (phi (l ^ 2) + phi (h ^ 2)) := by
  have hh := hl.trans_le hle
  have haux : phi (l / h) ≤ phi l + phi h + (h - 1) * (1 - l / h) := by
    unfold phi
    rw [Real.log_div hl.ne' hh.ne']
    nlinarith only [Real.log_le_sub_one_of_pos hh, mul_div_cancel₀ l hh.ne']
  rw [phi_sq, phi_sq]
  rcases le_total h 1 with he | he
  · have ha := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he)
      (sub_nonneg.mpr ((div_le_one hh).mpr hle))
    linarith [phi_nonneg hl, phi_nonneg hh, sq_nonneg (l - 1), sq_nonneg (h - 1)]
  · have ha : 1 - l / h ≤ h - l := by
      apply (mul_le_mul_iff_left₀ hh).mp
      rw [sub_mul, div_mul_cancel₀ l hh.ne']
      nlinarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hle)]
    have hb := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr he)
    nlinarith only [haux, hb, phi_nonneg hl, phi_nonneg hh, sq_nonneg (h + l - 2),
      sq_nonneg (h - 1), sq_nonneg (l - 1)]

/-- For positive widths the two logarithmic expressions have opposite ratio corrections. -/
theorem log_brackets {l h : ℝ} (hl : 0 < l) (hh : 0 < h) :
    2 * log h + l / h - 1 = log l + log h + phi (l / h) ∧
    2 * log l - l / h + 1 = log l + log h - phi (l / h) := by
  unfold phi
  rw [Real.log_div hl.ne' hh.ne']
  constructor <;> ring

/-- Ratio of the smaller width to the larger width. -/
def q (b b' : ℝ) : ℝ := min b b' / max b b'

/-- For two positive widths the ratio remainder is bounded in either order. -/
theorem phi_q_bounds (hb : 0 < b) (hb' : 0 < b') :
    0 ≤ phi (q b b') ∧ phi (q b b') ≤ 2 * (phi (b ^ 2) + phi (b' ^ 2)) := by
  unfold q
  refine ⟨phi_nonneg (div_pos (lt_min hb hb') (hb.trans_le (le_max_left _ _))), ?_⟩
  rcases le_total b b' with he | he
  · rw [min_eq_left he, max_eq_right he]
    exact phi_ratio_le hb he
  · rw [min_eq_right he, max_eq_left he, add_comm]
    exact phi_ratio_le hb' he

/-- Exact scalar identities in §5 for two positive widths. -/
theorem trapezoid_brackets (hb : 0 < b) (hb' : 0 < b') :
    2 * h (f b b') = 1 + log b + log b' + phi (q b b') ∧
    (∫ u, f b b' u * log (ℓ b b' u ^ 2)) = -1 + log b + log b' - phi (q b b') := by
  obtain ⟨_, hA, hB⟩ := trapezoid hb hb'
  have hl := lt_min hb hb'
  have hh := hb.trans_le (le_max_left b b')
  have he : log (min b b') + log (max b b') = log b + log b' := by
    rw [← Real.log_mul hl.ne' hh.ne', min_mul_max, Real.log_mul hb.ne' hb'.ne']
  obtain ⟨ha, hb₁⟩ := log_brackets hl hh
  unfold q
  constructor <;> linarith only [ha, hb₁, hA, hB, he]

end Pointwise

section Averages

open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {b b' : Ω → ℝ}

/-- Second moment minus one is the variance of a square-integrable width of mean one. -/
theorem variance_eq_second_sub_one (hb : AEMeasurable b μ) (hm : ∫ ω, b ω ∂μ = 1)
    (hsq : Integrable (fun ω => b ω ^ 2) μ) :
    variance b μ = (∫ ω, b ω ^ 2 ∂μ) - 1 := by
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq hb.aestronglyMeasurable).mpr hsq)]
  simp only [Pi.pow_apply, hm, one_pow]

/-- Log second moment is at most the variance for a square-integrable width of mean one. -/
theorem log_second_le_variance (hb : AEMeasurable b μ) (hm : ∫ ω, b ω ∂μ = 1)
    (hsq : Integrable (fun ω => b ω ^ 2) μ) :
    log (∫ ω, b ω ^ 2 ∂μ) ≤ variance b μ := by
  have he := variance_eq_second_sub_one hb hm hsq
  rw [he]
  exact Real.log_le_sub_one_of_pos (by linarith [variance_nonneg b μ])

/-- For mean one and integrable square and logarithm, the squared-width cost is explicit. -/
theorem integral_phi_sq (hb : AEMeasurable b μ) (hm : ∫ ω, b ω ∂μ = 1)
    (hsq : Integrable (fun ω => b ω ^ 2) μ) (hlog : Integrable (fun ω => log (b ω)) μ) :
    Integrable (fun ω => phi (b ω ^ 2)) μ ∧
    (∫ ω, phi (b ω ^ 2) ∂μ) = variance b μ - 2 * ∫ ω, log (b ω) ∂μ := by
  simp only [phi, Real.log_pow, Nat.cast_ofNat]
  have hi : Integrable (fun ω => b ω ^ 2 - 1) μ := hsq.sub (integrable_const _)
  refine ⟨hi.sub (hlog.const_mul _), ?_⟩
  rw [integral_sub hi (hlog.const_mul 2), integral_sub hsq (integrable_const (1 : ℝ)),
    integral_const_mul, variance_eq_second_sub_one hb hm hsq]
  simp

/-- For positive identically distributed widths of mean one, the expected ratio correction is
controlled by the variance and the log moment. Only the first width needs moment hypotheses. -/
theorem integral_phi_q (hid : IdentDistrib b b' μ μ) (hp : ∀ᵐ ω ∂μ, 0 < b ω)
    (hm : ∫ ω, b ω ∂μ = 1) (hsq : Integrable (fun ω => b ω ^ 2) μ)
    (hlog : Integrable (fun ω => log (b ω)) μ) :
    Integrable (fun ω => phi (q (b ω) (b' ω))) μ ∧
    0 ≤ (∫ ω, phi (q (b ω) (b' ω)) ∂μ) ∧
    (∫ ω, phi (q (b ω) (b' ω)) ∂μ) ≤ 4 * (variance b μ - 2 * ∫ ω, log (b ω) ∂μ) := by
  have hb := hid.aemeasurable_fst
  have hb' := hid.aemeasurable_snd
  have hp' : ∀ᵐ ω ∂μ, 0 < b' ω := hid.ae_snd (p := fun x => 0 < x) measurableSet_Ioi hp
  obtain ⟨hi, he⟩ := integral_phi_sq hb hm hsq hlog
  have hdist := hid.comp (u := fun x => phi (x ^ 2)) (by unfold phi; fun_prop)
  have hi' : Integrable (fun ω => phi (b' ω ^ 2)) μ := hdist.integrable_snd hi
  have he' : (∫ ω, phi (b' ω ^ 2) ∂μ) = ∫ ω, phi (b ω ^ 2) ∂μ := hdist.integral_eq.symm
  have hbounds : ∀ᵐ ω ∂μ, 0 ≤ phi (q (b ω) (b' ω)) ∧
      phi (q (b ω) (b' ω)) ≤ 2 * (phi (b ω ^ 2) + phi (b' ω ^ 2)) := by
    filter_upwards [hp, hp'] with ω h₁ h₂ using phi_q_bounds h₁ h₂
  have hd := (hi.add hi').const_mul 2
  have hq : Integrable (fun ω => phi (q (b ω) (b' ω))) μ := by
    refine hd.mono' (by unfold phi q; fun_prop) ?_
    filter_upwards [hbounds] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
    exact hω.2
  refine ⟨hq, integral_nonneg_of_ae (hbounds.mono fun _ hω => hω.1), ?_⟩
  have hle := integral_mono_ae hq hd (hbounds.mono fun _ hω => hω.2)
  simp only [Pi.add_apply] at hle
  rw [integral_const_mul, integral_add hi hi', he', he] at hle
  linarith only [hle]

/-- For identically distributed positive widths with integrable log and ratio remainder,
both scalar quantities are integrable and the mean corrections have opposite signs. -/
theorem averaged_trapezoid (hid : IdentDistrib b b' μ μ) (hp : ∀ᵐ ω ∂μ, 0 < b ω)
    (hlog : Integrable (fun ω => log (b ω)) μ)
    (hq : Integrable (fun ω => phi (q (b ω) (b' ω))) μ) :
    Integrable (fun ω => h (f (b ω) (b' ω))) μ ∧
    Integrable (fun ω => ∫ u, f (b ω) (b' ω) u * log (ℓ (b ω) (b' ω) u ^ 2)) μ ∧
    2 * (∫ ω, h (f (b ω) (b' ω)) ∂μ) - 1 =
      2 * (∫ ω, log (b ω) ∂μ) + (∫ ω, phi (q (b ω) (b' ω)) ∂μ) ∧
    (∫ ω, (∫ u, f (b ω) (b' ω) u * log (ℓ (b ω) (b' ω) u ^ 2)) ∂μ) + 1 =
      2 * (∫ ω, log (b ω) ∂μ) - (∫ ω, phi (q (b ω) (b' ω)) ∂μ) := by
  have hp' : ∀ᵐ ω ∂μ, 0 < b' ω := hid.ae_snd (p := fun x => 0 < x) measurableSet_Ioi hp
  have hdist := hid.comp Real.measurable_log
  have hlog' : Integrable (fun ω => log (b' ω)) μ := hdist.integrable_snd hlog
  have he : (∫ ω, log (b' ω) ∂μ) = ∫ ω, log (b ω) ∂μ := hdist.integral_eq.symm
  let s := fun ω => log (b ω) + log (b' ω)
  have hs : Integrable s μ := hlog.add hlog'
  have hes : (∫ ω, s ω ∂μ) = 2 * ∫ ω, log (b ω) ∂μ := by
    unfold s
    rw [integral_add hlog hlog', he, two_mul]
  have hA : (fun ω => h (f (b ω) (b' ω))) =ᵐ[μ]
      (fun ω => (s ω + phi (q (b ω) (b' ω)) + 1) / 2) := by
    filter_upwards [hp, hp'] with ω h₁ h₂
    dsimp only [s]
    linarith only [(trapezoid_brackets h₁ h₂).1]
  have hB : (fun ω => ∫ u, f (b ω) (b' ω) u * log (ℓ (b ω) (b' ω) u ^ 2)) =ᵐ[μ]
      (fun ω => s ω - phi (q (b ω) (b' ω)) - 1) := by
    filter_upwards [hp, hp'] with ω h₁ h₂
    dsimp only [s]
    linarith only [(trapezoid_brackets h₁ h₂).2]
  have ia : Integrable (fun ω => s ω + phi (q (b ω) (b' ω))) μ := hs.add hq
  have ib : Integrable (fun ω => s ω - phi (q (b ω) (b' ω))) μ := hs.sub hq
  have hi := integrable_const (μ := μ) (1 : ℝ)
  refine ⟨((ia.add hi).div_const 2).congr hA.symm, (ib.sub hi).congr hB.symm, ?_, ?_⟩
  · rw [integral_congr_ae hA, integral_div, integral_add ia hi, integral_add hs hq, hes]
    simp
    ring
  · rw [integral_congr_ae hB, integral_sub ib hi, integral_sub hs hq, hes]
    simp

/-- Per-block lower bounds for identically distributed positive widths of mean one.
The square and log are integrable and the negative expected log is bounded by `C` times variance. -/
theorem averaged_costs {C : ℝ} (hid : IdentDistrib b b' μ μ) (hp : ∀ᵐ ω ∂μ, 0 < b ω)
    (hm : ∫ ω, b ω ∂μ = 1) (hsq : Integrable (fun ω => b ω ^ 2) μ)
    (hlog : Integrable (fun ω => log (b ω)) μ)
    (hC : -(∫ ω, log (b ω) ∂μ) ≤ C * variance b μ) :
    -(2 * C + 1) * variance b μ ≤
      2 * (∫ ω, h (f (b ω) (b' ω)) ∂μ) - 1 - log (∫ ω, b ω ^ 2 ∂μ) ∧
    -(10 * C + 5) * variance b μ ≤
      (∫ ω, (∫ u, f (b ω) (b' ω) u * log (ℓ (b ω) (b' ω) u ^ 2)) ∂μ) + 1 -
        log (∫ ω, b ω ^ 2 ∂μ) := by
  obtain ⟨hq, hq₀, hq₁⟩ := integral_phi_q hid hp hm hsq hlog
  obtain ⟨_, _, hA, hB⟩ := averaged_trapezoid hid hp hlog hq
  have h₂ := log_second_le_variance hid.aemeasurable_fst hm hsq
  constructor
  · linarith only [hA, hq₀, hC, h₂]
  · linarith only [hB, hq₁, hC, h₂]

/-- Closed forms of the two bounds for positive identically distributed widths of mean one
with integrable square and log and a variance bound on the negative expected log. -/
theorem averaged_closed_form_costs {C : ℝ} (hid : IdentDistrib b b' μ μ) (hp : ∀ᵐ ω ∂μ, 0 < b ω)
    (hm : ∫ ω, b ω ∂μ = 1) (hsq : Integrable (fun ω => b ω ^ 2) μ)
    (hlog : Integrable (fun ω => log (b ω)) μ)
    (hC : -(∫ ω, log (b ω) ∂μ) ≤ C * variance b μ) :
    -(2 * C + 1) * variance b μ ≤
      (∫ ω, 2 * log (max (b ω) (b' ω)) + q (b ω) (b' ω) ∂μ) - 1 - log (∫ ω, b ω ^ 2 ∂μ) ∧
    -(10 * C + 5) * variance b μ ≤
      (∫ ω, 2 * log (min (b ω) (b' ω)) - q (b ω) (b' ω) ∂μ) + 1 - log (∫ ω, b ω ^ 2 ∂μ) := by
  have hp' : ∀ᵐ ω ∂μ, 0 < b' ω := hid.ae_snd (p := fun x => 0 < x) measurableSet_Ioi hp
  have heA : (fun ω => 2 * h (f (b ω) (b' ω))) =ᵐ[μ]
      (fun ω => 2 * log (max (b ω) (b' ω)) + q (b ω) (b' ω)) := by
    filter_upwards [hp, hp'] with ω h₁ h₂ using (trapezoid h₁ h₂).2.1
  have heB : (fun ω => ∫ u, f (b ω) (b' ω) u * log (ℓ (b ω) (b' ω) u ^ 2)) =ᵐ[μ]
      (fun ω => 2 * log (min (b ω) (b' ω)) - q (b ω) (b' ω)) := by
    filter_upwards [hp, hp'] with ω h₁ h₂ using (trapezoid h₁ h₂).2.2
  rw [← integral_congr_ae heA, integral_const_mul, ← integral_congr_ae heB]
  exact averaged_costs hid hp hm hsq hlog hC

/-- A common lower bound for both per-block costs under the same mean, moment and
logarithmic hypotheses. The log half-length cost is the smaller of the two. -/
theorem averaged_costs_common {C : ℝ} (hid : IdentDistrib b b' μ μ) (hp : ∀ᵐ ω ∂μ, 0 < b ω)
    (hm : ∫ ω, b ω ∂μ = 1) (hsq : Integrable (fun ω => b ω ^ 2) μ)
    (hlog : Integrable (fun ω => log (b ω)) μ)
    (hC : -(∫ ω, log (b ω) ∂μ) ≤ C * variance b μ) :
    -(10 * C + 5) * variance b μ ≤
      min (2 * (∫ ω, h (f (b ω) (b' ω)) ∂μ) - 1 - log (∫ ω, b ω ^ 2 ∂μ))
        ((∫ ω, (∫ u, f (b ω) (b' ω) u * log (ℓ (b ω) (b' ω) u ^ 2)) ∂μ) + 1 -
          log (∫ ω, b ω ^ 2 ∂μ)) := by
  obtain ⟨hq, hq₀, _⟩ := integral_phi_q hid hp hm hsq hlog
  obtain ⟨_, _, hA, hB⟩ := averaged_trapezoid hid hp hlog hq
  rw [min_eq_right (by linarith only [hA, hB, hq₀])]
  exact (averaged_costs hid hp hm hsq hlog hC).2

end Averages

end BlockMax.Scalar
