-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import BlockMax.Scalar

@[expose] public section

noncomputable section

namespace BlockMax.TriangleCost

open MeasureTheory Set Real Scalar

/-! # Scalar comparison with a larger triangle

The reference density keeps its original support. A positive floor in its
logarithmic score makes the score continuous and leaves sample values
unchanged when the comparison radius has at least that much slack.
-/

/-- The triangular reference of radius `r`, normalized when `r > 0`. -/
def ref (r x : ℝ) : ℝ := (r - |x|)⁺ / r ^ 2

/-- The reference coincides with the equal-width trapezoid. -/
theorem ref_eq_f (r : ℝ) : ref r = f r r := by
  funext x
  have hR : R r r = r := by unfold R; ring
  simp [ref, f, ℓ, hR, H, sq]

/-- A positive comparison radius gives a probability density. -/
theorem integral_ref {r : ℝ} (hr : 0 < r) : (∫ x, ref r x) = 1 := by
  rw [ref_eq_f]
  exact (trapezoid hr hr).1

/-- Clipped negative log score for floor `a` and radius `r`. -/
def cost (a r x : ℝ) : ℝ := 2 * log r - log (max a (r - |x|))

/-- A positive floor makes the score continuous for each fixed radius. -/
theorem continuous_cost {a : ℝ} (ha : 0 < a) (r : ℝ) : Continuous (cost a r) :=
  continuous_const.sub ((continuous_const.max (continuous_const.sub continuous_abs)).log
    (fun _ => (lt_of_lt_of_le ha (le_max_left _ _)).ne'))

/-- At distance at least `a > 0` from the boundary, clipping is inactive. -/
theorem exp_neg_cost_eq_ref {a r x : ℝ} (ha : 0 < a) (hx : a ≤ r - |x|) :
    exp (-cost a r x) = ref r x := by
  have h : 0 < r - |x| := ha.trans_le hx
  have hr : 0 < r := by linarith [abs_nonneg x]
  rw [cost, max_eq_right hx, neg_sub, exp_sub, exp_log h, two_mul, exp_add,
    exp_log hr, ref, posPart_eq_self.mpr h.le, sq]

/-- For `a > 0` and `r ≥ R b c + a`, the score recovers the reference on the support. -/
theorem exp_neg_cost {a b c r x : ℝ} (ha : 0 < a) (hr : R b c + a ≤ r)
    (hx : |x| ≤ R b c) : exp (-cost a r x) = ref r x :=
  exp_neg_cost_eq_ref ha (by linarith)

private theorem support_weighted (b c : ℝ) (g : ℝ → ℝ) :
    Function.support (fun x => ℓ b c x * g x) ⊆ Ioc (-R b c) (R b c) := by
  intro x hx
  apply support_comp_ℓ b c (g := id) rfl
  exact fun hz => hx (by simp [show ℓ b c x = 0 from hz])

private theorem integrable_ℓ_mul_cost {a : ℝ} (ha : 0 < a) (r b c : ℝ) :
    Integrable (fun x => ℓ b c x * cost a r x) := by
  apply (integrableOn_iff_integrable_of_support_subset (support_weighted b c _)).mp
  exact ((continuous_ℓ b c).mul (continuous_cost ha r)).integrableOn_Ioc

/-- For a positive floor the density-weighted score is integrable. -/
theorem integrable_f_mul_cost {a : ℝ} (ha : 0 < a) (r b c : ℝ) :
    Integrable (fun x => f b c x * cost a r x) := by
  simp_rw [f, div_mul_eq_mul_div]
  exact (integrable_ℓ_mul_cost ha r b c).div_const _

/-! ## Ramp estimate for ordered widths -/

/-- Continuous extension of `w / (w + d)` from `w ≥ 0` for positive slack `d`. -/
private def ramp (d w : ℝ) := w / (max 0 w + d)

private theorem ramp_cts {d : ℝ} (hd : 0 < d) : Continuous (ramp d) :=
  continuous_id.div (by fun_prop) (fun w => (add_pos_of_nonneg_of_pos
    (le_max_left 0 w) hd).ne')

private theorem ramp_integral {l d : ℝ} (hl : 0 < l) (hd : 0 < d) :
    (∫ w in (0 : ℝ)..l, ramp d w) = l - d * log ((l + d) / d) := by
  have hh (x : ℝ) (hx : x ∈ uIcc 0 l) :
      HasDerivAt (fun w : ℝ => w - d * log (w + d)) (ramp d x) x := by
    rw [uIcc_of_le hl.le] at hx
    have h := add_pos_of_nonneg_of_pos hx.1 hd
    convert (hasDerivAt_id' x).sub ((((hasDerivAt_id' x).add_const d).log h.ne').const_mul d)
      using 1
    rw [ramp, max_eq_right hx.1]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hh
    ((ramp_cts hd).intervalIntegrable _ _), Real.log_div (by positivity) hd.ne']
  simp only [zero_add]
  ring

private theorem ramp_bound {l h d : ℝ} (hl : 0 < l) (hh : l ≤ h) (hd : 0 < d) :
    2 * (l - d * log ((l + d) / d)) ≤ ∫ u, ramp d (ℓ l h u) := by
  rw [integral_comp_ℓ hl (hl.trans_le hh) (ramp_cts hd) (by simp [ramp]),
    min_eq_left hh, max_eq_right hh, ramp_integral hl hd]
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hh) (by unfold ramp; positivity))

/-- Positive slack `d` improves the log estimate at each nonzero half-length
`w` by at least `d / (w + d)`. Multiplication by `w` covers the endpoints. -/
private theorem point_bound {a l h d r : ℝ} (hd : 0 < d)
    (hr : r = (l + h) / 2 + d) (s : ℝ) :
    ℓ l h s * cost a r s ≤
      ℓ l h s * (2 * log r) - ℓ l h s * log (ℓ l h s) -
        d * ramp d (ℓ l h s) := by
  let w := ℓ l h s
  have hw : 0 ≤ w := posPart_nonneg _
  rcases hw.eq_or_lt with he | hp
  · change w * cost a r s ≤ w * (2 * log r) - w * log w - d * ramp d w
    simp [← he, ramp]
  have hws : w ≤ (l + h) / 2 - |s| := by
    have hm : ℓ l h s ≤ max ((l + h) / 2 - |s|) 0 :=
      max_le_max (sub_le_sub_left (le_max_left _ _) _) le_rfl
    exact (le_max_iff.mp hm).resolve_right (not_le.mpr hp)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hp (add_pos hp hd))
  rw [Real.log_div hp.ne' (add_pos hp hd).ne'] at hlog
  have hlog' : log w + d / (w + d) ≤ log (max a (r - |s|)) := by
    apply le_trans _ (Real.log_le_log (add_pos hp hd) (show w + d ≤ max a (r - |s|)
      from le_trans (by linarith) (le_max_right _ _)))
    have he : w / (w + d) + d / (w + d) = 1 := by rw [← add_div, div_self (add_pos hp hd).ne']
    linarith
  have hi := mul_le_mul_of_nonneg_left hlog' hp.le
  change w * cost a r s ≤ w * (2 * log r) - w * log w - d * ramp d w
  rw [ramp, max_eq_right hp.le, cost]
  linarith only [hi, show w * (d / (w + d)) = d * (w / (w + d)) by ring]

/-- For ordered positive widths and slack `d > 0`, integrate the correction
over the two ramps and drop the nonnegative plateau contribution. -/
private theorem scalar_raw {a l h d r : ℝ} (ha : 0 < a) (hl : 0 < l) (hh : l ≤ h)
    (hd : 0 < d) (hr : r = (l + h) / 2 + d) :
    (∫ s, f l h s * cost a r s) ≤
      2 * log r - log l + l / (2 * h) - 2 * d / h + 2 * d ^ 2 / (l * h) * log ((l + d) / d) := by
  have hp := hl.trans_le hh
  have hi := (integrable_comp_ℓ l h (g := fun x => x) continuous_id rfl).mul_const (2 * log r)
  have hj := integrable_comp_ℓ l h Real.continuous_mul_log (by simp)
  have hk := (integrable_comp_ℓ l h (ramp_cts hd) (by simp [ramp])).const_mul d
  have ht := integral_mono (integrable_ℓ_mul_cost ha r l h) ((hi.sub' hj).sub' hk)
    (fun s => point_bound (a := a) hd hr s)
  rw [integral_sub (hi.sub' hj) hk, integral_sub hi hj, integral_const_mul, integral_mul_const,
    integral_ℓ hl hp, integral_ℓ_mul_log hl hp, min_eq_left hh] at ht
  simp_rw [f, div_mul_eq_mul_div, integral_div]
  rw [div_le_iff₀ (mul_pos hl hp)]
  refine ht.trans ?_
  have hl' := mul_le_mul_of_nonneg_left (ramp_bound hl hh hd) hd.le
  apply le_trans (sub_le_sub_left hl' _)
  exact le_of_eq (by field_simp; ring)

/-! ## Widths between one half and three halves -/

private def error (a : ℝ) := 40 * a ^ 2 * (1 + log (3 / a))

private def budget (a b c : ℝ) :=
  1 / 2 + ((b - 1) + (c - 1)) / 2 + 40 * ((b - 1) ^ 2 + (c - 1) ^ 2) + error a

private theorem log_minor {l : ℝ} (hl : 1 / 2 ≤ l) :
    -log l ≤ 1 - l + 2 * (l - 1) ^ 2 := by
  have hp : 0 < l := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  apply h.trans
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hp]
  nlinarith [mul_nonneg (show 0 ≤ 2 * l - 1 by linarith) (sq_nonneg (l - 1))]

private theorem frac_minor {l h : ℝ} (hl : 1 / 2 ≤ l) (hh : l ≤ h) :
    l / (2 * h) ≤ 1 / 2 - (h - l) / 2 + (l - 1) ^ 2 + 2 * (h - 1) ^ 2 := by
  have hp : 0 < h := by linarith
  have hcross : (h - l) * (h - 1) ≤ (l - 1) ^ 2 + 2 * (h - 1) ^ 2 := by
    nlinarith [sq_nonneg (l + h - 2)]
  rw [div_le_iff₀ (by positivity : 0 < 2 * h)]
  nlinarith only [hcross, mul_nonneg (show 0 ≤ 2 * h - 1 by linarith)
    (show 0 ≤ (l - 1) ^ 2 + 2 * (h - 1) ^ 2 by positivity)]

private theorem frac_edge {d h : ℝ} (hh : 1 / 2 ≤ h) :
    2 * d - 2 * d / h ≤ 2 * (d ^ 2 + (h - 1) ^ 2) := by
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by linarith : 0 < h)]
  nlinarith [mul_nonneg (show 0 ≤ 2 * h - 1 by linarith)
    (show 0 ≤ d ^ 2 + (h - 1) ^ 2 by positivity), sq_nonneg (d - (h - 1))]

/-- Slack between `a` and `2 * a` gives a quadratic logarithmic error
when both widths are between one half and three halves and `0 < a ≤ 1/4`. -/
private theorem log_edge {a l h d : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 4)
    (hl : 1 / 2 ≤ l) (hh : l ≤ h) (hu : h ≤ 3 / 2) (hd : a ≤ d) (hd' : d ≤ 2 * a) :
    2 * d ^ 2 / (l * h) * log ((l + d) / d) + 2 * d ^ 2 ≤ error a := by
  have hp : 0 < d := by linarith
  have hlog : log ((l + d) / d) ≤ log (3 / a) := by
    apply log_le_log (div_pos (by linarith) hp)
    rw [div_le_div_iff₀ hp ha]
    nlinarith [mul_le_mul_of_nonneg_right (show l + d ≤ 3 by linarith) ha.le]
  have hle : 0 ≤ log (3 / a) := log_nonneg ((le_div_iff₀ ha).mpr (by linarith))
  have hsq : d ^ 2 ≤ 4 * a ^ 2 := by nlinarith
  have hlh : 1 / 4 ≤ l * h := by nlinarith
  have hf : 2 * d ^ 2 / (l * h) ≤ 32 * a ^ 2 := by
    rw [div_le_iff₀ (by linarith : 0 < l * h)]
    nlinarith [mul_le_mul_of_nonneg_left hlh (sq_nonneg a)]
  have hs := mul_le_mul_of_nonneg_right hf hle
  have h₁ := mul_le_mul_of_nonneg_left hlog
    (div_nonneg (by positivity : 0 ≤ 2 * d ^ 2) (by linarith : 0 ≤ l * h))
  unfold error
  nlinarith [mul_nonneg (sq_nonneg a) hle]

private theorem ordered_cost {a l h r : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 4)
    (hl : 1 / 2 ≤ l) (hh : l ≤ h) (hu : h ≤ 3 / 2)
    (hr : (l + h) / 2 + a ≤ r) (hr' : r ≤ (l + h) / 2 + 2 * a) :
    (∫ s, f l h s * cost a r s) ≤ budget a l h := by
  let d := r - (l + h) / 2
  have hd : a ≤ d := by unfold d; linarith
  have hd' : d ≤ 2 * a := by unfold d; linarith
  have he : r = (l + h) / 2 + d := by unfold d; ring
  refine (scalar_raw ha (by linarith : 0 < l) hh (by linarith : 0 < d) he).trans ?_
  have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < r)
  unfold budget
  linarith only [he, hlog, log_minor hl, frac_minor hl hh, frac_edge (d := d) (hl.trans hh),
    log_edge ha ha' hl hh hu hd hd', sq_nonneg (l - 1), sq_nonneg (h - 1)]

private theorem mesh_cost {a b c r : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 4)
    (hb : b ∈ Icc (1 / 2 : ℝ) (3 / 2)) (hc : c ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hr : (b + c) / 2 + a ≤ r) (hr' : r ≤ (b + c) / 2 + 2 * a) :
    (∫ s, f b c s * cost a r s) ≤ budget a b c := by
  rcases le_total b c with h | h
  · exact ordered_cost ha ha' hb.1 h hc.2 hr hr'
  · have hd : f b c = f c b := by
      funext x
      have hH : H b c = -H c b := by unfold H; ring
      rw [f, f, ℓ, ℓ, hH, abs_neg, mul_comm b, R, R, add_comm b]
    rw [hd, show budget a b c = budget a c b by unfold budget; ring]
    rw [add_comm b c] at hr hr'
    exact ordered_cost ha ha' hc.1 h hb.2 hr hr'

/-! ## A uniform bound for arbitrary positive widths

Subtract the constant `log r` before applying the density bound. On each
half of the sample support the remaining logarithmic integral is at most
the support radius, which cancels the reciprocal radius in the bound.
-/

private theorem f_le_inv_R {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (x : ℝ) :
    f b c x ≤ 1 / R b c := by
  have hR : 0 < R b c := by unfold R; positivity
  have hmax : R b c ≤ max b c := by
    unfold R
    linarith [le_max_left b c, le_max_right b c]
  have hw : ℓ b c x ≤ min b c := by
    apply max_le _ (le_min hb.le hc.le)
    exact (sub_le_sub_left (le_max_right |x| |H b c|) _).trans_eq (R_sub_abs_H b c)
  rw [f, div_le_div_iff₀ (mul_pos hb hc) hR, one_mul, ← min_mul_max b c]
  exact mul_le_mul hw hmax hR.le (le_min hb.le hc.le)

private theorem half_excess_le {a b c r : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hr : R b c < r) :
    (∫ x in (0 : ℝ)..R b c, f b c x * (cost a r x - log r)) ≤ 1 := by
  have hR : 0 < R b c := by unfold R; positivity
  have hlog : IntervalIntegrable (fun x => log (r - x)) volume 0 (R b c) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hR.le]
    exact (continuousOn_const.sub continuousOn_id).log
      (fun x hx => (sub_pos.mpr (hx.2.trans_lt hr)).ne')
  calc
    _ ≤ ∫ x in (0 : ℝ)..R b c, (log r - log (r - x)) / R b c := by
      have hf : Continuous (f b c) := (continuous_ℓ b c).div_const _
      apply intervalIntegral.integral_mono_on hR.le
        ((hf.mul ((continuous_cost ha r).sub continuous_const)).intervalIntegrable _ _)
        ((intervalIntegrable_const.sub hlog).div_const _)
      intro x hx
      have hpos := sub_pos.mpr (hx.2.trans_lt hr)
      have hcost : cost a r x - log r ≤ log r - log (r - x) := by
        rw [cost, abs_of_nonneg hx.1]
        linarith only [log_le_log hpos (le_max_right a (r - x))]
      have hnonneg := sub_nonneg.mpr (log_le_log hpos (sub_le_self r hx.1))
      rw [div_eq_inv_mul, ← one_div]
      exact (mul_le_mul_of_nonneg_left hcost (f_nonneg hb hc x)).trans
        (mul_le_mul_of_nonneg_right (f_le_inv_R hb hc x) hnonneg)
    _ ≤ 1 := by
      rw [intervalIntegral.integral_div, div_le_iff₀ hR,
        intervalIntegral.integral_sub intervalIntegrable_const hlog,
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_comp_sub_left, sub_zero, sub_zero, integral_log]
      have hp := sub_pos.mpr hr
      linarith only [mul_le_mul_of_nonneg_left (log_le_log hp (sub_le_self r hR.le)) hp.le]

/-- If the radius strictly covers the sample support, the mean cost is at most
`log r + 2` for all positive widths and every positive clipping floor. -/
theorem integral_cost_le_log_add_two {a b c r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hr : R b c < r) :
    (∫ x, f b c x * cost a r x) ≤ log r + 2 := by
  let g := fun x => f b c x * (cost a r x - log r)
  have hs : Function.support g ⊆ Ioc (-R b c) (R b c) := by
    intro x hx
    apply support_comp_ℓ b c (g := fun w => w / (b * c)) (zero_div _)
    exact fun hz => hx (by simp [g, show f b c x = 0 from hz])
  have hg : Continuous g :=
    ((continuous_ℓ b c).div_const _).mul ((continuous_cost ha r).sub continuous_const)
  have he : (∫ x in (-R b c)..0, g x) = ∫ x in (0 : ℝ)..R b c, g x := by
    simpa only [neg_zero, g, f, ℓ, cost, abs_neg] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := R b c) g).symm
  have hbound : (∫ x, g x) ≤ 2 := by
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hs,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable _ 0) (hg.intervalIntegrable _ _), he]
    exact (add_le_add (half_excess_le ha hb hc hr) (half_excess_le ha hb hc hr)).trans
      (by norm_num)
  simp only [g, mul_sub] at hbound
  rw [integral_sub (integrable_f_mul_cost ha r b c)
    ((integrable_trapezoid hb hc).1.mul_const _), integral_mul_const, (trapezoid hb hc).1]
    at hbound
  linarith

/-! ## Combining the two width ranges -/

private theorem sq_of_outside {x : ℝ} (hx : x ∉ Icc (1 / 2 : ℝ) (3 / 2)) :
    1 / 4 ≤ (x - 1) ^ 2 := by
  rw [mem_Icc, not_and_or] at hx
  rcases hx with hlo | hhi
  · nlinarith [not_le.mp hlo]
  · nlinarith [not_le.mp hhi]

/-- For positive widths and `0 < a ≤ 1/4`, any radius with slack in `[a, 2 * a]`
gives the scalar cross-entropy bound with constant 40. -/
theorem integral_cost_le {a b c r : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 4)
    (hb : 0 < b) (hc : 0 < c) (hr : R b c + a ≤ r) (hr' : r ≤ R b c + 2 * a) :
    (∫ x, f b c x * cost a r x) ≤
      1 / 2 + ((b - 1) + (c - 1)) / 2 + 40 * ((b - 1) ^ 2 + (c - 1) ^ 2) +
        40 * a ^ 2 * (1 + log (3 / a)) := by
  by_cases h : b ∈ Icc (1 / 2 : ℝ) (3 / 2) ∧ c ∈ Icc (1 / 2 : ℝ) (3 / 2)
  · exact mesh_cost ha ha' h.1 h.2 hr hr'
  have hsq : 1 / 4 ≤ (b - 1) ^ 2 + (c - 1) ^ 2 := by
    rcases not_and_or.mp h with h | h
    · exact (sq_of_outside h).trans (le_add_of_nonneg_right (sq_nonneg _))
    · exact (sq_of_outside h).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hlog : 0 ≤ log (3 / a) := log_nonneg ((le_div_iff₀ ha).mpr (by linarith))
  have herror : 0 ≤ 40 * a ^ 2 * (1 + log (3 / a)) := by positivity
  have hR : R b c < r := by linarith
  refine (integral_cost_le_log_add_two ha hb hc hR).trans ?_
  have hpos : 0 < R b c := by unfold R; positivity
  unfold R at hr'
  linarith only [log_le_sub_one_of_pos (hpos.trans hR), hr', ha', hsq, herror]

end BlockMax.TriangleCost
