-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.TriangleCost
public import BlockMax.FixedRate
public import BlockMax.FaceDensity

/-! # Affinity of scalar midpoint densities

Version 1.00. Bounds for two pairs of nearby radii with the same signed labels.
-/

@[expose] public section
noncomputable section
namespace BlockMax.FaceAffinity

open MeasureTheory Set Filter Real Scalar TriangleCost FaceDensity FixedRate

/-- For positive radii the affinity integrand is integrable for every pair of labels. -/
theorem integrable_scalar_affinity (a e : Option Bool) {b c b' c' : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hb' : 0 < b') (hc' : 0 < c') :
    Integrable (fun x => √(scalar a e b c x) * √(scalar a e b' c' x)) := by
  have hi := integrable_scalar a e hb hc
  have hj := integrable_scalar a e hb' hc'
  have hm := (continuous_sqrt.comp_aestronglyMeasurable hi.1).mul
    (continuous_sqrt.comp_aestronglyMeasurable hj.1)
  refine ((hi.add hj).div_const 2).mono' hm (ae_of_all _ fun x => ?_)
  simp only [norm_eq_abs, abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)),
    Pi.add_apply]
  nlinarith only [sq_sqrt (scalar_nonneg a e hb hc x), sq_sqrt (scalar_nonneg a e hb' hc' x),
    sq_nonneg (√(scalar a e b c x) - √(scalar a e b' c' x))]

/-- The log inequality on the square-root ratio, with a separate zero-density case. -/
private theorem sq_sqrt_sub_le {p q u : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : 0 < p → exp (-u) = q) :
    (√p - √q) ^ 2 ≤ p * log p + p * u - p + q := by
  rcases hp.eq_or_lt with hz | hp
  · simp [← hz, sq_sqrt hq]
  have hq' : 0 < q := (hu hp) ▸ exp_pos _
  have hlog : log q = -u := by rw [← hu hp, log_exp]
  have hp' := sqrt_pos.mpr hp
  have h := log_le_sub_one_of_pos (div_pos (sqrt_pos.mpr hq') hp')
  rw [Real.log_div (sqrt_pos.mpr hq').ne' hp'.ne', log_sqrt hq, log_sqrt hp.le, hlog] at h
  have hm := mul_le_mul_of_nonneg_left h hp.le
  have he : p * (√q / √p) = √p * √q := by
    rw [← mul_div_assoc, div_eq_iff hp'.ne']
    linear_combination -√q * sq_sqrt hp.le
  rw [mul_sub p _ 1, he] at hm
  nlinarith only [sq_sqrt hp.le, sq_sqrt hq, hm]

/-- The compensated log cost against the common triangle of radius `r` and floor `a`. -/
private def excess (a r b c x : ℝ) : ℝ :=
  f b c x * log (f b c x) + f b c x * cost a r x - f b c x + ref r x

/-- With at least `a > 0` slack the clipped cost is exact wherever the trapezoid is positive. -/
private theorem sq_le_excess {a r b c : ℝ} (ha : 0 < a) (hr : R b c + a ≤ r)
    (hb : 0 < b) (hc : 0 < c) (x : ℝ) :
    (√(f b c x) - √(ref r x)) ^ 2 ≤ excess a r b c x := by
  apply sq_sqrt_sub_le (f_nonneg hb hc x) (div_nonneg (posPart_nonneg _) (sq_nonneg r))
  intro hp
  apply exp_neg_cost ha hr
  by_contra! hx
  have hz : ℓ b c x = 0 :=
    posPart_eq_zero.mpr (sub_nonpos.mpr (hx.le.trans (le_max_left _ _)))
  simp [f, hz] at hp

/-- Above one half, the deficit of the logarithm from its tangent is quadratic. -/
private theorem log_lower {b : ℝ} (hb : 1 / 2 ≤ b) :
    b - 1 - 2 * (b - 1) ^ 2 ≤ log b := by
  have hp : 0 < b := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have hi : b⁻¹ ≤ 2 - b + 2 * (b - 1) ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith only [mul_nonneg (show 0 ≤ 2 * b - 1 by linarith) (sq_nonneg (b - 1))]
  linarith only [hi, h]

/-- If both radii are within `δ ≤ 1/8` of one, the common triangle has slack in
`[2δ, 4δ]`. The linear terms of its mean cost cancel those of the entropy. -/
private theorem triangle_comparison {δ b c : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 1 / 8)
    (hb : 0 < b) (hc : 0 < c) (h₁ : |b - 1| ≤ δ) (h₂ : |c - 1| ≤ δ) :
    Integrable (excess (2 * δ) (1 + 3 * δ) b c) ∧
    (∀ x, (√(f b c x) - √(ref (1 + 3 * δ) x)) ^ 2 ≤
      excess (2 * δ) (1 + 3 * δ) b c x) ∧
    (∫ x, excess (2 * δ) (1 + 3 * δ) b c x) ≤ 242 * δ ^ 2 * (1 + log (3 / δ)) := by
  set a := 2 * δ
  set r := 1 + 3 * δ
  obtain ⟨hbl, hbu⟩ := abs_le.mp h₁
  obtain ⟨hcl, hcu⟩ := abs_le.mp h₂
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 / 4 := by unfold a; linarith
  have hr : 0 < r := by unfold r; positivity
  have hlo : R b c + a ≤ r := by unfold R a r; linarith
  have hhi : r ≤ R b c + 2 * a := by unfold R a r; linarith
  obtain ⟨hi, hj, _⟩ := integrable_trapezoid hb hc
  have hk := integrable_f_mul_cost ha r b c
  have hl : Integrable (ref r) := by rw [ref_eq_f]; exact (integrable_trapezoid hr hr).1
  have hsum : Integrable (fun x => f b c x * log (f b c x) + f b c x * cost a r x) :=
    hj.add hk
  refine ⟨(hsum.sub hi).add hl, sq_le_excess ha hlo hb hc, ?_⟩
  unfold excess
  rw [integral_add (hsum.sub' hi) hl, integral_sub hsum hi, integral_add hj hk,
    (trapezoid hb hc).1, integral_ref hr]
  have hh := (trapezoid_brackets hb hc).1
  unfold h at hh
  have hcost := integral_cost_le ha ha' hb hc hlo hhi
  have hlog : log (3 / a) ≤ log (3 / δ) :=
    log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hδ (by unfold a; linarith))
  have hlog₀ : 0 ≤ log (3 / δ) := log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
  have herror := mul_le_mul_of_nonneg_left hlog (sq_nonneg a)
  unfold a at herror hcost
  linarith only [hh, hcost, (phi_q_bounds hb hc).1, herror, mul_nonneg (sq_nonneg δ) hlog₀,
    log_lower (show 1 / 2 ≤ b by linarith), log_lower (show 1 / 2 ≤ c by linarith),
    sq_le_sq' hbl hbu, sq_le_sq' hcl hcu]

/-- A common reference bounds the affinity loss by the two squared distances. -/
private theorem pair_point {p q z u v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : (√p - z) ^ 2 ≤ u) (hv : (√q - z) ^ 2 ≤ v) :
    (p + q) / 2 - u - v ≤ √p * √q := by
  nlinarith only [hu, hv, sq_sqrt hp, sq_sqrt hq, sq_nonneg (√p + √q - 2 * z)]

/-- For four positive radii within `0 < δ ≤ 1/8` of one, two ordinary midpoint
densities have affinity loss at most `484 δ² (1 + log (3 / δ))`. -/
theorem ordinary_affinity_ge {δ b c b' c' : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 1 / 8)
    (hb : 0 < b) (hc : 0 < c) (hb' : 0 < b') (hc' : 0 < c')
    (h₁ : |b - 1| ≤ δ) (h₂ : |c - 1| ≤ δ) (h₃ : |b' - 1| ≤ δ) (h₄ : |c' - 1| ≤ δ) :
    1 - 484 * δ ^ 2 * (1 + log (3 / δ)) ≤ ∫ x, √(f b c x) * √(f b' c' x) := by
  obtain ⟨hi, hp, hu⟩ := triangle_comparison hδ hsmall hb hc h₁ h₂
  obtain ⟨hj, hq, hv⟩ := triangle_comparison hδ hsmall hb' hc' h₃ h₄
  have hf := (integrable_trapezoid hb hc).1
  have hg := (integrable_trapezoid hb' hc').1
  have hk := (hf.add hg).div_const 2
  have hm : Integrable (fun x => √(f b c x) * √(f b' c' x)) :=
    integrable_scalar_affinity none none hb hc hb' hc'
  have hle := integral_mono ((hk.sub hi).sub hj) hm
    (fun x => pair_point (f_nonneg hb hc x) (f_nonneg hb' hc' x) (hp x) (hq x))
  rw [integral_sub' (hk.sub hi) hj, integral_sub' hk hi, integral_div, integral_add' hf hg,
    (trapezoid hb hc).1, (trapezoid hb' hc').1] at hle
  linarith only [hu, hv, hle]

/-- For a shared sign and all four radii within `1/4` of one, the shifted uniforms
both cover the interval of length `1/2` centered at the signed half-unit. -/
theorem shifted_affinity_ge (sign : Bool) {b c b' c' : ℝ}
    (h₁ : |b - 1| ≤ 1 / 4) (h₂ : |c - 1| ≤ 1 / 4)
    (h₃ : |b' - 1| ≤ 1 / 4) (h₄ : |c' - 1| ≤ 1 / 4) :
    1 / 4 ≤ ∫ x, √(scalar (some sign) none b c x) * √(scalar (some sign) none b' c' x) := by
  let m : ℝ := (if sign then 1 else -1) / 2
  let s := Icc (m - 1 / 4) (m + 1 / 4)
  have pos {t : ℝ} (ht : |t - 1| ≤ 1 / 4) : 0 < t := by linarith [(abs_le.mp ht).1]
  have lower {u v x : ℝ} (hu : |u - 1| ≤ 1 / 4) (hv : |v - 1| ≤ 1 / 4)
      (hx : x ∈ s) : 1 / 2 ≤ scalar (some sign) none u v x := by
    obtain ⟨hul, huu⟩ := abs_le.mp hu
    obtain ⟨hvl, hvu⟩ := abs_le.mp hv
    rw [scalar, shifted, indicator_of_mem]
    · rw [← one_div]
      exact one_div_le_one_div_of_le (pos hv) (by linarith)
    · cases sign <;> simp [s, m] at hx ⊢ <;> constructor <;> linarith
  have hi := integrable_scalar_affinity (some sign) none (pos h₁) (pos h₂) (pos h₃) (pos h₄)
  calc
    1 / 4 = ∫ _x in s, (1 / 2 : ℝ) := by
      rw [setIntegral_const, volume_real_Icc, smul_eq_mul, max_eq_left (by linarith)]
      ring
    _ ≤ ∫ x in s, √(scalar (some sign) none b c x) * √(scalar (some sign) none b' c' x) := by
      apply setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) hi.restrict
        measurableSet_Icc
      intro x hx
      exact (mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.le.trans
        (mul_le_mul (sqrt_le_sqrt (lower h₁ h₂ hx)) (sqrt_le_sqrt (lower h₃ h₄ hx))
          (sqrt_nonneg _) (sqrt_nonneg _))
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun _ => mul_nonneg (sqrt_nonneg _)
      (sqrt_nonneg _))

/-- For fixed `J ≥ 1`, the radius error eventually meets the smallness condition
and the logarithmic loss is at most `2420 J² / d`. -/
private theorem eventually_loss {J : ℝ} (hJ : 1 ≤ J) :
    ∀ᶠ d : ℕ in atTop, 0 < J * step d ∧ J * step d ≤ 1 / 8 ∧
      484 * (J * step d) ^ 2 * (1 + log (3 / (J * step d))) ≤ 2420 * J ^ 2 / d := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hr : Tendsto rate atTop atTop := hn.atTop_mul_atTop₀ (tendsto_log_atTop.comp hn)
  have ht : Tendsto step atTop (nhds 0) := (tendsto_sqrt_atTop.comp hr).inv_tendsto_atTop
  have hu : Tendsto (fun d => J * step d) atTop (nhds 0) := by
    simpa only [mul_zero] using ht.const_mul J
  filter_upwards [eventually_rate, hu.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))]
    with d hd hsmall
  obtain ⟨hd, _, hs, _, hrate⟩ := hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hle := le_mul_of_one_le_left hs.le hJ
  have hp := hs.trans_le hle
  refine ⟨hp, le_of_lt hsmall, ?_⟩
  have hlog : log (3 / (J * step d)) ≤ log (3 / step d) :=
    log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hs hle)
  rw [le_div_iff₀ hd']
  calc
    _ ≤ 484 * (J * step d) ^ 2 * (1 + log (3 / step d)) * d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog) (by positivity)) hd'.le
    _ = 484 * J ^ 2 * (d * step d ^ 2 * (1 + log (3 / step d))) := by ring
    _ ≤ 484 * J ^ 2 * 5 := mul_le_mul_of_nonneg_left hrate (by positivity)
    _ = _ := by ring

/-- For fixed `J ≥ 1` and all large `d`, four positive radii within `J * step d`
of one give affinity at least `1 - C / d` for two free inputs and `1/4` for
one free input. Both densities use the same signed labels. -/
theorem eventually_scalar_affinity {J : ℝ} (hJ : 1 ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ {b c b' c' : ℝ},
      0 < b → 0 < c → 0 < b' → 0 < c' →
      |b - 1| ≤ J * step d → |c - 1| ≤ J * step d →
      |b' - 1| ≤ J * step d → |c' - 1| ≤ J * step d →
      ∀ (a e : Option Bool), a = none ∨ e = none →
      (if a = none ∧ e = none then 1 - C / d else 1 / 4) ≤
        ∫ x, √(scalar a e b c x) * √(scalar a e b' c' x) := by
  have hJ' : 0 < J := by linarith
  refine ⟨2420 * J ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_loss hJ] with d hd
  obtain ⟨hp, hs, hl⟩ := hd
  have hu : J * step d ≤ 1 / 4 := by linarith
  intro b c b' c' hb hc hb' hc' h₁ h₂ h₃ h₄ a e hfree
  cases a <;> cases e
  · rw [ite_eq_left ⟨rfl, rfl⟩]
    exact (sub_le_sub_left hl 1).trans (ordinary_affinity_ge hp hs hb hc hb' hc' h₁ h₂ h₃ h₄)
  · rename_i sign
    rw [ite_eq_right (by simp)]
    exact shifted_affinity_ge sign (h₂.trans hu) (h₁.trans hu) (h₄.trans hu) (h₃.trans hu)
  · rename_i sign
    rw [ite_eq_right (by simp)]
    exact shifted_affinity_ge sign (h₁.trans hu) (h₂.trans hu) (h₃.trans hu) (h₄.trans hu)
  · simp at hfree

end BlockMax.FaceAffinity
