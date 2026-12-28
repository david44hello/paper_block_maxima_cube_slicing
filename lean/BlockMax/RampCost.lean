-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import BlockMax.Scalar

@[expose] public section

noncomputable section

namespace BlockMax.RampCost

open MeasureTheory Set Scalar

/-! # Conditional costs for a single midpoint observation

With the radius estimate fixed, the density cancels the logarithmic singularity
in the loss. Both costs have a reciprocal bound away from the endpoints and
a constant bound on a short interval at each endpoint.
-/

/-- Estimated half-length with a floor at the reciprocal square root of `d`. -/
def W (d : ℕ) (q x : ℝ) := max (Real.sqrt d)⁻¹ (q - |x|)

variable {d : ℕ} {b c q t : ℝ}

/-- The weight is positive in positive dimension. -/
theorem W_pos (hd : 0 < d) (q x : ℝ) : 0 < W d q x :=
  lt_of_lt_of_le (by positivity : 0 < (Real.sqrt d)⁻¹) (le_max_left _ _)

/-- Continuity in the observation for a fixed estimate. -/
theorem continuous_W (d : ℕ) (q : ℝ) : Continuous (W d q) := by
  unfold W
  fun_prop

private lemma integrable_mul_f (b c : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x => f b c x * g x) := by
  have hs : Function.support (fun x => f b c x * g x) ⊆ Ioc (-R b c) (R b c) := by
    refine Subset.trans ?_ (support_comp_ℓ b c (g := id) rfl)
    intro x hx
    change ℓ b c x ≠ 0
    intro he
    exact hx (by simp [f, he])
  exact (integrableOn_iff_integrable_of_support_subset hs).mp
    (((continuous_ℓ b c).div_const (b*c)).mul hg).integrableOn_Ioc

/-- Integrability of the inverse square cost for every positive dimension. -/
theorem integrable_inv_sq (hd : 0 < d) (b c q : ℝ) :
    Integrable (fun x => f b c x * (W d q x)⁻¹ ^ 2) :=
  integrable_mul_f b c (((continuous_W d q).inv₀ fun x => (W_pos hd q x).ne').pow 2)

private lemma split_phi (hd : 0 < d) (b c q x : ℝ) :
    f b c x * phi (ℓ b c x ^ 2 / W d q x ^ 2) =
      f b c x * (ℓ b c x ^ 2 / W d q x ^ 2 - 1 + Real.log (W d q x ^ 2)) -
        f b c x * Real.log (ℓ b c x ^ 2) := by
  by_cases hx : ℓ b c x = 0
  · simp [f, hx]
  rw [phi, Real.log_div (pow_ne_zero _ hx) (pow_ne_zero _ (W_pos hd q x).ne')]
  ring

/-- Integrability of the weighted logarithmic loss for positive widths and dimension. -/
theorem integrable_phi (hd : 0 < d) (hb : 0 < b) (hc : 0 < c) (q : ℝ) :
    Integrable (fun x => f b c x * phi (ℓ b c x ^ 2 / W d q x ^ 2)) := by
  simp_rw [split_phi hd]
  have hw := (continuous_W d q).pow 2
  have hn (x : ℝ) := pow_ne_zero 2 (W_pos hd q x).ne'
  exact (integrable_mul_f b c ((((continuous_ℓ b c).pow 2).div hw hn).sub
    continuous_const |>.add (hw.log hn))).sub (integrable_trapezoid hb hc).2.2

/-- A positive denominator suffices after multiplication by the nonnegative length. -/
private lemma phi_quad {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * phi (x^2/y^2) ≤ (x-y)^2 * ((x+2*y)/y^2) := by
  rcases hx.eq_or_lt with hz|hp
  · subst x; rw [zero_mul]; positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hy hp)
  rw [Real.log_div hy.ne' hp.ne'] at h
  rw [phi, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  have e : x * (x^2/y^2 - 1 - (2 * Real.log x - 2 * Real.log y)) =
      (x-y)^2 * ((x+2*y)/y^2) +
        2*x * (Real.log y - Real.log x - (y/x - 1)) := by field_simp; ring
  rw [e]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))

/-- Within twice the floor plus error, use only the floor in the denominator. -/
private lemma near {x y z : ℝ} (ht : 0 < t) (hz : t ≤ z) (hx : 0 ≤ x)
    (hx' : x ≤ 2*z) (hy : t ≤ y) (hy' : y ≤ 3*z) :
    x * y⁻¹ ^ 2 ≤ 80 * (z / t^2) ∧
    x * phi (x^2/y^2) ≤ 80 * (z^3 / t^2) := by
  have hy0 := ht.trans_le hy
  have hp := ht.trans_le hz
  constructor
  · rw [inv_pow, ← div_eq_mul_inv, ← mul_div_assoc]
    gcongr
    linarith
  have h : (x-y)^2 ≤ 10*z^2 := by
    have h1 : |x-y| ≤ 3*z := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    nlinarith
  refine (phi_quad hx hy0).trans ?_
  calc
    _ ≤ 10*z^2 * ((8*z)/t^2) := by gcongr; linarith
    _ = _ := by ring

/-- Beyond the endpoint band, only the plateau incurs the half-difference penalty. -/
private lemma far {x y u e h : ℝ} (ht : 0 < t)
    (hu : 2*(t+|e|) < u) (hx : 0 ≤ x) (hx' : x ≤ u)
    (hmin : x = u ∨ (1/2 ≤ x ∧ u-x ≤ |h|)) (hy : y = u+e) :
    x * y⁻¹ ^ 2 ≤ 80 * (1/(t+u)) ∧
    x * phi (x^2/y^2) ≤ 80 * (e^2/(t+u) + h^2) := by
  have hu' : 0 < u := by linarith [abs_nonneg e]
  have hp : 0 < y := by linarith [neg_le_abs e]
  have h₁ : x+2*y ≤ 4*u := by linarith [le_abs_self e]
  have h₂ : u ≤ 2*y := by linarith [neg_le_abs e]
  let F := (x+2*y)/y^2
  have hf : 0 ≤ F := by unfold F; positivity
  have h3 : F ≤ 32/(t+u) := by
    unfold F
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hu₂ : t+u ≤ 2*u := by linarith [abs_nonneg e]
    linarith only [mul_le_mul h₁ hu₂ (by positivity) (by positivity),
      pow_le_pow_left₀ hu'.le h₂ 2]
  constructor
  · rw [inv_pow, ← div_eq_mul_inv, ← mul_div_assoc]
    exact le_trans (b := F) (by unfold F; gcongr; linarith) (h3.trans (by gcongr; norm_num))
  have h4 : (u-x)^2 * F ≤ 32*h^2 := by
    rcases hmin with hh|⟨hh,hd⟩
    · rw [hh, sub_self]; simp; positivity
    have h5 : F ≤ 32 := by
      unfold F
      rw [div_le_iff₀ (by positivity)]
      linarith only [h₁, pow_le_pow_left₀ hu'.le h₂ 2,
        mul_le_mul_of_nonneg_right (hh.trans hx') hu'.le]
    have h6 := pow_le_pow_left₀ (sub_nonneg.mpr hx') hd 2
    rw [sq_abs] at h6
    rw [mul_comm 32]
    exact mul_le_mul h6 h5 hf (sq_nonneg _)
  refine (phi_quad hx hp).trans ?_
  have hh : (x-y)^2 ≤ 2*e^2+2*(u-x)^2 := by
    rw [hy]
    linarith only [sq_nonneg (e-(u-x))]
  change (x-y)^2 * F ≤ _
  have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg e)
  rw [show e^2*(32/(t+u)) = 32*(e^2/(t+u)) by ring] at h5
  linarith only [mul_le_mul_of_nonneg_right hh hf, h4, h5,
    show 0 ≤ e^2/(t+u) by positivity, sq_nonneg h]

/-- Reciprocal and constant terms, with an additional cost on the endpoint band. -/
private def env (t z A B K u : ℝ) :=
  80 * (A/(t+u) + B + (Icc (0:ℝ) (2*z)).indicator (fun _ => K) u)

/-- For widths at least one half, majorize both costs in the distance to the endpoint. -/
private lemma pointwise (ht : 0 < t) (hb : 1/2 ≤ b) (hc : 1/2 ≤ c)
    (q x : ℝ) (hx : |x| ≤ R b c) :
    let u := R b c - |x|
    let y := max t (q - |x|)
    let e := q - R b c
    let z := t + |e|
    ℓ b c x * y⁻¹ ^ 2 ≤ env t z 1 0 (z / t^2) u ∧
    ℓ b c x * phi (ℓ b c x ^ 2 / y^2) ≤ env t z (e^2) (H b c ^ 2) (z^3 / t^2) u := by
  intro u y e z
  have hu : 0 ≤ u := sub_nonneg.mpr hx
  have hx0 : 0 ≤ ℓ b c x := posPart_nonneg _
  have hx1 : ℓ b c x ≤ u := by
    unfold ℓ
    exact max_le (sub_le_sub_left (le_max_left _ _) _) hu
  have he : q - |x| = u+e := by unfold u e; ring
  have hz : t ≤ z := le_add_of_nonneg_right (abs_nonneg _)
  by_cases h : u ≤ 2*z
  · have hw : y ≤ 3*z := by
      unfold y
      rw [he]
      have he' : e ≤ z := (le_abs_self e).trans (le_add_of_nonneg_left ht.le)
      apply max_le <;> linarith
    obtain ⟨h1, h2⟩ := near ht hz hx0 (hx1.trans h) (le_max_left _ _) hw
    simp only [env, indicator_of_mem (show u ∈ Icc (0:ℝ) (2*z) from ⟨hu,h⟩)]
    exact ⟨h1.trans (by gcongr; exact le_add_of_nonneg_left (by positivity)),
      h2.trans (by gcongr; exact le_add_of_nonneg_left (by positivity))⟩
  have hfar : 2*(t+|e|) < u := not_le.mp h
  have hw : y = u+e := by
    unfold y
    rw [he, max_eq_right (by linarith [neg_le_abs e,abs_nonneg e])]
  simp only [env, indicator_of_notMem (show u ∉ Icc (0:ℝ) (2*z) from fun hs => h hs.2),
    add_zero]
  refine far ht hfar hx0 hx1 ?_ hw
  rcases le_total |H b c| |x| with hr|hr
  · exact Or.inl (ℓ_ramp hr hx)
  rw [ℓ_plateau (by linarith : 0 < b) (by linarith : 0 < c) hr]
  exact Or.inr ⟨le_min hb hc, by unfold u; linarith [R_sub_abs_H b c, abs_nonneg x]⟩

private def τ (d : ℕ) : ℝ := (Real.sqrt d)⁻¹

private lemma tau_pos (hd : 3 ≤ d) : 0 < τ d := by
  have : 0 < d := by omega
  unfold τ
  positivity

private lemma tau_sq (d : ℕ) : τ d ^ 2 = (d:ℝ)⁻¹ := by
  rw [τ, inv_pow, Real.sq_sqrt (by positivity)]

private lemma tau_le_one (hd : 3 ≤ d) : τ d ≤ 1 := by
  have h : (3:ℝ) ≤ d := by exact_mod_cast hd
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))

private lemma log_large (hd : 3 ≤ d) : 1 ≤ Real.log d := by
  have h : (3:ℝ) ≤ d := by exact_mod_cast hd
  exact (Real.le_log_iff_exp_le (by linarith : 0 < (d:ℝ))).mpr
    (Real.exp_one_lt_three.le.trans h)

private lemma inv_integral (hd : 3 ≤ d) {D : ℝ} (hD : D ∈ Icc (0:ℝ) 2) :
    (∫ u in Ioc (0:ℝ) D, (τ d + u)⁻¹) ≤ 3 * Real.log d := by
  have ht := tau_pos hd
  have ht' := tau_le_one hd
  have hn : (0:ℝ) ∉ uIcc (τ d + 0) (τ d + D) := by
    rw [uIcc_of_le (by linarith [hD.1])]
    intro hx
    linarith [hx.1]
  rw [← intervalIntegral.integral_of_le hD.1,
    intervalIntegral.integral_comp_add_left (fun u => u⁻¹) (τ d), integral_inv hn, add_zero]
  have hp := Real.log_le_sub_one_of_pos (show 0 < τ d + D by linarith [hD.1])
  rw [Real.log_div (by linarith [hD.1]) ht.ne', τ, Real.log_inv, Real.log_sqrt (by positivity)]
  unfold τ at hp ht'
  linarith [hD.2, log_large hd]

private lemma env_integral (hd : 3 ≤ d) {D : ℝ} (hD : D ∈ Icc (0:ℝ) 2)
    {z A B K : ℝ} (hz : 0 ≤ z) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    IntegrableOn (env (τ d) z A B K) (Ioc (0:ℝ) D) ∧
    (∫ u in Ioc (0:ℝ) D, env (τ d) z A B K u) ≤
      240 * (A * Real.log d + B + z*K) := by
  let I := Ioc (0:ℝ) D
  let J := Icc (0:ℝ) (2*z)
  have ht := tau_pos hd
  have hi : IntegrableOn (fun u => (τ d+u)⁻¹) I := by
    refine (ContinuousOn.integrableOn_compact (f := fun u => (τ d+u)⁻¹)
      isCompact_Icc ?_).mono_set Ioc_subset_Icc_self
    exact (continuousOn_const.add continuousOn_id).inv₀
      (fun u hu => by change τ d + u ≠ 0; linarith [hu.1])
  have hj : MeasurableSet J := measurableSet_Icc
  have hr : IntegrableOn (fun _ => B) I := integrable_const _
  have hc : IntegrableOn (fun _ => K) I := integrable_const _
  have he : env (τ d) z A B K = fun u => 80 * (A*(τ d+u)⁻¹ + B +
      J.indicator (fun _ => K) u) := by
    funext u
    rw [env, div_eq_mul_inv]
  rw [he]
  have hf := (hi.const_mul A).fun_add hr
  refine ⟨(hf.fun_add (hc.indicator hj)).const_mul _, ?_⟩
  rw [integral_const_mul 80, integral_add hf (hc.indicator hj),
    integral_add (hi.const_mul _) hr, integral_const_mul,
    setIntegral_const, Real.volume_real_Ioc_of_le hD.1, smul_eq_mul, sub_zero,
    setIntegral_indicator hj, setIntegral_const, smul_eq_mul]
  have hs : volume.real (I ∩ J) ≤ 2*z := by
    refine (measureReal_mono inter_subset_right measure_Icc_lt_top.ne).trans ?_
    rw [Real.volume_real_Icc_of_le (by positivity), sub_zero]
  linarith only [mul_le_mul_of_nonneg_right hs hK, mul_nonneg hz hK, hB,
    mul_le_mul_of_nonneg_right hD.2 hB, mul_le_mul_of_nonneg_left (inv_integral hd hD) hA]

/-- Integrate an even cost against the central trapezoid using a bound in endpoint distance. -/
private lemma density_bound (hd : 3 ≤ d) (hb : b ∈ Icc (7/8:ℝ) (9/8))
    (hc : c ∈ Icc (7/8:ℝ) (9/8)) {z A B K : ℝ} (hz : 0 ≤ z) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (G : ℝ → ℝ) (hG : ∀ x, G |x| = G x)
    (hi : Integrable (fun x => f b c x * G x))
    (hle : ∀ x, |x| ≤ R b c → ℓ b c x * G x ≤ env (τ d) z A B K (R b c - |x|)) :
    (∫ x, f b c x * G x) ≤ 960 * (A * Real.log d + B + z*K) := by
  let D := R b c
  let F := fun x => f b c x * G x
  have hD : D ∈ Icc (0:ℝ) 2 := by
    unfold D R
    constructor <;> linarith [hb.1, hb.2, hc.1, hc.2]
  have hbc : 1/2 ≤ b*c := by
    linarith [mul_le_mul hb.1 hc.1 (by norm_num) (by linarith [hb.1])]
  have hp : 0 < b*c := by linarith
  have he (x : ℝ) : f b c x * G x = (Icc (0:ℝ) D).indicator F |x| := by
    by_cases hx : |x| ≤ D
    · rw [indicator_of_mem (show |x| ∈ Icc (0:ℝ) D from ⟨abs_nonneg _, hx⟩)]
      simp only [F, f, ℓ, abs_abs, hG]
    have hz' : ℓ b c x = 0 :=
      posPart_eq_zero.mpr (sub_nonpos.mpr ((not_le.mp hx).le.trans (le_max_left _ _)))
    rw [indicator_of_notMem (show |x| ∉ Icc (0:ℝ) D from fun h => hx h.2), f, hz', zero_div, zero_mul]
  have hI : Ioi (0:ℝ) ∩ Icc (0:ℝ) D = Ioc (0:ℝ) D := by
    ext x
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h.1.le,h.2⟩⟩
  simp_rw [he]
  rw [integral_comp_abs (f := (Icc (0:ℝ) D).indicator F),
    setIntegral_indicator measurableSet_Icc, hI]
  have hs : (∫ x in Ioc (0:ℝ) D, F x) = ∫ u in Ioc (0:ℝ) D, F (D-u) := by
    rw [← intervalIntegral.integral_of_le hD.1, ← intervalIntegral.integral_of_le hD.1,
      intervalIntegral.integral_comp_sub_left F D, sub_self, sub_zero]
  rw [hs]
  obtain ⟨hj, hm⟩ := env_integral hd hD hz hA hB hK
  have hf : IntegrableOn (fun u => F (D-u)) (Ioc (0:ℝ) D) := by
    simpa only [sub_self, sub_zero] using
      ((hi.intervalIntegrable (a := D) (b := 0)).comp_sub_left D).1
  have hl : (∫ u in Ioc (0:ℝ) D, F (D-u)) ≤
      ∫ u in Ioc (0:ℝ) D, env (τ d) z A B K u / (b*c) := by
    apply setIntegral_mono_on hf (hj.div_const _) measurableSet_Ioc
    intro u hu
    have hy : |D-u| = D-u := abs_of_nonneg (sub_nonneg.mpr hu.2)
    have hh := hle (D-u) (by rw [hy]; exact sub_le_self _ hu.1.le)
    rw [hy, show R b c - (D-u) = u from sub_sub_cancel _ _] at hh
    unfold F f
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hh hp.le
  rw [integral_div] at hl
  have hlog : 0 ≤ Real.log d := by linarith [log_large hd]
  have hn : 0 ≤ A * Real.log d + B + z*K := by positivity
  refine (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hp]
  linarith only [hm, mul_le_mul_of_nonneg_left hbc hn]

private lemma dim_tau_sq (hd : 3 ≤ d) : (d:ℝ) * τ d ^ 2 = 1 := by
  have h : 0 < d := by omega
  rw [tau_sq, mul_inv_cancel₀ (by positivity)]

/-- In dimension at least three, for central widths and any estimate,
the reciprocal cost needs only the radius error. -/
theorem inv_sq_central (hd : 3 ≤ d) (hb : b ∈ Icc (7/8:ℝ) (9/8))
    (hc : c ∈ Icc (7/8:ℝ) (9/8)) (q : ℝ) :
    (∫ x, f b c x * (W d q x)⁻¹ ^ 2) ≤
      4096 * (Real.log d + d * |R b c - q|^2) := by
  let z := τ d + |q - R b c|
  have ht := tau_pos hd
  have hz : 0 ≤ z := by unfold z; positivity
  have h := density_bound hd hb hc hz (show (0:ℝ) ≤ 1 by norm_num) le_rfl
    (show 0 ≤ z / τ d ^ 2 by positivity) (fun x => (W d q x)⁻¹ ^ 2)
    (by intro x; simp [W]) (integrable_inv_sq (by omega) b c q)
    (fun x hx => (pointwise ht (by linarith [hb.1] : 1/2 ≤ b)
      (by linarith [hc.1] : 1/2 ≤ c) q x hx).1)
  refine h.trans ?_
  have hz2 : z^2 ≤ 2 * (τ d ^ 2 + |q - R b c|^2) := by
    unfold z
    linarith only [sq_nonneg (τ d - |q - R b c|)]
  rw [abs_sub_comm (R b c) q, tau_sq, div_inv_eq_mul]
  linarith only [dim_tau_sq hd, log_large hd, mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)
    (sq_nonneg |q - R b c|), mul_le_mul_of_nonneg_left hz2 (Nat.cast_nonneg d)]

private lemma fourth_add (x y : ℝ) : (x+y)^4 ≤ 8 * (x^4 + y^4) := by
  have h : (x+y)^2 ≤ 2*(x^2 + y^2) := by linarith only [sq_nonneg (x-y)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) h 2, sq_nonneg (x^2-y^2)]

/-- In dimension at least three, for central widths and any estimate, the loss involves
second and fourth powers of the radius error and only squares of the width deviations. -/
theorem phi_central (hd : 3 ≤ d) (hb : b ∈ Icc (7/8:ℝ) (9/8))
    (hc : c ∈ Icc (7/8:ℝ) (9/8)) (q : ℝ) :
    (d:ℝ) * (∫ x, f b c x * phi (ℓ b c x ^ 2 / W d q x ^ 2)) ≤
      8192 * (1 + d * Real.log d * |R b c - q|^2 + (d:ℝ)^2 * |R b c - q|^4 +
        d * ((b-1)^2 + (c-1)^2)) := by
  let z := τ d + |q - R b c|
  have ht := tau_pos hd
  have hz : 0 ≤ z := by unfold z; positivity
  have h := density_bound hd hb hc hz (sq_nonneg (q - R b c)) (sq_nonneg (H b c))
    (show 0 ≤ z^3 / τ d ^ 2 by positivity) (fun x => phi (ℓ b c x ^ 2 / W d q x ^ 2))
    (by intro x; simp [ℓ, W])
    (integrable_phi (by omega) (by linarith [hb.1]) (by linarith [hc.1]) q)
    (fun x hx => (pointwise ht (by linarith [hb.1] : 1/2 ≤ b)
      (by linarith [hc.1] : 1/2 ≤ c) q x hx).2)
  have hd' : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  refine (mul_le_mul_of_nonneg_left h hd').trans ?_
  have hz4 : z^4 ≤ 8 * (τ d ^ 4 + |q - R b c|^4) := fourth_add _ _
  have ht4 := congrArg (fun x : ℝ => x^2) (dim_tau_sq hd)
  have hh : H b c ^ 2 ≤ (b-1)^2 + (c-1)^2 := by
    unfold H
    linarith only [sq_nonneg (b+c-2), sq_nonneg (b-1), sq_nonneg (c-1)]
  have hlog : 0 ≤ Real.log d := by linarith [log_large hd]
  rw [abs_sub_comm (R b c) q, sq_abs, tau_sq, div_inv_eq_mul]
  linarith only [ht4, mul_le_mul_of_nonneg_left hz4 (sq_nonneg (d:ℝ)),
    mul_le_mul_of_nonneg_left hh hd', show 0 ≤ d * ((b-1)^2 + (c-1)^2) by positivity,
    show 0 ≤ (d:ℝ)^2 * |q - R b c|^4 by positivity,
    show 0 ≤ d * Real.log d * (q - R b c)^2 by positivity]

private lemma inv_sq_le_dim (hd : 3 ≤ d) (q x : ℝ) : (W d q x)⁻¹ ^ 2 ≤ (d:ℝ) := by
  calc
    _ ≤ (τ d)⁻¹ ^ 2 := by
      have h := one_div_le_one_div_of_le (tau_pos hd) (show τ d ≤ W d q x from le_max_left _ _)
      simp only [one_div] at h
      exact pow_le_pow_left₀ (inv_nonneg.mpr (W_pos (by omega : 0 < d) q x).le) h _
    _ = _ := by rw [inv_pow, tau_sq, inv_inv]

private lemma inv_sq_crude (hd : 3 ≤ d) (hb : 0 < b) (hc : 0 < c) (q : ℝ) :
    (∫ x, f b c x * (W d q x)⁻¹ ^ 2) ≤ (d:ℝ) := by
  calc
    _ ≤ ∫ x, f b c x * (d:ℝ) := integral_mono (integrable_inv_sq (by omega) b c q)
      ((integrable_trapezoid hb hc).1.mul_const _) fun x =>
        mul_le_mul_of_nonneg_left (inv_sq_le_dim hd q x) (f_nonneg hb hc x)
    _ = _ := by rw [integral_mul_const, (trapezoid hb hc).1, one_mul]

/-- For arbitrary positive widths, integrate the log of the true length exactly. -/
private lemma phi_crude (hd : 3 ≤ d) (hb : 0 < b) (hc : 0 < c) (hq : q ≤ 9/8) :
    (∫ x, f b c x * phi (ℓ b c x ^ 2 / W d q x ^ 2)) ≤
      d * b^2 + 2 + 2 * (|Real.log b| + |Real.log c|) := by
  obtain ⟨hi, _, hj⟩ := integrable_trapezoid hb hc
  have hmin : -Real.log (min b c) ≤ |Real.log b| + |Real.log c| := by
    rcases le_total b c with h|h
    · rw [min_eq_left h]
      exact (neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _))
    rw [min_eq_right h]
    exact (neg_le_abs _).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hr : min b c / max b c ≤ 1 :=
    (div_le_one (hb.trans_le (le_max_left _ _))).mpr min_le_max
  calc
    _ ≤ ∫ x, (f b c x * (d * b^2 + 1) - f b c x * Real.log (ℓ b c x ^ 2)) := by
      refine integral_mono (integrable_phi (by omega) hb hc q) ((hi.mul_const _).sub hj) ?_
      intro x
      dsimp only
      rw [split_phi (by omega : 0 < d)]
      gcongr 1
      apply mul_le_mul_of_nonneg_left _ (f_nonneg hb hc x)
      have hx : ℓ b c x ≤ b := by
        unfold ℓ
        apply max_le _ hb.le
        exact (sub_le_sub_left (le_max_right _ _) _).trans
          ((R_sub_abs_H b c).trans_le (min_le_left _ _))
      have hw : W d q x ≤ 9/8 := max_le (by linarith [tau_le_one hd] : τ d ≤ 9/8)
        ((sub_le_self _ (abs_nonneg _)).trans hq)
      have hp := W_pos (by omega : 0 < d) q x
      have hl := Real.log_le_sub_one_of_pos (sq_pos_of_pos hp)
      have hs : ℓ b c x ^ 2 / W d q x ^ 2 ≤ d * b^2 := by
        rw [div_eq_mul_inv, ← inv_pow, mul_comm]
        exact mul_le_mul (inv_sq_le_dim hd q x)
          (pow_le_pow_left₀ (posPart_nonneg _) hx 2) (sq_nonneg _) (Nat.cast_nonneg _)
      linarith [pow_le_pow_left₀ hp.le hw 2]
    _ ≤ _ := by
      rw [integral_sub (hi.mul_const _) hj, integral_mul_const, (trapezoid hb hc).1,
        (trapezoid hb hc).2.2]
      linarith only [hmin, hr]

private lemma central (h : ¬(1/8 < |b-1| ∨ 1/8 < |c-1|)) :
    b ∈ Icc (7/8:ℝ) (9/8) ∧ c ∈ Icc (7/8:ℝ) (9/8) := by
  rw [not_or, not_lt, not_lt, abs_le, abs_le] at h
  constructor <;> constructor <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]

private lemma outside_sq (h : 1/8 < |b-1| ∨ 1/8 < |c-1|) :
    1 ≤ 64 * ((b-1)^2 + (c-1)^2) := by
  rcases h with h|h
  · have hh := pow_le_pow_left₀ (by norm_num) h.le 2
    rw [sq_abs] at hh
    linarith [sq_nonneg (c-1)]
  have hh := pow_le_pow_left₀ (by norm_num) h.le 2
  rw [sq_abs] at hh
  linarith [sq_nonneg (b-1)]

/-- For positive widths in dimension at least three, the inverse square bound
holds uniformly in the estimate. -/
theorem inv_sq_le (hd : 3 ≤ d) (hb : 0 < b) (hc : 0 < c) (q : ℝ) :
    (∫ x, f b c x * (W d q x)⁻¹ ^ 2) ≤
      65536 * (Real.log d + d * |R b c - q|^2 + d * ((b-1)^2 + (c-1)^2)) := by
  have hl : 0 ≤ Real.log d := by linarith [log_large hd]
  have hn : 0 ≤ Real.log d + d * |R b c - q|^2 := by positivity
  have hw : 0 ≤ d * ((b-1)^2 + (c-1)^2) := by positivity
  by_cases ho : 1/8 < |b-1| ∨ 1/8 < |c-1|
  · linarith only [hn, hw, inv_sq_crude hd hb hc q,
      mul_le_mul_of_nonneg_left (outside_sq ho) (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  obtain ⟨hb', hc'⟩ := central ho
  linarith only [hn, hw, inv_sq_central hd hb' hc' q]

/-- In dimension at least three, for positive widths and an estimate at most nine eighths,
the absolute logarithms are charged only if a width differs from one by more than one eighth. -/
theorem phi_le (hd : 3 ≤ d) (hb : 0 < b) (hc : 0 < c) (hq : q ≤ 9/8) :
    (d:ℝ) * (∫ x, f b c x * phi (ℓ b c x ^ 2 / W d q x ^ 2)) ≤
      65536 * (1 + d * Real.log d * |R b c - q|^2 + (d:ℝ)^2 * |R b c - q|^4 +
        d * ((b-1)^2 + (c-1)^2) + (d:ℝ)^2 * ((b-1)^4 + (c-1)^4) +
        d * (|Real.log b| + |Real.log c|) *
          (if 1/8 < |b-1| ∨ 1/8 < |c-1| then 1 else 0)) := by
  have hl : 0 ≤ Real.log d := by linarith [log_large hd]
  have hn : 0 ≤ 1 + d * Real.log d * |R b c - q|^2 + (d:ℝ)^2 * |R b c - q|^4 +
      d * ((b-1)^2 + (c-1)^2) := by positivity
  have hw : 0 ≤ (d:ℝ)^2 * ((b-1)^4 + (c-1)^4) := by positivity
  by_cases ho : 1/8 < |b-1| ∨ 1/8 < |c-1|
  · rw [ite_eq_left ho, mul_one]
    have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
    have hd2 : (d:ℝ) ≤ (d:ℝ)^2 := by nlinarith
    have hb2 : b^2 ≤ 3 + (b-1)^4 := by
      linarith only [sq_nonneg ((b-1)^2 - 1), sq_nonneg (b-2)]
    have h4 : 1 ≤ 8192 * ((b-1)^4 + (c-1)^4) := by
      linarith only [pow_le_pow_left₀ zero_le_one (outside_sq ho) 2,
        sq_nonneg ((b-1)^2 - (c-1)^2)]
    have hd0 : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
    linarith only [hn, hw, hd2, mul_le_mul_of_nonneg_left (phi_crude hd hb hc hq) hd0,
      mul_le_mul_of_nonneg_left hb2 (sq_nonneg (d:ℝ)),
      mul_le_mul_of_nonneg_left h4 (sq_nonneg (d:ℝ)),
      show 0 ≤ (d:ℝ)^2 * (c-1)^4 by positivity,
      show 0 ≤ d * (|Real.log b| + |Real.log c|) by positivity]
  rw [ite_eq_right ho, mul_zero, add_zero]
  obtain ⟨hb', hc'⟩ := central ho
  linarith only [hn, hw, phi_central hd hb' hc' q]

end BlockMax.RampCost
