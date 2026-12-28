-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.PivotGain

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Real
namespace BlockMax.PivotGain
open Scalar FixedRate

def band (u : ℝ) := Icc (3 / 4 : ℝ) (1-2*u)
def ramp (u : ℝ) := (band u).indicator (fun x => (1-x)⁻¹)

lemma ramp_nn (u x : ℝ) (hu : 0 < u) : 0 ≤ ramp u x := by
  apply indicator_nonneg
  intro y hy
  exact inv_nonneg.mpr (by linarith [show y ≤ 1-2*u from hy.2])

lemma ramp_int {u : ℝ} (hu : 0 < u) : Integrable (ramp u) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Icc
  refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
  exact (continuous_const.sub continuous_id).continuousOn.inv₀ fun x hx =>
    (show 0 < 1-x by linarith [show x ≤ 1-2*u from hx.2]).ne'

lemma ramp_mass {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/8) :
    (∫ x, ramp u x) = log ((1:ℝ) / (8*u)) := by
  rw [ramp,band,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => t⁻¹) 1,
    show (1:ℝ)-(1-2*u) = 2*u by ring,show (1:ℝ)-3/4 = 1/4 by norm_num,
    integral_inv (by
      rw [uIcc_of_le (by linarith : 2*u ≤ 1/4)]
      exact fun h => (by positivity : 0 < 2*u).not_ge h.1)]
  congr 1
  field_simp
  norm_num

lemma eventually_ramp {J : ℝ} (hJ : 1 ≤ J) : ∀ᶠ d : ℕ in atTop,
    0 < J * step d ∧ J * step d ≤ 1/8 ∧
      log d / 4 ≤ ∫ x, ramp (J * step d) x := by
  have hpos : 0 < J := by linarith
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hr : Tendsto rate atTop atTop := hn.atTop_mul_atTop₀ (tendsto_log_atTop.comp hn)
  have ht : Tendsto step atTop (nhds 0) := (tendsto_sqrt_atTop.comp hr).inv_tendsto_atTop
  have hu : Tendsto (fun d => J * step d) atTop (nhds 0) := by simpa using ht.const_mul J
  filter_upwards [eventually_rate,hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8)),
    (tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop (max 1 (4*log (8*J))))]
      with d hd hsmall hlog
  have hx : 0 < (d:ℝ) := Nat.cast_pos.mpr (by have := hd.1; omega)
  have hs := mul_pos hpos hd.2.2.1
  change J * step d < 1/8 at hsmall
  change max 1 (4*log (8*J)) ≤ log d at hlog
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hlog
  have hle : (d:ℝ) ≤ rate d := le_mul_of_one_le_right hx.le h₁
  have hst := hd.2.2.1
  refine ⟨hs,hsmall.le,?_⟩
  rw [ramp_mass hs hsmall.le,one_div,log_inv,← mul_assoc,log_mul (by positivity) hst.ne',
    step,log_inv,log_sqrt hd.2.1.le]
  linarith only [log_le_log hx hle,h₂]

lemma ramp_geom {u b c x : ℝ} (hu : u ≤ 1/8) (hb : |b-1| ≤ u)
    (hc : |c-1| ≤ u) (hx : x ∈ band u) :
    ℓ b c x = (b+c)/2-x ∧ (1-x)/2 ≤ ℓ b c x ∧ ℓ b c x ≤ 2*(1-x) ∧
      (1-x)/8 ≤ f b c x := by
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
  have hx0 : 0 ≤ x := by linarith
  have hH : |H b c| ≤ |x| := by
    rw [abs_of_nonneg hx0,H,abs_le]; constructor <;> linarith
  have hR : |x| ≤ R b c := by rw [abs_of_nonneg hx0,R]; linarith
  have he : ℓ b c x = (b+c)/2-x := by rw [ℓ_ramp hH hR,abs_of_nonneg hx0]; rfl
  refine ⟨he,by linarith,by linarith,?_⟩
  have hp : 0 < b := by linarith
  have hq : 0 < c := by linarith
  have hbc : b*c ≤ 2*2 := mul_le_mul (by linarith) (by linarith) hq.le (by norm_num)
  rw [f,le_div_iff₀ (mul_pos hp hq)]
  linarith only [he,hx₂,hb₁,hc₁,mul_le_mul_of_nonneg_left hbc
    (show 0 ≤ 1-x by linarith)]


private lemma separated {a y z : ℝ} (ha : 0 < a)
    (hy : a/2 ≤ y) (hy' : y ≤ 2*a) (hz : a/2 ≤ z) (hz' : z ≤ 2*a) (q : ℝ) :
    (y-z)^2 ≤ 32 * a^2 * (risk y q + risk z q) := by
  have hh : (y-z)^2 ≤ 4*a^2 := by
    have h : |y-z| ≤ 2*a := abs_le.mpr ⟨by linarith,by linarith⟩
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h₂
    linarith only [h₂]
  have hn := risk_nn y q
  have hm := risk_nn z q
  by_cases hlo : 1/4 ≤ risk y q + risk z q
  · linarith only [hh,mul_le_mul_of_nonneg_left hlo (sq_nonneg a),sq_nonneg a]
  have hv : risk y q < 1/4 := by linarith
  have hw : risk z q < 1/4 := by linarith
  have hu (x : ℝ) (h : risk x q < 1/4) : risk x q = (x/q-1)^2 := by
    unfold risk at *
    exact min_eq_right ((lt_of_not_ge (fun h' => h.not_ge (le_min (by norm_num) h'))).le.trans
      (by norm_num))
  rw [hu y hv,hu z hw]
  rw [hu y hv] at hv
  have hq : 1/2 < y/q := by nlinarith [sq_nonneg (y/q-1/2)]
  have hp : 0 < q := by
    by_contra! h
    exact (show 0 < y/q by linarith).not_ge (div_nonpos_of_nonneg_of_nonpos (by linarith) h)
  have hq' : q ≤ 4*a := by linarith [(lt_div_iff₀ hp).mp hq]
  have he : (y-z)^2 = q^2 * (y/q - z/q)^2 := by field_simp
  rw [he]
  calc
    _ ≤ (4*a)^2 * (2*((y/q-1)^2 + (z/q-1)^2)) := by
      refine mul_le_mul (pow_le_pow_left₀ hp.le hq' 2) ?_ (sq_nonneg _) (sq_nonneg _)
      linarith only [sq_nonneg (y/q+z/q-2)]
    _ = _ := by ring

/-- The free observed coordinate supplies a reciprocal ramp, while the
other coordinates enter only through the smaller of their two densities. -/
lemma ramp_testing {u b c r r' t z v v' x : ℝ} (hu : 0 < u) (hu' : u ≤ 1/8)
    (hb : |b-1| ≤ u) (hc : |c-1| ≤ u) (hr : |r-1| ≤ u) (hr' : |r'-1| ≤ u)
    (ht : |t-1| ≤ u) (hz' : |z-1| ≤ u) (hv : 0 ≤ v) (hv' : 0 ≤ v') (q : ℝ) :
    (b-c)^2 / 1024 * min (ramp u x * v) (ramp u x * v') ≤
      (f r t x * v) * risk (ℓ b z x) q + (f r' t x * v') * risk (ℓ c z x) q := by
  by_cases hx : x ∈ band u
  · have ha : 0 < 1-x := by linarith [show x ≤ 1-2*u from hx.2]
    obtain ⟨hy,hy₁,hy₂,_⟩ := ramp_geom hu' hb hz' hx
    obtain ⟨hz,hz₁,hz₂,_⟩ := ramp_geom hu' hc hz' hx
    have he := separated ha hy₁ hy₂ hz₁ hz₂ q
    have hx' : ℓ b z x - ℓ c z x = (b-c)/2 := by rw [hy,hz]; ring
    rw [hx'] at he
    have hr₁ := (ramp_geom hu' hr ht hx).2.2.2
    have hr₂ := (ramp_geom hu' hr' ht hx).2.2.2
    have hl : (b-c)^2 / 1024 * (1-x)⁻¹ ≤
        (1-x)/8 * (risk (ℓ b z x) q + risk (ℓ c z x) q) := by
      rw [← div_eq_mul_inv,div_le_iff₀ ha]
      linarith only [he]
    have hs := mul_le_mul_of_nonneg_right hl (le_min hv hv')
    rw [ramp,indicator_of_mem hx,← mul_min_of_nonneg _ _ (inv_nonneg.mpr ha.le),← mul_assoc]
    refine hs.trans ?_
    rw [mul_add,add_mul,mul_right_comm _ _ (min v v'),mul_right_comm _ _ (min v v')]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul hr₁ (min_le_left _ _) (le_min hv hv')
        (by linarith)) (risk_nn _ _))
      (mul_le_mul_of_nonneg_right (mul_le_mul hr₂ (min_le_right _ _) (le_min hv hv')
        (by linarith)) (risk_nn _ _))
  · simp only [ramp,indicator_of_notMem hx,zero_mul,min_self,mul_zero]
    have h₁ : 0 < r := by linarith [(abs_le.mp hr).1]
    have h₂ : 0 < r' := by linarith [(abs_le.mp hr').1]
    have h₃ : 0 < t := by linarith [(abs_le.mp ht).1]
    exact add_nonneg (mul_nonneg (mul_nonneg (f_nonneg h₁ h₃ x) hv) (risk_nn _ _))
      (mul_nonneg (mul_nonneg (f_nonneg h₂ h₃ x) hv') (risk_nn _ _))

end BlockMax.PivotGain
