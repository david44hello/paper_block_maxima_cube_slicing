-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import BlockMax.BlockEstimator
public import BlockMax.PairSlice
public import BlockMax.PairLaw
public import BlockMax.ConditionalCube

@[expose] public section

noncomputable section

namespace BlockMax.ShiftEstimate

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Classical

/-! # Estimating the shift from half-differences

Version 1.00. The reciprocal cutoff is `a = d^(1/16)`. The ramp calculation
uses a single pair of coordinates. The product argument keeps the diagonal
length penalty separate from the variance of the sum.
-/

/-- Reciprocal distance from the endpoints at which we truncate the score. -/
def root (d : ℕ) : ℝ := (d : ℝ) ^ (1 / 16 : ℝ)

/-- Positive half of the support of the score at reciprocal cutoff `a`. -/
def band (a : ℝ) := Icc (1 / 2 : ℝ) (1 - 1 / a)

/-- Truncated reciprocal distance to the nearer endpoint of `[-1,1]`. -/
def psi (a u : ℝ) := if |u| ∈ band a then (1 - |u|)⁻¹ else 0

/-- Unnormalized signed weight on a scalar midpoint. -/
def signed (a u : ℝ) := Real.sign u * psi a u ^ 2

/-- Coefficient of one half-difference for a block of size `d`, with span `log (root d / 2)`. -/
def coeff (d : ℕ) (x : ℝ) : ℝ :=
  signed (root d) x / (2 * d * log (root d / 2))

variable {d : ℕ} {a l b c e u : ℝ}

@[fun_prop] private theorem measurable_psi (a : ℝ) : Measurable (psi a) :=
  Measurable.ite (measurable_id.abs (show MeasurableSet (band a) from measurableSet_Icc))
    (by fun_prop) measurable_const

@[fun_prop] private theorem measurable_signed (a : ℝ) : Measurable (signed a) := by
  have hs : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const)
  exact hs.mul ((measurable_psi a).pow_const 2)

/-- Measurable in the midpoint for every dimension. -/
@[fun_prop] theorem measurable_coeff (d : ℕ) : Measurable (coeff d) :=
  (measurable_signed (root d)).div_const _

private theorem signed_le (a u : ℝ) : |signed a u| ≤ psi a u ^ 2 := by
  rw [signed,abs_mul,abs_of_nonneg (sq_nonneg (psi a u))]
  exact mul_le_of_le_one_left (sq_nonneg _) (by unfold Real.sign; split_ifs <;> norm_num)

private theorem psi_le (ha : 0 < a) (u : ℝ) : |psi a u| ≤ a := by
  unfold psi
  split
  · rename_i hu
    have hi : 1 / a ≤ 1 - |u| := by linarith [show |u| ≤ 1 - 1 / a from hu.2]
    have hp : 0 < 1 - |u| := lt_of_lt_of_le (by positivity : 0 < 1 / a) hi
    rw [abs_of_pos (by positivity : 0 < (1 - |u|)⁻¹)]
    simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (by positivity) hi
  · simpa using ha.le

private theorem signed_bound (ha : 0 < a) (u : ℝ) : |signed a u| ≤ a ^ 2 :=
  (signed_le a u).trans (by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (psi_le ha u) 2)

/-- A finite global bound for fixed `d`, including the zero denominator cases. -/
theorem coeff_bounded (d : ℕ) : ∃ M : ℝ, ∀ x, |coeff d x| ≤ M := by
  refine ⟨root d ^ 2 / |2 * d * log (root d / 2)|, fun x => ?_⟩
  by_cases hd : d = 0
  · simp [coeff, hd]
  have ha : 0 < root d := by unfold root; positivity
  rw [coeff, abs_div]
  exact div_le_div_of_nonneg_right (signed_bound ha x) (abs_nonneg _)

private structure Scale (d : ℕ) (a l : ℝ) : Prop where
  large : 4 ≤ a
  dim : a ^ 16 = d
  span : Real.log (a / 2) = l
  lower : 1 ≤ l

private theorem eventually_scale :
    ∀ᶠ d : ℕ in atTop, Scale d (root d) (Real.log (root d / 2)) := by
  have ht : Tendsto root atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 4),
    ht.eventually (eventually_ge_atTop (2 * exp 1))] with d ha he
  refine ⟨ha, ?_, rfl, ?_⟩
  · rw [root, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  · rw [← Real.exp_le_exp, Real.exp_log (by linarith : 0 < root d / 2)]
    linarith

namespace Scale

private theorem ap (h : Scale d a l) : 0 < a := by linarith [h.large]
private theorem lp (h : Scale d a l) : 0 < l := by linarith [h.lower]
private theorem dp (h : Scale d a l) : 0 < (d : ℝ) := by rw [← h.dim]; exact pow_pos h.ap _
private theorem la (h : Scale d a l) : l ≤ a := by
  have ha := h.ap
  rw [← h.span]
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < a / 2)]

private theorem log_le (h : Scale d a l) : Real.log d ≤ 32 * l := by
  have he := h.span
  rw [Real.log_div h.ap.ne' (by norm_num)] at he
  rw [← h.dim, Real.log_pow]
  push_cast
  linarith [h.lower, Real.log_two_lt_d9]

private theorem inv_le (h : Scale d a l) : 1 / a ≤ 1 / 2 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [h.large])

end Scale

/-- Measurable tests dominated by continuous functions. This allows discontinuous
cutoffs in every application of Fubini on a compact domain. -/
private structure Test {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (f : X → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ g : X → ℝ, Continuous g ∧ ∀ x, |f x| ≤ g x

namespace Test
variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {f g : X → ℝ}

private theorem cont [OpensMeasurableSpace X] (h : Continuous f) : Test f :=
  ⟨h.measurable, _, h.abs, fun _ => le_rfl⟩

private theorem bdd (h : Measurable f) (C : ℝ) (hb : ∀ x, |f x| ≤ C) : Test f :=
  ⟨h, _, continuous_const, hb⟩

private theorem comp (h : Test f) {u : Y → X} (hu : Continuous u) [BorelSpace X] :
    Test (fun y => f (u y)) := by
  obtain ⟨F,hF,hb⟩ := h.bound
  exact ⟨h.meas.comp hu.measurable, _, hF.comp hu, fun y => hb _⟩

private theorem mul (h : Test f) (k : Test g) : Test (fun x => f x * g x) := by
  obtain ⟨F,hF,hb⟩ := h.bound
  obtain ⟨G,hG,hc⟩ := k.bound
  refine ⟨h.meas.mul k.meas,_,hF.mul hG,fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hb x) (hc x) (abs_nonneg _) ((abs_nonneg _).trans (hb x))

private theorem pow (h : Test f) (k : ℕ) : Test (fun x => f x ^ k) := by
  obtain ⟨F,hF,hb⟩ := h.bound
  refine ⟨h.meas.pow_const k,_,hF.pow k,fun x => ?_⟩
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb x) _

private theorem int (h : Test f) {μ : Measure X} [IsFiniteMeasure μ] {K : Set X}
    (hk : IsCompact K) (ha : ∀ᵐ x ∂μ, x ∈ K) : Integrable f μ := by
  obtain ⟨F,hF,hb⟩ := h.bound
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hF.continuousOn
  refine Integrable.of_bound h.meas.aestronglyMeasurable C ?_
  filter_upwards [ha] with x hx
  rw [Real.norm_eq_abs]
  exact (hb x).trans ((le_abs_self _).trans (hC x hx))

end Test

private def rect (b c : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc (-b) b)).prod (volume.restrict (Icc (-c) c))

private instance (b c : ℝ) : IsFiniteMeasure (rect b c) := by unfold rect; infer_instance

private theorem Test.rectInt {f : ℝ × ℝ → ℝ} (h : Test f) (b c : ℝ) :
    Integrable f (rect b c) :=
  h.int (isCompact_Icc.prod isCompact_Icc)
    ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)))

private def s (p : ℝ × ℝ) := (p.1+p.2)/2
private def t (p : ℝ × ℝ) := (p.1-p.2)/2
private def strip (b c u : ℝ) := {v : ℝ | u+v ∈ Icc (-b) b ∧ u-v ∈ Icc (-c) c}

private theorem strip_eq (b c u : ℝ) :
    strip b c u = Icc (max (-b-u) (u-c)) (min (b-u) (u+c)) := by
  simpa only [strip, mem_Icc, abs_le] using PairSlice.slice_eq_Icc b c u

/-- Change variables from the two endpoints to midpoint and half-difference
for a measurable test dominated by a continuous function. -/
private theorem rect_change {g : ℝ × ℝ → ℝ} (hg : Test g) (b c : ℝ) :
    (∫ p, g (s p,t p) ∂rect b c) = 2 * ∫ u, ∫ v in strip b c u, g (u,v) := by
  let U := {p : ℝ × ℝ | p.2 ∈ Icc (-b) b ∧ 2*p.1-p.2 ∈ Icc (-c) c}
  let W := U.indicator (fun p => g (p.1,p.2-p.1))
  have hu : IsCompact U := by
    have he : U = (fun p : ℝ × ℝ => (s p,p.1)) '' ((Icc (-b) b) ×ˢ (Icc (-c) c)) := by
      ext p
      constructor
      · intro h
        refine ⟨(p.2,2*p.1-p.2),h,?_⟩
        ext <;> simp [s]
      · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
        exact ⟨hx, by change 2*((x+y)/2)-x ∈ _; rwa [show 2*((x+y)/2)-x = y by ring]⟩
    rw [he]
    exact (isCompact_Icc.prod isCompact_Icc).image (by unfold s; fun_prop)
  have hw : Integrable W (volume.prod volume) := by
    have : IsFiniteMeasure ((volume.prod volume).restrict U) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hu.measure_lt_top⟩
    exact (integrable_indicator_iff hu.measurableSet).mpr
      ((hg.comp (u := fun p : ℝ × ℝ => (p.1,p.2-p.1)) (by fun_prop)).int
        hu (ae_restrict_mem hu.measurableSet))
  have hleft (u : ℝ) : (∫ x, W (u,x)) = ∫ v in strip b c u, g (u,v) := by
    have he : (fun v => W (u,u+v)) = (strip b c u).indicator (fun v => g (u,v)) := by
      ext v
      have huv : (u,u+v) ∈ U ↔ v ∈ strip b c u := by
        change (u+v ∈ Icc (-b) b ∧ 2*u-(u+v) ∈ Icc (-c) c) ↔ _
        rw [show 2*u-(u+v) = u-v by ring]
        rfl
      unfold W
      by_cases hv : v ∈ strip b c u
      · rw [indicator_of_mem (huv.mpr hv),indicator_of_mem hv]
        simp
      · rw [indicator_of_notMem (mt huv.mp hv),indicator_of_notMem hv]
    rw [← integral_add_left_eq_self (fun x => W (u,x)) u, he,
        integral_indicator (by rw [strip_eq]; exact measurableSet_Icc)]
  have hright (x : ℝ) : (∫ u, W (u,x)) =
      2⁻¹ * (Icc (-b) b).indicator (fun x => ∫ y in Icc (-c) c, g (s (x,y),t (x,y))) x := by
    by_cases hx : x ∈ Icc (-b) b
    · let f := (Icc (-c) c).indicator (fun y => g (s (x,y),t (x,y)))
      have he : (fun u => W (u,x)) = fun u => f ((2:ℝ) • u-x) := by
        ext u
        simp only [smul_eq_mul, mem_ofPred_eq, true_and, W, U, f, Set.indicator, hx, s, t,
          show (x+(2*u-x))/2 = u by ring, show (x-(2*u-x))/2 = x-u by ring]
      rw [he, Measure.integral_comp_smul_of_nonneg volume (fun y => f (y-x)) 2
        (hR := by norm_num), integral_sub_right_eq_self, Set.indicator_of_mem hx, smul_eq_mul]
      unfold f
      rw [integral_indicator measurableSet_Icc]
      simp
    · simp only [W,U,Set.indicator,mem_ofPred_eq,hx,false_and,ite_false,integral_zero,mul_zero]
  have h := (integral_prod W hw).symm.trans (integral_prod_symm W hw)
  change (∫ u, ∫ x, W (u,x)) = ∫ x, ∫ u, W (u,x) at h
  simp_rw [hleft,hright] at h
  rw [integral_const_mul,integral_indicator measurableSet_Icc] at h
  rw [h,rect, integral_prod _ ((hg.comp (u := fun p => (s p,t p))
    (by unfold s t; fun_prop)).rectInt b c)]
  ring

private theorem rect_mid {g : ℝ → ℝ} (hg : Test g) (hb : 0 < b) (hc : 0 < c) :
    (∫ p, g (s p) ∂rect b c) = 4*b*c * ∫ u, Scalar.f b c u * g u := by
  have h := rect_change (hg.comp (u := fun p : ℝ × ℝ => p.1) continuous_fst) b c
  refine h.trans ?_
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  have he : volume.real (strip b c u) = 2 * Scalar.ℓ b c u := by
    have he := PairSlice.half_length b c u
    rw [PairSlice.slice_eq_Icc] at he
    rw [strip_eq]
    linarith
  dsimp only
  rw [setIntegral_const,he,smul_eq_mul,Scalar.f]
  field_simp
  ring

/-- Evaluate the weighted right ramp for a cutoff strictly between zero and one half. -/
private theorem weight_integral {t R : ℝ} (ht : 0 < t) (ht' : t < 1/2) :
    (∫ x in (1/2:ℝ)..(1-t), (R-x)/(1-x)^2) =
      log (1/(2*t))+(R-1)*(1/t-2) := by
  have hab : (1 / 2 : ℝ) ≤ 1 - t := by linarith
  have hden : ∀ x ∈ uIcc (1 / 2 : ℝ) (1 - t), 1 - x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact ne_of_gt (by linarith [hx.2])
  have hd :
      ∀ x ∈ uIcc (1 / 2 : ℝ) (1 - t),
        HasDerivAt
          (fun y : ℝ => -log (1 - y) + (R - 1) / (1 - y))
          ((R - x) / (1 - x) ^ 2) x := by
    intro x hx
    have hx0 : 1 - x ≠ 0 := hden x hx
    have hlog :
        HasDerivAt (fun y : ℝ => log (1 - y)) (-1 / (1 - x)) x := by
      simpa only [Pi.sub_apply, id_eq, zero_sub] using
        (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log hx0)
    have hrat :
        HasDerivAt (fun y : ℝ => (R - 1) / (1 - y))
          ((R - 1) / (1 - x) ^ 2) x := by
      convert
        (hasDerivAt_const x (R - 1)).div
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) hx0
        using 1 <;>
        (try funext y) <;>
        simp only [Pi.div_apply, Pi.sub_apply, id_eq]
      field_simp [hx0]
      ring
    convert hlog.neg.add hrat using 1
    field_simp [hx0]
    ring
  have hc :
      ContinuousOn (fun x : ℝ => (R - x) / (1 - x) ^ 2)
        (uIcc (1 / 2 : ℝ) (1 - t)) := by
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro x hx
      exact pow_ne_zero 2 (hden x hx)
  have hlog :
      log (1 / (2 * t)) = log (1 / 2 : ℝ) - log t := by
    simpa only [div_div] using
      (Real.log_div (by norm_num : (1 / 2 : ℝ) ≠ 0) (ne_of_gt ht))
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  have hend : (1 : ℝ) - (1 - t) = t := by ring
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [hend, hhalf] at hftc
  rw [hftc, hlog]
  ring

private theorem strip_mean {d e k : ℝ} (h : d+e = 2*k) :
    (∫ v in Icc d e, v) = ∫ _v in Icc d e, k := by
  rcases le_or_gt d e with hde|hde
  · rw [setIntegral_const,Real.volume_real_Icc_of_le hde,smul_eq_mul,
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hde,integral_id]
    linarith only [congrArg (fun x => (e-d)*x) h]
  · simp [Icc_eq_empty_of_lt hde]

private structure Near (b c e : ℝ) : Prop where
  left : |b - 1| ≤ e
  right : |c - 1| ≤ e
  small : e ≤ 1 / 8

private theorem Near.nonneg (n : Near b c e) : 0 ≤ e :=
  (abs_nonneg _).trans n.left

private theorem radius_le (h1 : |b - 1| ≤ e) (h2 : |c - 1| ≤ e) : |Scalar.R b c - 1| ≤ e := by
  obtain ⟨hb, hb'⟩ := abs_le.mp h1
  obtain ⟨hc, hc'⟩ := abs_le.mp h2
  unfold Scalar.R
  rw [abs_le]
  constructor <;> linarith

private theorem Near.r (n : Near b c e) : |Scalar.R b c - 1| ≤ e := radius_le n.left n.right

private theorem Near.prod (n : Near b c e) : 1 / 2 ≤ b * c ∧ |1 - b * c| ≤ 3 * e := by
  obtain ⟨hb, hb'⟩ := abs_le.mp n.left
  obtain ⟨hc, hc'⟩ := abs_le.mp n.right
  have h1 : 0 < c := by linarith [n.small]
  have h2 : c ≤ 2 := by linarith [n.small]
  have hp := mul_le_mul_of_nonneg_left h2 n.nonneg
  have h3 := mul_le_mul_of_nonneg_right hb h1.le
  have h4 := mul_le_mul_of_nonneg_right hb' h1.le
  rw [abs_le]
  constructor
  · linarith [n.small]
  · constructor <;> linarith

private theorem Near.shift (g : Near b c e) : |Scalar.H b c| ≤ e := by
  obtain ⟨hb, hb'⟩ := abs_le.mp g.left
  obtain ⟨hc, hc'⟩ := abs_le.mp g.right
  unfold Scalar.H
  rw [abs_le]
  constructor <;> linarith

open Scalar (H R ℓ)

private def probe (a : ℝ) (z : ℝ × ℝ) := signed a (s z) * t z
private def tile (a b c : ℝ) (z : ℝ × ℝ) := signed a (s z) ^ 2 * ℓ b c (s z) ^ 2

private def mass (a l b c : ℝ) := (2 * (l + (R b c - 1) * (a - 2))) / (b * c)

/-- Near unit widths, the slice center on the band equals the signed shift. -/
private theorem signed_line (g : Near b c e) (u : ℝ) :
    (∫ v in strip b c u, signed a u * v) = ∫ _v in strip b c u, H b c * psi a u ^ 2 := by
  by_cases hu : |u| ∈ band a
  · have hu' : 1/2 ≤ |u| := hu.1
    obtain ⟨h1,h2⟩ := abs_le.mp g.shift
    unfold H at h1 h2 ⊢
    rw [strip_eq,integral_const_mul]
    rcases le_or_gt 0 u with hp|hn
    · rw [abs_of_nonneg hp] at hu'
      rw [max_eq_right (by linarith [g.small]),min_eq_left (by linarith [g.small]),
        strip_mean (k := (b-c)/2) (by ring),← integral_const_mul,signed,
        Real.sign_of_pos (by linarith : 0 < u),one_mul,mul_comm]
    · rw [abs_of_neg hn] at hu'
      rw [max_eq_left (by linarith [g.small]),min_eq_right (by linarith [g.small]),
        strip_mean (k := -((b-c)/2)) (by ring),← integral_const_mul,signed,Real.sign_of_neg hn]
      congr 1
      ext
      ring
  · simp [signed,psi,hu]

namespace Scale

private theorem psi_test (h : Scale d a l) : Test (psi a) :=
  Test.bdd (measurable_psi a) a (psi_le h.ap)

private theorem signed_test (ha : 0 < a) : Test (signed a) :=
  Test.bdd (measurable_signed a) (a ^ 2) (signed_bound ha)

private theorem probe_test (ha : 0 < a) : Test (probe a) :=
  ((signed_test ha).comp (u := s) (by unfold s; fun_prop)).mul
    (Test.cont (f := t) (by unfold t; fun_prop))

private theorem tile_test (ha : 0 < a) (b c : ℝ) : Test (tile a b c) :=
  (((signed_test ha).comp (u := s) (by unfold s; fun_prop)).pow 2).mul
    (((Test.cont (Scalar.continuous_ℓ b c)).comp (u := s) (by unfold s; fun_prop)).pow 2)

private theorem slope (h : Scale d a l) (g : Near b c e) (he : e ≤ 1 / (2 * a))
    (hu : |u| ∈ band a) : ℓ b c u = R b c - |u| := by
  have ha := h.ap
  refine Scalar.ℓ_ramp (g.shift.trans (g.small.trans ?_)) ?_
  · linarith [show 1 / 2 ≤ |u| from hu.1]
  · linarith [(abs_le.mp g.r).1, show |u| ≤ 1 - 1 / a from hu.2,
      one_div_le_one_div_of_le ha (by linarith : a ≤ 2 * a)]

private theorem band_integral (h : Scale d a l) (g : Near b c e) (he : e ≤ 1 / (2 * a)) :
    (∫ u, Scalar.f b c u * psi a u ^ 2) =
      2 * (∫ x in (1/2:ℝ)..1-1/a, (R b c-x)/(1-x)^2) / (b*c) := by
  let f := fun x => (R b c-x)/(1-x)^2 / (b*c)
  have he (u : ℝ) : Scalar.f b c u * psi a u ^ 2 = (band a).indicator f |u| := by
    by_cases hu : |u| ∈ band a
    · rw [indicator_of_mem hu,psi,ite_eq_left hu,Scalar.f,h.slope g he hu]
      unfold f
      rw [inv_pow]
      ring
    · rw [indicator_of_notMem hu,psi,ite_eq_right hu,zero_pow (by decide : 2 ≠ 0),mul_zero]
  have hs : band a ⊆ Ioi (0:ℝ) := fun x hx =>
    show 0 < x by linarith [show 1/2 ≤ x from hx.1]
  simp_rw [he]
  rw [integral_comp_abs (f := (band a).indicator f),
    setIntegral_indicator (show MeasurableSet (band a) from measurableSet_Icc),
    inter_eq_self_of_subset_right hs,band,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [h.inv_le])]
  unfold f
  rw [intervalIntegral.integral_div]
  ring

/-- Exact second moment of the reciprocal score on both ramps. -/
private theorem psi_second (h : Scale d a l) (g : Near b c e) (he : e ≤ 1 / (2 * a)) :
    (∫ u, Scalar.f b c u * psi a u ^ 2) = mass a l b c := by
  have ha := h.ap
  have hi : 1 / a < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith [h.large])
  rw [h.band_integral g he, weight_integral (by positivity) hi,
    show 1/(2*(1/a)) = a/2 by field_simp, h.span, one_div_one_div, mass]

/-- On the ramps, signing the half-difference makes its conditional mean `H`. -/
private theorem probe_mean (h : Scale d a l) (hb : 0 < b) (hc : 0 < c)
    (g : Near b c e) (he : e ≤ 1 / (2 * a)) :
    (∫ z, probe a z ∂rect b c) = 4*b*c * (H b c * mass a l b c) := by
  have h1 := rect_change
    (((signed_test h.ap).comp (u := fun p : ℝ × ℝ => p.1) continuous_fst).mul
      (Test.cont continuous_snd)) b c
  have h2 := rect_change ((Test.cont (continuous_const (y := H b c))).mul
    ((h.psi_test.pow 2).comp (u := fun p : ℝ × ℝ => p.1) continuous_fst)) b c
  dsimp only at h1 h2
  simp_rw [signed_line g] at h1
  unfold probe
  rw [h1, ← h2, integral_const_mul, rect_mid (h.psi_test.pow 2) hb hc, h.psi_second g he]
  ring

private theorem probe_le (h : Scale d a l) (g : Near b c e) (he : e ≤ 1 / (2 * a))
    {z : ℝ × ℝ} (hz : z ∈ (Icc (-b) b) ×ˢ (Icc (-c) c)) :
    probe a z ^ 2 ≤ 4 * psi a (s z)^2 := by
  by_cases hu : |s z| ∈ band a
  · have ha := h.ap
    have hs : 1/a ≤ 1-|s z| := by linarith [show |s z| ≤ 1-1/a from hu.2]
    have hd := lt_of_lt_of_le (by positivity : 0 < 1/a) hs
    have ht : |t z| ≤ 2*(1-|s z|) := by
      have hi : 1/(2*a) ≤ 1/a := one_div_le_one_div_of_le ha (by linarith)
      have hb := (abs_le.mp g.left).2
      have hc := (abs_le.mp g.right).2
      obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := hz
      unfold s t at *
      rw [abs_le]
      cases le_total 0 ((z.1+z.2)/2) with
      | inl h0 => rw [abs_of_nonneg h0] at hs ⊢; constructor <;> linarith
      | inr h0 => rw [abs_of_nonpos h0] at hs ⊢; constructor <;> linarith
    have hp : |probe a z| ≤ 2 * psi a (s z) := by
      rw [probe,abs_mul]
      refine (mul_le_mul (signed_le ..) ht (abs_nonneg _) (sq_nonneg _)).trans_eq ?_
      rw [psi,ite_eq_left hu]
      field_simp
    have he := pow_le_pow_left₀ (abs_nonneg _) hp 2
    rw [sq_abs] at he
    linarith only [he]
  · simp [probe,signed,psi,hu]

end Scale

private theorem Scale.tile_le (h : Scale d a l) (g : Near b c e) (he : e ≤ 1 / (2 * a))
    (z : ℝ × ℝ) :
    tile a b c z ≤ 4 * psi a (s z) ^ 2 := by
  let u := s z
  unfold tile
  rw [mul_comm]
  change ℓ b c u ^ 2 * signed a u ^ 2 ≤ 4 * psi a u ^ 2
  by_cases hu : |u| ∈ band a
  · have ha := h.ap
    have hs : 1/a ≤ 1-|u| := by linarith [show |u| ≤ 1-1/a from hu.2]
    have hd := lt_of_lt_of_le (by positivity : 0 < 1/a) hs
    have hi : 1/(2*a) ≤ 1/a := one_div_le_one_div_of_le ha (by linarith)
    have he : ℓ b c u ≤ 2*(1-|u|) := by
      rw [h.slope g he hu]
      linarith [(abs_le.mp g.r).2]
    have h0 : 0 ≤ ℓ b c u := le_max_right _ _
    have hp : |ℓ b c u * signed a u| ≤ 2 * psi a u := by
      rw [abs_mul,abs_of_nonneg h0]
      refine (mul_le_mul he (signed_le ..) (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [psi,ite_eq_left hu]
      field_simp
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hp 2
    rw [sq_abs,mul_pow] at h2
    linarith only [h2]
  · simp [signed,psi,hu]

private def segment (b : ℝ) : Measure ℝ :=
  (volume (Icc (-b) b))⁻¹ • volume.restrict (Icc (-b) b)

private def law (b c : ℝ) := (segment b).prod (segment c)

private theorem segment_prob (hb : 0 < b) : IsProbabilityMeasure (segment b) := by
  constructor
  rw [segment, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      ENNReal.ofReal_ne_top]

private theorem law_prob (hb : 0 < b) (hc : 0 < c) : IsProbabilityMeasure (law b c) := by
  have := segment_prob hb
  have := segment_prob hc
  unfold law
  infer_instance

private theorem segment_mem (b : ℝ) : ∀ᵐ x ∂segment b, x ∈ Icc (-b) b :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

private theorem law_mem (hb : 0 < b) (hc : 0 < c) :
    ∀ᵐ z ∂law b c, z ∈ Icc (-b) b ×ˢ Icc (-c) c := by
  have := segment_prob hb
  have := segment_prob hc
  exact (Measure.quasiMeasurePreserving_fst.ae (segment_mem b)).and
    (Measure.quasiMeasurePreserving_snd.ae (segment_mem c))

private theorem Test.int_law {g : ℝ × ℝ → ℝ} (hg : Test g) (hb : 0 < b) (hc : 0 < c) :
    Integrable g (law b c) := by
  have := law_prob hb hc
  exact hg.int (isCompact_Icc.prod isCompact_Icc) (law_mem hb hc)

/-- Normalize a rectangle integral by its area for positive widths. -/
private theorem normalize (hb : 0 < b) (hc : 0 < c) {g : ℝ × ℝ → ℝ} {M : ℝ}
    (hg : (∫ z, g z ∂rect b c) = 4*b*c * M) :
    (∫ z, g z ∂law b c) = M := by
  rw [law, segment, segment, Measure.prod_smul_left, Measure.prod_smul_right,
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le (by linarith)]
  unfold rect at hg
  rw [hg, show b - -b = 2*b by ring, show c - -c = 2*c by ring]
  field_simp
  ring

private theorem Scale.mass_error (h : Scale d a l) (g : Near b c e) :
    |mass a l b c - 2 * l| ≤ 16 * a * e := by
  have ha := h.ap
  have hl := h.lp
  have he := g.nonneg
  have heq : mass a l b c - 2*l =
      2 * ((R b c - 1) * (a - 2) + (1 - b*c) * l) / (b*c) := by
    have hbc : 0 < b*c := by linarith [g.prod.1]
    rw [eq_div_iff hbc.ne', mass, sub_mul, div_mul_cancel₀ _ hbc.ne']
    ring
  rw [heq, abs_div, abs_of_pos (show 0 < b*c by linarith [g.prod.1]), abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by linarith [g.prod.1])]
  have h1 : |(R b c - 1) * (a - 2)| ≤ e * a := by
    rw [abs_mul]
    exact mul_le_mul g.r (by rw [abs_le]; constructor <;> linarith [h.large]) (abs_nonneg _) he
  have h2 : |(1 - b*c) * l| ≤ 3 * e * a := by
    rw [abs_mul, abs_of_pos hl]
    exact mul_le_mul g.prod.2 h.la hl.le (by positivity)
  linarith only [abs_add_le ((R b c - 1) * (a - 2)) ((1 - b*c) * l), h1, h2,
    mul_le_mul_of_nonneg_left g.prod.1 (show 0 ≤ 16 * a * e by positivity)]

/-- Near unit widths, the raw bias is quadratic in the maximal width error.
Both diagonal moments cost at most a constant times the logarithmic span. -/
private theorem Scale.near_moments (h : Scale d a l) (hb : 0 < b) (hc : 0 < c)
    (g : Near b c e) (he : e ≤ 1 / (2 * a)) :
    |(∫ z, probe a z ∂law b c) - 2*l*H b c| ≤ 16 * a * e^2 ∧
    (∫ z, probe a z ^ 2 ∂law b c) + (∫ z, tile a b c z ∂law b c) ≤ 80*l := by
  have ha := h.ap
  have hn := g.nonneg
  have hm := h.mass_error g
  constructor
  · rw [normalize hb hc (h.probe_mean hb hc g he),
      show H b c * mass a l b c - 2*l*H b c = H b c * (mass a l b c - 2*l) by ring,
      abs_mul]
    exact (mul_le_mul g.shift hm (abs_nonneg _) hn).trans_eq (by ring)
  · have hpsi : (∫ z, psi a (s z) ^ 2 ∂law b c) = mass a l b c := by
      apply normalize hb hc
      rw [rect_mid (h.psi_test.pow 2) hb hc, h.psi_second g he]
    have hi :=
      (((h.psi_test.comp (u := s) (by unfold s; fun_prop)).pow 2).int_law hb hc).const_mul 4
    have h1 := integral_mono_ae (((Scale.probe_test h.ap).pow 2).int_law hb hc) hi
      ((law_mem hb hc).mono fun _ hz => h.probe_le g he hz)
    have h2 := integral_mono ((Scale.tile_test h.ap b c).int_law hb hc) hi (h.tile_le g he)
    rw [integral_const_mul, hpsi] at h1 h2
    have hsmall := (le_div_iff₀ (by positivity : 0 < 2*a)).mp he
    linarith only [h1,h2,(abs_le.mp hm).2,hsmall,h.lower]

variable {K : ℝ}

/-- Uniform polynomial bounds on the two raw observations, for any positive
widths bounded by `K`. No lower bound on their product is needed. -/
private theorem Scale.crude (h : Scale d a l) (hb : 0 < b) (hbK : b ≤ K)
    (hc : 0 < c) (hcK : c ≤ K) :
    |(∫ z, probe a z ∂law b c) - 2*l*H b c| ≤ 3 * (a^2*K) ∧
    (∫ z, probe a z ^ 2 ∂law b c) + (∫ z, tile a b c z ∂law b c) ≤ 2 * (a^2*K)^2 := by
  have := law_prob hb hc
  have hk := hb.trans_le hbK
  have hl := h.lp
  have hp : ∀ᵐ z ∂law b c, |probe a z| ≤ a^2*K := by
    filter_upwards [law_mem hb hc] with z hz
    obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := hz
    rw [probe, abs_mul]
    apply mul_le_mul (signed_bound h.ap _) _ (abs_nonneg _) (sq_nonneg _)
    rw [t, abs_le]
    constructor <;> linarith
  constructor
  · have hp' : |∫ z, probe a z ∂law b c| ≤ a^2*K := by
      simp_rw [← Real.norm_eq_abs] at hp ⊢
      simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hp
    have ht : |2*l*H b c| ≤ 2*a^2*K := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2*l)]
      apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
      · nlinarith [h.la, h.large]
      · rw [H, abs_le]
        constructor <;> linarith
    exact (abs_sub ..).trans ((add_le_add hp' ht).trans_eq (by ring))
  · have ip : (∫ z, probe a z ^ 2 ∂law b c) ≤ (a^2*K)^2 := by
      refine (integral_mono_ae (((Scale.probe_test h.ap).pow 2).int_law hb hc)
        (integrable_const ((a^2*K)^2)) ?_).trans_eq (by simp)
      filter_upwards [hp] with z hz
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2
    have it : (∫ z, tile a b c z ∂law b c) ≤ (a^2*K)^2 := by
      refine (integral_mono ((Scale.tile_test h.ap b c).int_law hb hc)
        (integrable_const ((a^2*K)^2)) ?_).trans_eq (by simp)
      intro z
      have hw : ℓ b c (s z) ≤ K := by
        rw [Scalar.ℓ, posPart_def, R]
        have hm := (abs_nonneg (s z)).trans (le_max_left |s z| |H b c|)
        exact max_le (by linarith) hk.le
      have hn : 0 ≤ ℓ b c (s z) := le_max_right _ _
      rw [tile, ← mul_pow, ← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_mul, abs_of_nonneg hn]
      exact mul_le_mul (signed_bound h.ap _) hw hn (sq_nonneg _)
    linarith only [ip, it]

/-- A single error bound valid both on and off the central band. -/
private def err (a K e : ℝ) := 16 * K * a ^ 4 * e ^ 2

private theorem Scale.moments (h : Scale d a l) (hK : 1 ≤ K)
    (hb : 0 < b) (hbK : b ≤ K) (hc : 0 < c) (hcK : c ≤ K)
    (heb : |b - 1| ≤ e) (hec : |c - 1| ≤ e) :
    |(∫ z, probe a z ∂law b c) - 2*l*H b c| ≤ err a K e ∧
    (∫ z, probe a z ^ 2 ∂law b c) + (∫ z, tile a b c z ∂law b c) ≤
      80*l + err a K e ^ 2 := by
  have ha := h.ap
  have hl := h.lp
  have hk : 0 < K := by linarith
  by_cases he : e ≤ 1 / (2*a)
  · have hs : e ≤ 1 / 8 := he.trans
      (one_div_le_one_div_of_le (by norm_num) (by linarith [h.large]))
    obtain ⟨h1,h2⟩ := h.near_moments hb hc ⟨heb, hec, hs⟩ he
    refine ⟨h1.trans ?_, h2.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
    have hpow : a ≤ a^4 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ a by linarith [h.large]) (by decide : 1 ≤ 4)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith : 16 ≤ 16 * K) hpow ha.le (by positivity)) (sq_nonneg _)
  · obtain ⟨h1,h2⟩ := h.crude hb hbK hc hcK
    have hge : 1 ≤ e * (2*a) := (div_le_iff₀ (by positivity : 0 < 2*a)).mp (le_of_not_ge he)
    have hpow := pow_le_pow_left₀ zero_le_one hge 2
    have hd : 3 * (a^2*K) ≤ err a K e := by
      unfold err
      linarith only [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 4*a^2*K by positivity),
        show 0 ≤ a^2*K by positivity]
    refine ⟨h1.trans hd, h2.trans ?_⟩
    linarith only [pow_le_pow_left₀ (by positivity) hd 2, sq_nonneg (a^2*K), hl]

section Product

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {g q : Ω → ℝ}

private theorem sum_integral (d : ℕ) (hg : Integrable g μ) :
    (∫ x, ∑ j, g (x j) ∂Measure.pi (fun _ : Fin d => μ)) = d * ∫ z, g z ∂μ := by
  let P := Measure.pi (fun _ : Fin d => μ)
  have mp (i : Fin d) := measurePreserving_eval (fun _ : Fin d => μ) i
  have hi (i : Fin d) : Integrable (fun x => g (x i)) P :=
    (mp i).integrable_comp_of_integrable hg
  have he (i : Fin d) : (∫ x, g (x i) ∂P) = ∫ z, g z ∂μ := by
    have hm : AEStronglyMeasurable g (P.map (Function.eval i)) := by
      rw [(mp i).map_eq]
      exact hg.aestronglyMeasurable
    exact (integral_map (mp i).measurable.aemeasurable hm).symm.trans (by rw [(mp i).map_eq])
  change (∫ x, ∑ j, g (x j) ∂P) = _
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [he]

private def loss (d : ℕ) (g q : Ω → ℝ) (r : ℝ) (x : Fin d → Ω) :=
  ((∑ i, g (x i)) - d * r) ^ 2 + ∑ i, q (x i)

/-- Add variances of independent observations. The squared bias has the
extra factor of `d`, while the additive penalty needs only integrability. -/
private theorem product_bound (d : ℕ) (hg : MemLp g 2 μ) (hq : Integrable q μ) (r : ℝ) :
    let P := Measure.pi (fun _ : Fin d => μ)
    Integrable (loss d g q r) P ∧
    (∫ x, loss d g q r x ∂P) ≤
      d * ((∫ z, g z ^ 2 ∂μ) + (∫ z, q z ∂μ) + d * ((∫ z, g z ∂μ) - r) ^ 2) := by
  let P := Measure.pi (fun _ : Fin d => μ)
  let S : (Fin d → Ω) → ℝ := ∑ i : Fin d, fun x => g (x i)
  have hs : MemLp S 2 P := memLp_finsetSum' _ (fun i _ =>
    hg.comp_measurePreserving (measurePreserving_eval (fun _ : Fin d => μ) i))
  have ht : MemLp (fun x => S x - d * r) 2 P := hs.sub (memLp_const _)
  have hi := (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mp ht
  have hj : Integrable (fun x => ∑ i, q (x i)) P :=
    integrable_finsetSum _ fun i _ =>
      (measurePreserving_eval (fun _ : Fin d => μ) i).integrable_comp_of_integrable hq
  have he : loss d g q r = fun x => (S x - d * r)^2 + ∑ i, q (x i) := by
    ext x
    simp only [loss, S, Finset.sum_apply]
  rw [he]
  refine ⟨hi.add hj, ?_⟩
  have hm : (∫ x, S x ∂P) = d * ∫ z, g z ∂μ := by
    simp only [S, Finset.sum_apply]
    exact sum_integral d (hg.integrable one_le_two)
  have hv : variance S P = d * variance g μ := by
    rw [show variance S P = ∑ _i : Fin d, variance g μ from
      variance_sum_pi (μ := fun _ : Fin d => μ) (X := fun _ => g) (fun _ => hg)]
    simp
  have hvar := variance_eq_sub ht
  rw [variance_sub_const hs.aestronglyMeasurable, hv,
    integral_sub (hs.integrable one_le_two) (integrable_const _), hm, integral_const] at hvar
  simp only [Pi.pow_apply, probReal_univ, one_smul] at hvar
  rw [integral_add hi hj, sum_integral d hq]
  have hvle : variance g μ ≤ ∫ z, g z ^ 2 ∂μ :=
    variance_le_expectation_sq hg.aestronglyMeasurable
  linarith only [hvar, mul_le_mul_of_nonneg_left hvle (Nat.cast_nonneg (α := ℝ) d)]

end Product

private theorem cube_pi (d : ℕ) (hb : 0 < b) :
    uniform (ConditionalCube.cube d b) = Measure.pi (fun _ : Fin d => segment b) := by
  have := segment_prob hb
  refine (Measure.pi_eq fun _ _ => ?_).symm
  rw [uniform, ConditionalCube.cube, ← pi_univ_Icc, volume_pi, Measure.pi_pi,
    Measure.restrict_pi_pi, smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [Pi.neg_apply, segment, smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, ENNReal.inv_pow]

private def cubes (d : ℕ) (b c : ℝ) :=
  (uniform (ConditionalCube.cube d b)).prod (uniform (ConditionalCube.cube d c))

private def pairEquiv (d : ℕ) := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)

/-- Regroup the two independent cube points into independent coordinate pairs. -/
private theorem pairs_preserving (d : ℕ) (hb : 0 < b) (hc : 0 < c) :
    MeasurePreserving (pairEquiv d)
      (Measure.pi (fun _ : Fin d => law b c)) (cubes d b c) := by
  have := segment_prob hb
  have := segment_prob hc
  rw [cubes, cube_pi d hb, cube_pi d hc]
  exact measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
    (fun _ => segment b) (fun _ => segment c)

private def cost (d : ℕ) (b c : ℝ) (p : PairLaw.Pair (Fin d)) :=
  ((∑ j, coeff d (PairLaw.mid p j) * PairLaw.dif p j) - Scalar.H b c) ^ 2 +
    ∑ j, coeff d (PairLaw.mid p j) ^ 2 * Scalar.ℓ b c (PairLaw.mid p j) ^ 2

/-- Extract the common denominator from the squared error and the entire
diagonal penalty when the denominator is nonzero. -/
private theorem cost_eq (hl : log (root d / 2) = l) (hn : 2 * (d : ℝ) * l ≠ 0)
    (b c : ℝ) (x : Fin d → ℝ × ℝ) :
    cost d b c (pairEquiv d x) =
      loss d (probe (root d)) (tile (root d) b c) (2*l*H b c) x / (2*d*l)^2 := by
  have hm (j : Fin d) : PairLaw.mid (pairEquiv d x) j = s (x j) := by
    rw [s, div_eq_inv_mul]
    rfl
  have ht (j : Fin d) : PairLaw.dif (pairEquiv d x) j = t (x j) := by
    rw [t, div_eq_inv_mul]
    rfl
  have hx : (∑ j, coeff d (s (x j)) * t (x j)) - H b c =
      ((∑ j, probe (root d) (x j)) - d * (2*l*H b c)) / (2*d*l) := by
    simp only [probe, coeff, hl, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [eq_div_iff hn, sub_mul, div_mul_cancel₀ _ hn]
    ring
  unfold cost loss
  simp_rw [hm, ht, hx]
  rw [add_div, div_pow]
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [tile, coeff, hl, div_pow, div_mul_eq_mul_div]

private theorem cube_bound (hl : log (root d / 2) = l) (hn : 2 * (d : ℝ) * l ≠ 0)
    (hb : 0 < b) (hc : 0 < c) :
    Integrable (cost d b c) (cubes d b c) ∧
    (∫ p, cost d b c p ∂cubes d b c) ≤
      d * ((∫ z, probe (root d) z ^ 2 ∂law b c) + (∫ z, tile (root d) b c z ∂law b c) +
        d * ((∫ z, probe (root d) z ∂law b c) - 2*l*H b c)^2) / (2*d*l)^2 := by
  have hd : (d : ℝ) ≠ 0 := by intro hd; simp [hd] at hn
  have ha : 0 < root d := by
    unfold root
    exact Real.rpow_pos_of_pos (lt_of_le_of_ne (Nat.cast_nonneg d) (Ne.symm hd)) _
  have := law_prob hb hc
  have hp := Scale.probe_test ha
  have hg : MemLp (probe (root d)) 2 (law b c) :=
    (memLp_two_iff_integrable_sq hp.meas.aestronglyMeasurable).mpr ((hp.pow 2).int_law hb hc)
  obtain ⟨hi, hu⟩ := product_bound d hg ((Scale.tile_test ha b c).int_law hb hc) (2*l*H b c)
  have mp := pairs_preserving d hb hc
  constructor
  · apply (mp.integrable_comp_emb (pairEquiv d).measurableEmbedding).mp
    simp only [Function.comp_def, cost_eq hl hn]
    exact hi.div_const _
  · rw [← mp.integral_comp' (cost d b c)]
    simp_rw [cost_eq hl hn b c]
    rw [integral_div]
    exact div_le_div_of_nonneg_right hu (sq_nonneg _)

/-- For all dimensions and positive widths, the squared error plus the
length penalty is integrable under the two independent uniform cubes. -/
theorem integrable_shift (d : ℕ) (hb : 0 < b) (hc : 0 < c) :
    Integrable (fun p =>
      ((∑ j, coeff d (PairLaw.mid p j) * PairLaw.dif p j) - Scalar.H b c) ^ 2 +
        ∑ j, coeff d (PairLaw.mid p j) ^ 2 * Scalar.ℓ b c (PairLaw.mid p j) ^ 2)
      ((uniform (ConditionalCube.cube d b)).prod (uniform (ConditionalCube.cube d c))) := by
  change Integrable (cost d b c) (cubes d b c)
  by_cases hn : 2 * (d : ℝ) * log (root d / 2) = 0
  · have := law_prob hb hc
    apply ((pairs_preserving d hb hc).integrable_comp_emb (pairEquiv d).measurableEmbedding).mp
    simp [Function.comp_def, cost, coeff, hn]
  · exact (cube_bound rfl hn hb hc).1

/-- Even the larger error used for exceptional widths fits the fourth-power
budget because the reciprocal cutoff satisfies `a^8 ≤ d`. -/
private theorem Scale.err_sq (h : Scale d a l) (K e : ℝ) :
    (1 + (d : ℝ)) * err a K e ^ 2 ≤ 512*K^2 * (d^2 * e^4) := by
  have h1 : 1 ≤ a := by linarith [h.large]
  have hd : 1 ≤ (d : ℝ) := by rw [← h.dim]; exact one_le_pow₀ h1
  have ha : a ^ 8 ≤ (d : ℝ) := by
    rw [← h.dim]
    exact pow_le_pow_right₀ h1 (by decide)
  calc
    _ = ((1 + (d : ℝ)) * a^8) * (256*K^2 * e^4) := by unfold err; ring
    _ ≤ (2 * (d : ℝ) * d) * (256*K^2 * e^4) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) ha (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

private theorem Scale.combine (h : Scale d a l) {V m : ℝ}
    (hm : |m| ≤ err a K e) (hv : V ≤ 80*l + err a K e ^ 2) :
    V + d * m^2 ≤ (80 + 512*K^2) * l * (1 + d^2 * e^4) := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at hs
  have hl := h.lp
  calc
    _ ≤ 80*l + (1 + (d : ℝ)) * err a K e ^ 2 := by
      linarith only [hv, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) d)]
    _ ≤ 80*l + 512*K^2 * (d^2 * e^4) := add_le_add le_rfl (h.err_sq K e)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left h.lower
        (show 0 ≤ 512*K^2 * (d^2 * e^4) by positivity),
        show 0 ≤ 512*K^2*l by positivity, show 0 ≤ 80*l*(d^2 * e^4) by positivity]

private theorem Scale.rate (h : Scale d a l) {V z : ℝ}
    (hv : V ≤ (80 + 512*K^2) * l * (1 + d^2 * e^4))
    (hz : z ≤ d * V / (2*d*l)^2) :
    d * log d * z ≤ 8 * (80 + 512*K^2) * (1 + d^2 * e^4) := by
  have hd := h.dp
  have hl := h.lp
  have hd1 : 1 ≤ (d : ℝ) := by
    rw [← h.dim]
    exact one_le_pow₀ (by linarith [h.large])
  have hn := Real.log_nonneg hd1
  have hu := hz.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv hd.le) (sq_nonneg _))
  calc
    _ ≤ d * (32*l) * (d * ((80 + 512*K^2) * l * (1 + d^2 * e^4)) / (2*d*l)^2) :=
      (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ d * log d)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.log_le hd.le) (by positivity))
    _ = _ := by
      field_simp
      ring

private theorem max_four (x y : ℝ) : max |x| |y| ^ 4 ≤ x^4 + y^4 := by
  rcases le_total |x| |y| with h|h
  · rw [max_eq_right h, Even.pow_abs (by norm_num : Even 4)]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h, Even.pow_abs (by norm_num : Even 4)]
    exact le_add_of_nonneg_right (by positivity)

/-- For bounded positive widths and all sufficiently large dimensions, the
scaled mean squared shift error and length penalty are bounded by a constant
times one plus the two scaled fourth powers of the width deviations. -/
theorem shift_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      ∀ b c : ℝ, 0 < b → b ≤ k → 0 < c → c ≤ k →
      d * Real.log d * (∫ p,
        ((∑ j, coeff d (PairLaw.mid p j) * PairLaw.dif p j) - Scalar.H b c) ^ 2 +
          ∑ j, coeff d (PairLaw.mid p j) ^ 2 * Scalar.ℓ b c (PairLaw.mid p j) ^ 2
        ∂(uniform (ConditionalCube.cube d b)).prod (uniform (ConditionalCube.cube d c))) ≤
      C * (1 + (d : ℝ)^2 * ((b - 1)^4 + (c - 1)^4)) := by
  let K := (k : ℝ) + 1
  refine ⟨8 * (80 + 512*K^2), by positivity, ?_⟩
  filter_upwards [eventually_scale] with d h
  intro b c hb hb' hc hc'
  have hK : 1 ≤ K := by unfold K; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk : (k : ℝ) ≤ K := by unfold K; linarith
  obtain ⟨hm, hv⟩ := h.moments hK hb (hb'.trans hk) hc (hc'.trans hk)
    (le_max_left |b - 1| |c - 1|) (le_max_right _ _)
  have hn : 2 * (d : ℝ) * log (root d / 2) ≠ 0 :=
    (mul_pos (mul_pos (by norm_num) h.dp) h.lp).ne'
  have hz := (cube_bound rfl hn hb hc).2
  refine (h.rate (h.combine hm hv) hz).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (max_four (b - 1) (c - 1)) (sq_nonneg _)))
    (by positivity)

end BlockMax.ShiftEstimate
