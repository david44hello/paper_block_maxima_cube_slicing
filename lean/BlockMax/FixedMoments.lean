-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Normalizer
import all BlockMax.FaceWeight
import all BlockMax.Leverage

/-! # Equal-block moments about one

Version 1.00. Section 4 bounds for the actual and permitted radii in the original scale.
-/

@[expose] public section
noncomputable section
namespace BlockMax.FixedMoments

open MeasureTheory Independent

variable {k d : ℕ} {P : Set (Radii k)}

local notation "μ" => uniform (body P (equal k d))
local notation "w" => RadialLaw.weight (equal k d)

/-- On an admissible body normalized at one, each permitted radius lies in `[0,k]`. -/
theorem permitted_bounds (hP : Admissible P) (h1 : AtOne P) (i : Fin k)
    {x : Point (equal k d)} (hx : x ∈ body P (equal k d)) :
    0 ≤ permitted P i x ∧ permitted P i x ≤ (k : ℝ) := by
  have hr : radius x ∈ P := hx
  have hw := hP.width_mem hr i
  refine ⟨(radius_nonneg x i).trans (hP.le_width hr i), ?_⟩
  have hi := (Finset.single_le_sum (fun j _ => hP.nonneg _ hw j)
    (Finset.mem_univ i)).trans (FaceScale.sum_le hP h1 hw)
  simpa only [Function.update_self, permitted] using hi

/-- On an admissible body normalized at one, each actual radius lies in `[0,k]`. -/
theorem radius_bounds (hP : Admissible P) (h1 : AtOne P) (i : Fin k)
    {x : Point (equal k d)} (hx : x ∈ body P (equal k d)) :
    0 ≤ radius x i ∧ radius x i ≤ (k : ℝ) :=
  ⟨radius_nonneg x i, (hP.le_width hx i).trans (permitted_bounds hP h1 i hx).2⟩

private lemma integrable_pow_of_bound (hP : Admissible P)
    {f : Point (equal k d) → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ x ∈ body P (equal k d), |f x| ≤ B) (n : ℕ) :
    Integrable (fun x => f x ^ n) μ := by
  let _ := Independent.uniform_probability hP (equal k d)
  refine (integrable_const (B ^ n)).mono' (hf.pow_const n).aestronglyMeasurable ?_
  filter_upwards [hP.ae_body (equal k d)] with x hx
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb x hx) n

/-- On an admissible body normalized at one, all powers of the radius gap are integrable. -/
theorem integrable_gap_pow (hP : Admissible P) (h1 : AtOne P) (i : Fin k) (n : ℕ) :
    Integrable (fun x => (permitted P i x - radius x i) ^ n) μ := by
  refine integrable_pow_of_bound hP ((measurable_permitted hP i).sub
    ((continuous_apply i).comp continuous_radius).measurable) (B := k) ?_ n
  intro x hx
  change |permitted P i x - radius x i| ≤ (k : ℝ)
  have hr : radius x i ≤ permitted P i x := hP.le_width hx i
  rw [abs_of_nonneg (sub_nonneg.mpr hr)]
  exact (sub_le_self _ (radius_nonneg x i)).trans (permitted_bounds hP h1 i hx).2

/-- On an admissible body normalized at one, all powers of the radius minus one are integrable. -/
theorem integrable_radius_pow (hP : Admissible P) (h1 : AtOne P) (i : Fin k) (n : ℕ) :
    Integrable (fun x => (radius x i - 1) ^ n) μ := by
  refine integrable_pow_of_bound hP (((continuous_apply i).comp continuous_radius).measurable.sub
    measurable_const) (B := k + 1) ?_ n
  intro x hx
  obtain ⟨h₀, hu⟩ := radius_bounds hP h1 i hx
  change |radius x i - 1| ≤ (k : ℝ) + 1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For admissible `P` normalized at one, all powers of the permitted radius minus one
are integrable under uniform volume. -/
theorem integrable_permitted_pow (hP : Admissible P) (h1 : AtOne P) (i : Fin k) (n : ℕ) :
    Integrable (fun x => (permitted P i x - 1) ^ n) μ := by
  refine integrable_pow_of_bound hP ((measurable_permitted hP i).sub measurable_const)
    (B := k + 1) ?_ n
  intro x hx
  obtain ⟨h₀, hu⟩ := permitted_bounds hP h1 i hx
  change |permitted P i x - 1| ≤ (k : ℝ) + 1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma fraction_deficit_sq (hP : Admissible P) (hd : 0 < d) (i : Fin k) :
    (∫ x, (1 - fraction P i x) ^ 2 ∂μ) = 2 / (((d : ℝ) + 1) * (d + 2)) := by
  let _ := Independent.uniform_probability hP (equal k d)
  have hi : 0 < equal k d i := hd
  have ht := Prior.fraction_memLp hP hi
  have hf := ht.integrable (by norm_num)
  have hs : Integrable (fun x => 1 - 2 * fraction P i x) μ :=
    (integrable_const 1).sub (hf.const_mul 2)
  calc
    _ = ∫ x, (1 - 2 * fraction P i x) + fraction P i x ^ 2 ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      ring
    _ = _ := by
      rw [integral_add hs ht.integrable_sq,
        integral_sub (integrable_const 1) (hf.const_mul 2), integral_const_mul,
        integral_const, probReal_univ, one_smul, Prior.mean_fraction hP hi,
        Prior.moment_fraction hP hi (by decide : 0 < 2), Nat.cast_ofNat]
      unfold equal
      field_simp
      ring

/-- For admissible `P` normalized at one and positive equal sizes, the mean squared gap
is at most `2 k² / d²`. -/
theorem gap_sq_le (hP : Admissible P) (h1 : AtOne P) (hd : 0 < d) (i : Fin k) :
    (∫ x, (permitted P i x - radius x i) ^ 2 ∂μ) ≤ 2 * (k : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
  let _ := Independent.uniform_probability hP (equal k d)
  have ht := Prior.fraction_memLp hP (show 0 < equal k d i from hd)
  have hg : Integrable (fun x => (1 - fraction P i x) ^ 2) μ :=
    ((memLp_const (1 : ℝ)).sub ht).integrable_sq
  calc
    _ ≤ ∫ x, (k : ℝ) ^ 2 * (1 - fraction P i x) ^ 2 ∂μ := by
      refine integral_mono_ae (integrable_gap_pow hP h1 i 2) (hg.const_mul _) ?_
      filter_upwards [hP.ae_body (equal k d)] with x hx
      obtain ⟨h₀, hu⟩ := permitted_bounds hP h1 i hx
      rw [radius_eq_mul hP hx i, ← mul_one_sub, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ hu 2) (sq_nonneg _)
    _ = 2 * (k : ℝ) ^ 2 / (((d : ℝ) + 1) * (d + 2)) := by
      rw [integral_const_mul, fraction_deficit_sq hP hd, ← mul_div_assoc, mul_comm]
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) d])

/-- For admissible `P` normalized at one and positive equal sizes, the scaled fourth
moment of the gap is bounded by `2 k⁴`. -/
theorem gap_fourth_le (hP : Admissible P) (h1 : AtOne P) (hd : 0 < d) (i : Fin k) :
    (d : ℝ) ^ 2 * (∫ x, (permitted P i x - radius x i) ^ 4 ∂μ) ≤ 2 * (k : ℝ) ^ 4 := by
  have hi := integrable_gap_pow (d := d) hP h1 i 2
  have hcomp : (∫ x, (permitted P i x - radius x i) ^ 4 ∂μ) ≤
      ∫ x, (k : ℝ) ^ 2 * (permitted P i x - radius x i) ^ 2 ∂μ := by
    refine integral_mono_ae (integrable_gap_pow hP h1 i 4) (hi.const_mul _) ?_
    filter_upwards [hP.ae_body (equal k d)] with x hx
    have hl : radius x i ≤ permitted P i x := hP.le_width hx i
    have hu := (sub_le_self (permitted P i x) (radius_nonneg x i)).trans
      (permitted_bounds hP h1 i hx).2
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hl) hu 2)
      (sq_nonneg _)
  rw [integral_const_mul] at hcomp
  refine (mul_le_mul_of_nonneg_left (hcomp.trans (mul_le_mul_of_nonneg_left
    (gap_sq_le hP h1 hd i) (sq_nonneg _))) (sq_nonneg (d : ℝ))).trans_eq ?_
  field_simp

/-- For admissible `P` normalized at one and positive equal sizes, the sum of the
mean permitted radii exceeds `k` by at most `k / d`. -/
theorem sum_meanWidth_sub_one_le (hP : Admissible P) (h1 : AtOne P) (hd : 0 < d) :
    (∑ i, (meanWidth P (equal k d) i - 1)) ≤ (k : ℝ) / d := by
  have hm (i : Fin k) : (∫ x, radius x i ∂μ) =
      meanWidth P (equal k d) i * ((d : ℝ) / (d + 1)) :=
    Prior.mean_radius hP (show 0 < equal k d i from hd)
  have hs := Normalizer.sum_mean_radius_le hP h1 hd
  simp_rw [hm] at hs
  rw [← Finset.sum_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hs
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, le_div_iff₀ (by positivity)]
  linarith only [hs]

/-- Fourth moment constant for actual radii when `d ≥ 2`. -/
def radiusFourthBound (k : ℕ) : ℝ := (4 * ((k : ℝ) + 1)) ^ 2 * 17 * 2 ^ k

/-- At positive weight use the quadratic log deficit, then absorb its square by contracting
toward one. On the zero-weight boundary the estimate holds directly. -/
private lemma weighted_fourth_le (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d)
    (i : Fin k) {r : Radii k} (hr : r ∈ P) :
    w r * ((d : ℝ) ^ 2 * (r i - 1) ^ 4) ≤
      (4 * ((k : ℝ) + 1)) ^ 2 * 17 * w (Leverage.halfway 1 r) := by
  have hw : 0 ≤ w r := Leverage.weight_nonneg (hP.nonneg _ hr)
  have ha : 0 ≤ w (Leverage.halfway 1 r) :=
    Leverage.weight_nonneg (hP.nonneg _ (Leverage.halfway_mem hP h1.1 hr))
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    positivity
  let A := 4 * ((k : ℝ) + 1)
  let H := -Real.log (w r)
  have hsqrt : Real.sqrt (w r) ≤ w (Leverage.halfway 1 r) := by
    refine Real.sqrt_le_iff.mpr ⟨ha, ?_⟩
    have h := Leverage.weight_halfway (d := d) (hP.nonneg _ h1.1) (hP.nonneg _ hr)
    rwa [show w 1 = 1 by simp [RadialLaw.weight], mul_one] at h
  have hcost : w r * (1 + H ^ 2) ≤ 17 * w (Leverage.halfway 1 r) :=
    (FaceScale.weight_log_sq hw (Leverage.weight_le_one hP h1 hr)).trans
      (mul_le_mul_of_nonneg_left hsqrt (by norm_num))
  have hcoord : |r i - 1| ≤ ‖r - 1‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm (r - 1) i
  have hs : (d : ℝ) * (r i - 1) ^ 2 ≤ A * H := by
    have hi := pow_le_pow_left₀ (abs_nonneg _) hcoord 2
    rw [sq_abs] at hi
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < d)).mp
      (hi.trans (FaceScale.geometry hP h1 hd hr hp).2.2)
  have h4 : (d : ℝ) ^ 2 * (r i - 1) ^ 4 ≤ A ^ 2 * (1 + H ^ 2) := by
    calc
      _ = ((d : ℝ) * (r i - 1) ^ 2) ^ 2 := by ring
      _ ≤ (A * H) ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)
  calc
    _ ≤ w r * (A ^ 2 * (1 + H ^ 2)) := mul_le_mul_of_nonneg_left h4 hw
    _ = A ^ 2 * (w r * (1 + H ^ 2)) := mul_left_comm _ _ _
    _ ≤ A ^ 2 * (17 * w (Leverage.halfway 1 r)) :=
      mul_le_mul_of_nonneg_left hcost (sq_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

/-- For admissible `P` normalized at one and equal sizes `d ≥ 2`, the fourth moment
of the actual radius about one, multiplied by `d²`, is bounded in terms of `k`. -/
theorem radius_fourth_le (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d) (i : Fin k) :
    (d : ℝ) ^ 2 * (∫ x, (radius x i - 1) ^ 4 ∂μ) ≤ radiusFourthBound k := by
  have hm : ∀ j, 0 < equal k d j := fun _ => show 0 < d by omega
  let f := fun r : Radii k => (d : ℝ) ^ 2 * (r i - 1) ^ 4
  have hf : Continuous f := by unfold f; fun_prop
  have hw : Continuous w := by unfold RadialLaw.weight; fun_prop
  have hc : Continuous (Leverage.halfway (1 : Radii k)) := by
    unfold Leverage.halfway
    fun_prop
  rw [← integral_const_mul, RadialLaw.integral_uniform_weight hm hP hf.measurable,
    div_le_iff₀ (RadialLaw.integral_weight_pos hm hP)]
  calc
    _ ≤ ∫ r in P, (4 * ((k : ℝ) + 1)) ^ 2 * 17 * w (Leverage.halfway 1 r) := by
      exact setIntegral_mono_on ((hw.mul hf).continuousOn.integrableOn_compact hP.compact)
        ((continuous_const.mul (hw.comp hc)).continuousOn.integrableOn_compact hP.compact)
        hP.compact.measurableSet (fun _ hr => weighted_fourth_le hP h1 hd i hr)
    _ ≤ _ := by
      rw [integral_const_mul, radiusFourthBound, mul_assoc _ (2 ^ k : ℝ)]
      exact mul_le_mul_of_nonneg_left (Leverage.integral_halfway_le hP h1.1 hw
        (fun r hr => Leverage.weight_nonneg (hP.nonneg r hr))) (by positivity)

/-- Fourth moment constant for permitted radii when `d ≥ 2`. -/
def permittedFourthBound (k : ℕ) : ℝ := 8 * (2 * (k : ℝ) ^ 4 + radiusFourthBound k)

private lemma fourth_add_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have hs : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by linarith [sq_nonneg (a - b)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) hs 2, sq_nonneg (a ^ 2 - b ^ 2)]

/-- For admissible `P` normalized at one and equal sizes `d ≥ 2`, transfer the fourth
moment bound from the actual radius to the permitted radius. -/
theorem permitted_fourth_le (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d) (i : Fin k) :
    (d : ℝ) ^ 2 * (∫ x, (permitted P i x - 1) ^ 4 ∂μ) ≤ permittedFourthBound k := by
  have hg := integrable_gap_pow (d := d) hP h1 i 4
  have hr := integrable_radius_pow (d := d) hP h1 i 4
  have hcomp : (∫ x, (permitted P i x - 1) ^ 4 ∂μ) ≤
      ∫ x, 8 * ((permitted P i x - radius x i) ^ 4 + (radius x i - 1) ^ 4) ∂μ := by
    refine integral_mono (integrable_permitted_pow hP h1 i 4) ((hg.add hr).const_mul 8) ?_
    intro x
    simpa only [sub_add_sub_cancel] using
      fourth_add_le (permitted P i x - radius x i) (radius x i - 1)
  rw [integral_const_mul, integral_add hg hr] at hcomp
  refine (mul_le_mul_of_nonneg_left hcomp (sq_nonneg (d : ℝ))).trans ?_
  rw [mul_left_comm, mul_add, permittedFourthBound]
  exact mul_le_mul_of_nonneg_left (add_le_add (gap_fourth_le hP h1 (by omega) i)
    (radius_fourth_le hP h1 hd i)) (by norm_num)

private lemma scaled_second_le {f : Point (equal k d) → ℝ} {C : ℝ}
    (hP : Admissible P) (hs : Integrable (fun x => f x ^ 2) μ)
    (h4 : Integrable (fun x => f x ^ 4) μ)
    (hb : (d : ℝ) ^ 2 * (∫ x, f x ^ 4 ∂μ) ≤ C) :
    (d : ℝ) * (∫ x, f x ^ 2 ∂μ) ≤ Real.sqrt C := by
  let _ := Independent.uniform_probability hP (equal k d)
  have hl : MemLp (fun x => f x ^ 2) 2 μ := by
    apply (memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mpr
    simpa only [← pow_mul] using h4
  have hv := ProbabilityTheory.variance_nonneg (fun x => f x ^ 2) μ
  rw [ProbabilityTheory.variance_eq_sub hl] at hv
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left ?_ (sq_nonneg (d : ℝ))).trans hb
  simpa only [Pi.pow_apply, ← pow_mul] using sub_nonneg.mp hv

/-- For admissible `P` normalized at one and equal sizes `d ≥ 2`, bound the actual
radius second moment about one on the `d` scale. -/
theorem radius_sq_le (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d) (i : Fin k) :
    (d : ℝ) * (∫ x, (radius x i - 1) ^ 2 ∂μ) ≤ Real.sqrt (radiusFourthBound k) :=
  scaled_second_le (f := fun x => radius x i - 1) hP (integrable_radius_pow hP h1 i 2)
    (integrable_radius_pow hP h1 i 4) (radius_fourth_le hP h1 hd i)

/-- For admissible `P` normalized at one and equal sizes `d ≥ 2`, bound the permitted
radius second moment about one on the `d` scale. -/
theorem permitted_sq_le (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d) (i : Fin k) :
    (d : ℝ) * (∫ x, (permitted P i x - 1) ^ 2 ∂μ) ≤ Real.sqrt (permittedFourthBound k) :=
  scaled_second_le (f := fun x => permitted P i x - 1) hP (integrable_permitted_pow hP h1 i 2)
    (integrable_permitted_pow hP h1 i 4) (permitted_fourth_le hP h1 hd i)

/-- With `k` fixed, the scaled second moment of each radius is uniformly bounded
over equal sizes `d ≥ 4` and admissible regions normalized at one. -/
theorem uniform_radius_sq (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 4 ≤ d → ∀ P : Set (Radii k), Admissible P → AtOne P →
      ∀ i : Fin k, (d : ℝ) *
        (∫ x, (radius x i - 1) ^ 2 ∂uniform (body P (equal k d))) ≤ C :=
  ⟨Real.sqrt (radiusFourthBound k), by unfold radiusFourthBound; positivity,
    fun _ _ _ hP h1 i => radius_sq_le hP h1 (by omega) i⟩

/-- With `k` fixed, the scaled fourth moment of each radius is uniformly bounded
over equal sizes `d ≥ 4` and admissible regions normalized at one. -/
theorem uniform_radius_fourth (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 4 ≤ d → ∀ P : Set (Radii k), Admissible P → AtOne P →
      ∀ i : Fin k, (d : ℝ) ^ 2 *
        (∫ x, (radius x i - 1) ^ 4 ∂uniform (body P (equal k d))) ≤ C :=
  ⟨radiusFourthBound k, by unfold radiusFourthBound; positivity,
    fun _ _ _ hP h1 i => radius_fourth_le hP h1 (by omega) i⟩

/-- With `k` fixed, the scaled second moment of each permitted radius is uniformly
bounded over equal sizes `d ≥ 4` and admissible regions normalized at one. -/
theorem uniform_permitted_sq (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 4 ≤ d → ∀ P : Set (Radii k), Admissible P → AtOne P →
      ∀ i : Fin k, (d : ℝ) *
        (∫ x, (permitted P i x - 1) ^ 2 ∂uniform (body P (equal k d))) ≤ C :=
  ⟨Real.sqrt (permittedFourthBound k), by unfold permittedFourthBound radiusFourthBound; positivity,
    fun _ _ _ hP h1 i => permitted_sq_le hP h1 (by omega) i⟩

/-- With `k` fixed, the scaled fourth moment of each permitted radius is uniformly
bounded over equal sizes `d ≥ 4` and admissible regions normalized at one. -/
theorem uniform_permitted_fourth (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 4 ≤ d → ∀ P : Set (Radii k), Admissible P → AtOne P →
      ∀ i : Fin k, (d : ℝ) ^ 2 *
        (∫ x, (permitted P i x - 1) ^ 4 ∂uniform (body P (equal k d))) ≤ C :=
  ⟨permittedFourthBound k, by unfold permittedFourthBound radiusFourthBound; positivity,
    fun _ _ _ hP h1 i => permitted_fourth_le hP h1 (by omega) i⟩

end BlockMax.FixedMoments
