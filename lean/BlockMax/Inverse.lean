-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

namespace BlockMax.Inverse

/-! # Inverting the conditional exceedance probability

The parameters `m`, `q` and `l` are the block size, the observation count
and their sum. The lower log slope makes the density increasing, so the
mass above each point is bounded by the endpoint density times the
remaining length. Integrating this inequality gives `directinverse`.
The inverse clips its input to the central probability range.
-/

open Set

/-- The unnormalized rate density, used for nonnegative arguments. -/
def weight (m q l x : ℝ) : ℝ := x ^ (m + q - 1) * Real.exp (-l * x)

/-- Total unnormalized mass below the cutoff. -/
def mass (m q l B : ℝ) : ℝ := ∫ x in (0 : ℝ)..B, weight m q l x

/-- Unnormalized mass weighted by the probability of exceeding one. -/
def numerator (m q l B : ℝ) : ℝ := ∫ x in (0 : ℝ)..B, Real.exp (-x) * weight m q l x

/-- Conditional probability that the next observation exceeds one. -/
def prob (m q l B : ℝ) : ℝ := numerator m q l B / mass m q l B

variable {m q l δ B x : ℝ}

/-- The density is positive at every positive rate. -/
theorem weight_pos (hx : 0 < x) : 0 < weight m q l x :=
  mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)

/-- For nonnegative exponent the density is continuous, including at zero. -/
theorem weight_continuous (hp : 0 ≤ m + q - 1) : Continuous (weight m q l) :=
  (continuous_id.rpow_const (fun _ => Or.inr hp)).mul
    (continuous_const.mul continuous_id).rexp

/-- A nonnegative exponent and positive cutoff give positive normalizing mass. -/
theorem mass_pos (hp : 0 ≤ m + q - 1) (hB : 0 < B) : 0 < mass m q l B :=
  intervalIntegral.integral_pos hB (weight_continuous hp).continuousOn
    (fun _ hx => (weight_pos hx.1).le) ⟨B, right_mem_Icc.mpr hB.le, weight_pos hB⟩

/-- At a positive cutoff and nonnegative exponent the quotient lies strictly
between zero and one. -/
theorem prob_mem_Ioo (hp : 0 ≤ m + q - 1) (hB : 0 < B) :
    prob m q l B ∈ Ioo (0 : ℝ) 1 := by
  have hc := weight_continuous (l := l) hp
  have hg : Continuous (fun t => Real.exp (-t) * weight m q l t) :=
    continuous_id.neg.rexp.mul hc
  have hlt (t : ℝ) (ht : 0 < t) : Real.exp (-t) * weight m q l t < weight m q l t :=
    mul_lt_of_lt_one_left (weight_pos ht) (Real.exp_lt_one_iff.mpr (by linarith))
  have hnum : 0 < numerator m q l B :=
    intervalIntegral.integral_pos hB hg.continuousOn
      (fun _ ht => (mul_pos (Real.exp_pos _) (weight_pos ht.1)).le)
      ⟨B, right_mem_Icc.mpr hB.le, mul_pos (Real.exp_pos _) (weight_pos hB)⟩
  have hmass := mass_pos (l := l) hp hB
  exact ⟨div_pos hnum hmass, (div_lt_one hmass).mpr
    (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hB
      hg.continuousOn hc.continuousOn (fun t ht => (hlt t ht.1).le)
      ⟨B, right_mem_Icc.mpr hB.le, hlt B hB⟩)⟩

/-- With nonnegative exponent the mass differentiates to the density. -/
theorem hasDerivAt_mass (hp : 0 ≤ m + q - 1) (x : ℝ) :
    HasDerivAt (mass m q l) (weight m q l x) x := by
  have hc := weight_continuous (l := l) hp
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- With nonnegative exponent the numerator differentiates to its integrand. -/
theorem hasDerivAt_numerator (hp : 0 ≤ m + q - 1) (x : ℝ) :
    HasDerivAt (numerator m q l) (Real.exp (-x) * weight m q l x) x := by
  have hc : Continuous (fun t => Real.exp (-t) * weight m q l t) :=
    continuous_id.neg.rexp.mul (weight_continuous hp)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Quotient rule for the exceedance probability at a positive cutoff. -/
theorem hasDerivAt_prob (hp : 0 ≤ m + q - 1) (hB : 0 < B) :
    HasDerivAt (prob m q l)
      (-(weight m q l B / mass m q l B * (prob m q l B - Real.exp (-B)))) B := by
  have hne := (mass_pos (l := l) hp hB).ne'
  convert! (hasDerivAt_numerator (l := l) hp B).fun_div (hasDerivAt_mass hp B) hne using 1
  unfold prob
  field_simp
  ring

/-- Derivative of the density in logarithmic slope form at a positive rate. -/
theorem hasDerivAt_weight (hx : 0 < x) :
    HasDerivAt (weight m q l) (((m + q - 1) / x - l) * weight m q l x) x := by
  have hd := (Real.hasDerivAt_rpow_const (p := m + q - 1) (Or.inl hx.ne')).mul
    (((hasDerivAt_id' x).const_mul (-l)).exp)
  convert! hd using 1
  rw [Real.rpow_sub_one hx.ne']
  unfold weight
  ring

/-- The log density has the indicated derivative at every positive rate. -/
theorem hasDerivAt_log_weight (hx : 0 < x) :
    HasDerivAt (fun t => Real.log (weight m q l t)) ((m + q - 1) / x - l) x := by
  have hn := (weight_pos (m := m) (q := q) (l := l) hx).ne'
  simpa only [mul_div_cancel_right₀ _ hn] using (hasDerivAt_weight hx).log hn

/-- The central cutoff and the bounds on count and sum give the lower log slope. -/
theorem logSlope_lower (hm : 8 ≤ m) (hq : 0 ≤ q) (hδ : δ ≤ 1 / 8)
    (hqd : q * δ ≤ m / 32) (hl : |l - q| ≤ m / 8) (hB : |B - 1| ≤ δ)
    (hx : 0 < x) (hxB : x ≤ B) :
    m / 2 ≤ (m + q - 1) / x - l := by
  have hxm : x ≤ 1 + δ := by linarith [(abs_le.mp hB).2]
  rw [le_sub_iff_add_le, le_div_iff₀ hx]
  linarith only [hm, hqd, mul_le_mul_of_nonneg_right (abs_le.mp hl).2 hx.le,
    mul_le_mul_of_nonneg_left hxm hq,
    mul_le_mul_of_nonneg_left (show x ≤ 9 / 8 by linarith) (show 0 ≤ m by linarith)]

/-- Positive log slope makes the density strictly increasing up to the central cutoff. -/
theorem weight_strictMonoOn (hm : 8 ≤ m) (hq : 0 ≤ q) (hδ : δ ≤ 1 / 8)
    (hqd : q * δ ≤ m / 32) (hl : |l - q| ≤ m / 8) (hB : |B - 1| ≤ δ) :
    StrictMonoOn (weight m q l) (Icc 0 B) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (weight_continuous (by linarith)).continuousOn ?_
  rw [interior_Icc]
  intro x hx
  rw [(hasDerivAt_weight hx.1).deriv]
  exact mul_pos (lt_of_lt_of_le (by linarith) (logSlope_lower hm hq hδ hqd hl hB hx.1 hx.2.le))
    (weight_pos hx.1)

/-- The mass between two cutoffs is bounded by its length times the final density. -/
theorem mass_sub_le (hp : 0 ≤ m + q - 1) (hw : MonotoneOn (weight m q l) (Icc 0 B))
    (hx : x ∈ Icc 0 B) :
    mass m q l B - mass m q l x ≤ weight m q l B * (B - x) := by
  have hd : Differentiable ℝ (mass m q l) := fun t => (hasDerivAt_mass hp t).differentiableAt
  have hb : B ∈ Icc 0 B := right_mem_Icc.mpr (hx.1.trans hx.2)
  refine (convex_Icc 0 B).image_sub_le_mul_sub_of_deriv_le hd.continuous.continuousOn
    hd.differentiableOn ?_ x hx B hb hx.2
  intro t ht
  rw [(hasDerivAt_mass hp t).deriv]
  exact hw (interior_subset ht) hb (interior_subset ht : t ∈ Icc 0 B).2

/-- The tangent line to the exponential at the cutoff bounds the payoff gap. -/
theorem exp_gap (x B : ℝ) :
    Real.exp (-B) * (B - x) ≤ Real.exp (-x) - Real.exp (-B) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (B - x)) (Real.exp_pos (-B)).le
  rw [← Real.exp_add, show -B + (B - x) = -x by ring] at h
  linarith

/-- For a nondecreasing density the remaining mass controls the pointwise payoff gap. -/
theorem mass_sub_mul_exp_le (hp : 0 ≤ m + q - 1)
    (hw : MonotoneOn (weight m q l) (Icc 0 B)) (hx : x ∈ Icc 0 B) (hB : 0 < B) :
    Real.exp (-B) * (mass m q l B - mass m q l x) ≤
      weight m q l B * (Real.exp (-x) - Real.exp (-B)) := by
  calc
    _ ≤ Real.exp (-B) * (weight m q l B * (B - x)) :=
      mul_le_mul_of_nonneg_left (mass_sub_le hp hw hx) (Real.exp_pos _).le
    _ = weight m q l B * (Real.exp (-B) * (B - x)) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_gap x B) (weight_pos hB).le

/-- The normalization integral vanishes at cutoff zero. -/
@[simp] theorem mass_zero : mass m q l 0 = 0 := by simp [mass]

/-- The weighted integral vanishes at cutoff zero. -/
@[simp] theorem numerator_zero : numerator m q l 0 = 0 := by simp [numerator]

/-- Integrate the pointwise gap against the density. The remaining mass has
derivative minus the density, so its square supplies the antiderivative. -/
theorem integrated_gap (hp : 0 ≤ m + q - 1) (hB : 0 < B)
    (hw : MonotoneOn (weight m q l) (Icc 0 B)) :
    Real.exp (-B) / 2 * mass m q l B ^ 2 ≤
      weight m q l B * (numerator m q l B - Real.exp (-B) * mass m q l B) := by
  let H (t : ℝ) := weight m q l B * (numerator m q l t - Real.exp (-B) * mass m q l t)
    + Real.exp (-B) / 2 * (mass m q l B - mass m q l t) ^ 2
  let D (t : ℝ) := (weight m q l B * (Real.exp (-t) - Real.exp (-B))
    - Real.exp (-B) * (mass m q l B - mass m q l t)) * weight m q l t
  have hd (t : ℝ) : HasDerivAt H (D t) t := by
    have hM := hasDerivAt_mass (l := l) hp t
    have hN := hasDerivAt_numerator (l := l) hp t
    convert! ((hN.sub (hM.const_mul (Real.exp (-B)))).const_mul (weight m q l B)).add
      (((hM.const_sub (mass m q l B)).pow 2).const_mul (Real.exp (-B) / 2)) using 1
    unfold D
    ring
  have hmono : MonotoneOn H (Icc 0 B) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) ?_
    rw [interior_Icc]
    intro t ht
    exact mul_nonneg (sub_nonneg.mpr (mass_sub_mul_exp_le hp hw (Ioo_subset_Icc_self ht) hB))
      (weight_pos ht.1).le
  simpa [H] using hmono (left_mem_Icc.mpr hB.le) (right_mem_Icc.mpr hB.le) hB.le

/-- The exact negative derivative formula holds at every positive cutoff
when the density exponent is nonnegative. -/
theorem neg_deriv_prob_eq (hp : 0 ≤ m + q - 1) (hB : 0 < B) :
    -deriv (prob m q l) B =
      weight m q l B / mass m q l B * (prob m q l B - Real.exp (-B)) := by
  rw [(hasDerivAt_prob hp hB).deriv, neg_neg]

/-- A nondecreasing density with nonnegative exponent gives a pointwise lower bound. -/
theorem neg_deriv_prob_ge (hp : 0 ≤ m + q - 1) (hB : 0 < B)
    (hw : MonotoneOn (weight m q l) (Icc 0 B)) :
    Real.exp (-B) / 2 ≤ -deriv (prob m q l) B := by
  have hm := mass_pos (l := l) hp hB
  rw [neg_deriv_prob_eq hp hB]
  calc
    _ ≤ weight m q l B * (numerator m q l B - Real.exp (-B) * mass m q l B) /
        mass m q l B ^ 2 :=
      (le_div_iff₀ (pow_pos hm 2)).mpr (integrated_gap hp hB hw)
    _ = _ := by
      unfold prob
      field_simp

/-- Section 2, direct inverse estimate. Here `q` is the observation count,
`l` the sum, and `B` lies in the central interval of radius `δ`. -/
theorem directinverse (hm : 8 ≤ m) (hq : 0 ≤ q) (hδ : δ ≤ 1 / 8)
    (hqd : q * δ ≤ m / 32) (hl : |l - q| ≤ m / 8) (hB : |B - 1| ≤ δ) :
    -deriv (prob m q l) B =
      weight m q l B / mass m q l B * (prob m q l B - Real.exp (-B)) ∧
    Real.exp (-2) / 2 ≤ -deriv (prob m q l) B := by
  have hp : 0 ≤ m + q - 1 := by linarith
  have hb : 0 < B := by linarith [(abs_le.mp hB).1]
  refine ⟨neg_deriv_prob_eq hp hb, le_trans ?_ (neg_deriv_prob_ge hp hb
    (weight_strictMonoOn hm hq hδ hqd hl hB).monotoneOn)⟩
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hB).2])) (by norm_num)

/-- The central interval expressed as an absolute deviation condition. -/
theorem mem_central_iff : B ∈ Icc (1 - δ) (1 + δ) ↔ |B - 1| ≤ δ := by
  rw [mem_Icc, abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

section Central

variable (hm : 8 ≤ m) (hq : 0 ≤ q) (hδ : δ ≤ 1 / 8)
  (hqd : q * δ ≤ m / 32) (hl : |l - q| ≤ m / 8)

include hm hq hδ in
/-- The quotient is differentiable at all central cutoffs, including the endpoints. -/
theorem prob_differentiableAt (hx : x ∈ Icc (1 - δ) (1 + δ)) :
    DifferentiableAt ℝ (prob m q l) x :=
  (hasDerivAt_prob (by linarith) (by linarith [hx.1])).differentiableAt

include hm hq hδ hqd hl

/-- On the central interval every decreasing secant has the same lower bound
on its magnitude as the negative derivative. -/
theorem prob_sub_ge {y : ℝ} (hx : x ∈ Icc (1 - δ) (1 + δ))
    (hy : y ∈ Icc (1 - δ) (1 + δ)) (hxy : x ≤ y) :
    Real.exp (-2) / 2 * (y - x) ≤ prob m q l x - prob m q l y := by
  have hd : DifferentiableOn ℝ (prob m q l) (Icc (1 - δ) (1 + δ)) :=
    fun _ ht => (prob_differentiableAt hm hq hδ ht).differentiableWithinAt
  have hub (t : ℝ) (ht : t ∈ interior (Icc (1 - δ) (1 + δ))) :
      deriv (prob m q l) t ≤ -(Real.exp (-2) / 2) :=
    le_neg.mpr (directinverse hm hq hδ hqd hl (mem_central_iff.mp (interior_subset ht))).2
  have h := (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le hd.continuousOn
    (hd.mono interior_subset) hub x hx y hy hxy
  linarith

/-- Under the count and sum bounds the central probability is strictly decreasing. -/
theorem prob_strictAntiOn : StrictAntiOn (prob m q l) (Icc (1 - δ) (1 + δ)) := by
  intro x hx y hy hxy
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos (by positivity) (sub_pos.mpr hxy))
    (prob_sub_ge hm hq hδ hqd hl hx hy hxy.le))

/-- Central cutoffs differ by at most twice exp(2) times the probability difference. -/
theorem central_dist_le {y : ℝ} (hx : x ∈ Icc (1 - δ) (1 + δ))
    (hy : y ∈ Icc (1 - δ) (1 + δ)) :
    dist x y ≤ 2 * Real.exp 2 * dist (prob m q l x) (prob m q l y) := by
  have haux {u v : ℝ} (hu : u ∈ Icc (1 - δ) (1 + δ)) (hv : v ∈ Icc (1 - δ) (1 + δ))
      (huv : u ≤ v) :
      dist u v ≤ 2 * Real.exp 2 * dist (prob m q l u) (prob m q l v) := by
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
    have h := (prob_sub_ge hm hq hδ hqd hl hu hv huv).trans (le_abs_self _)
    rw [Real.exp_neg] at h
    have he := Real.exp_pos 2
    field_simp at h
    linarith
  rcases le_total x y with h | h
  · exact haux hx hy h
  · rw [dist_comm, dist_comm (prob m q l x)]
    exact haux hy hx h

end Central

/-- Restrict a proposed probability to the range between the two endpoint values. -/
def clipProb (m q l δ u : ℝ) : ℝ :=
  max (min u (prob m q l (1 - δ))) (prob m q l (1 + δ))

/-- Invert on the central interval after clipping the probability at both ends. -/
def inverse (m q l δ u : ℝ) : ℝ :=
  Function.invFunOn (prob m q l) (Icc (1 - δ) (1 + δ)) (clipProb m q l δ u)

/-- Endpoint clipping does not increase distances. -/
theorem clipProb_lipschitz : LipschitzWith 1 (clipProb m q l δ) :=
  (LipschitzWith.id.min_const _).max_const _

section Inverse

variable (hm : 8 ≤ m) (hq : 0 ≤ q) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 8)
  (hqd : q * δ ≤ m / 32) (hl : |l - q| ≤ m / 8)

include hm hq hδ₀ hδ hqd hl

/-- For nonnegative central radius, the extended inverse always lands in the
central interval and realizes the clipped probability. -/
theorem inverse_spec (u : ℝ) :
    inverse m q l δ u ∈ Icc (1 - δ) (1 + δ) ∧
      prob m q l (inverse m q l δ u) = clipProb m q l δ u := by
  have hab : 1 - δ ≤ 1 + δ := by linarith
  have hc : ContinuousOn (prob m q l) (Icc (1 - δ) (1 + δ)) :=
    fun _ ht => (prob_differentiableAt hm hq hδ ht).continuousAt.continuousWithinAt
  have hend := (prob_strictAntiOn hm hq hδ hqd hl).antitoneOn
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  apply Function.invFunOn_pos
  exact intermediate_value_Icc' hab hc
    ⟨le_max_right _ _, max_le (min_le_right _ _) hend⟩

/-- At a probability below the range the inverse takes the right endpoint. -/
theorem inverse_eq_right {u : ℝ} (hu : u ≤ prob m q l (1 + δ)) :
    inverse m q l δ u = 1 + δ := by
  obtain ⟨hx, he⟩ := inverse_spec hm hq hδ₀ hδ hqd hl u
  apply (prob_strictAntiOn hm hq hδ hqd hl).injOn hx (right_mem_Icc.mpr (by linarith))
  exact he.trans (max_eq_right ((min_le_left _ _).trans hu))

/-- At a probability above the range the inverse takes the left endpoint. -/
theorem inverse_eq_left {u : ℝ} (hu : prob m q l (1 - δ) ≤ u) :
    inverse m q l δ u = 1 - δ := by
  have hab : 1 - δ ≤ 1 + δ := by linarith
  have ha := prob_strictAntiOn hm hq hδ hqd hl
  obtain ⟨hx, he⟩ := inverse_spec hm hq hδ₀ hδ hqd hl u
  apply ha.injOn hx (left_mem_Icc.mpr hab)
  rw [he, clipProb, min_eq_right hu,
    max_eq_left (ha.antitoneOn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)]

/-- On the full central interval, including its endpoints, inversion is exact. -/
theorem inverse_prob (hB : |B - 1| ≤ δ) :
    inverse m q l δ (prob m q l B) = B := by
  have hmem := mem_central_iff.mpr hB
  have hab : 1 - δ ≤ 1 + δ := hmem.1.trans hmem.2
  have ha := prob_strictAntiOn hm hq hδ hqd hl
  obtain ⟨hx, he⟩ := inverse_spec hm hq hδ₀ hδ hqd hl (prob m q l B)
  apply ha.injOn hx hmem
  rw [he, clipProb, min_eq_left (ha.antitoneOn (left_mem_Icc.mpr hab) hmem hmem.1),
    max_eq_left (ha.antitoneOn hmem (right_mem_Icc.mpr hab) hmem.2)]

/-- The inverse with constant endpoint values is globally Lipschitz, in
particular on the probability interval [0,1]. -/
theorem inverse_lipschitz :
    LipschitzWith (Real.toNNReal (2 * Real.exp 2)) (inverse m q l δ) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  obtain ⟨hu, hpu⟩ := inverse_spec hm hq hδ₀ hδ hqd hl u
  obtain ⟨hv, hpv⟩ := inverse_spec hm hq hδ₀ hδ hqd hl v
  have hd := central_dist_le hm hq hδ hqd hl hu hv
  rw [hpu, hpv] at hd
  rw [Real.coe_toNNReal _ (by positivity)]
  apply hd.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using (clipProb_lipschitz (m := m) (q := q) (l := l) (δ := δ)).dist_le_mul u v

/-- For central `B`, the squared prediction error is bounded by the squared
probability error times the square of the Lipschitz constant. -/
theorem inverse_sq_error_central (u : ℝ) (hB : |B - 1| ≤ δ) :
    (inverse m q l δ u - B) ^ 2 ≤ (2 * Real.exp 2) ^ 2 * (u - prob m q l B) ^ 2 := by
  have h := (inverse_lipschitz hm hq hδ₀ hδ hqd hl).dist_le_mul u (prob m q l B)
  rw [inverse_prob hm hq hδ₀ hδ hqd hl hB, Real.coe_toNNReal _ (by positivity),
    Real.dist_eq, Real.dist_eq] at h
  rw [← mul_pow, sq_le_sq, abs_mul, abs_of_pos (show 0 < 2 * Real.exp 2 by positivity)]
  exact h

/-- Outside the central interval the clipped inverse incurs squared error
at most four times the squared deviation from one, for any input. -/
theorem inverse_sq_error_tail (u : ℝ) (hB : δ ≤ |B - 1|) :
    (inverse m q l δ u - B) ^ 2 ≤ 4 * (B - 1) ^ 2 := by
  have h := mem_central_iff.mp (inverse_spec hm hq hδ₀ hδ hqd hl u).1
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← mul_pow, sq_le_sq, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (abs_sub_le (inverse m q l δ u) 1 B).trans ?_
  rw [abs_sub_comm 1 B]
  linarith

end Inverse

/-! ### Mass bounds on the scale 1/m

The upper log slope on the last 2/m uses 1/m ≤ δ, valid for the paper's
radius. The direct inverse estimate above works even for smaller radii. -/

/-- The paper's central radius covers the scale 1/m for every m ≥ 1. -/
theorem one_div_le_radius (hm : 1 ≤ m) : 1 / m ≤ m ^ (-(1 / 3) : ℝ) := by
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)

section MassBounds

variable (hm : 8 ≤ m) (hq : 0 ≤ q) (hδ : δ ≤ 1 / 8)
  (hqd : q * δ ≤ m / 32) (hl : |l - q| ≤ m / 8) (hB : |B - 1| ≤ δ)

include hm hq hδ hqd hl hB

/-- Integrating the lower log slope gives the total mass bound for central cutoffs. -/
theorem mass_le : mass m q l B ≤ 2 * weight m q l B / m := by
  have hp : 0 < m + q - 1 := by linarith
  have hb : 0 < B := by linarith [(abs_le.mp hB).1]
  let H (t : ℝ) := weight m q l t - m / 2 * mass m q l t
  have hc : Continuous (mass m q l) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_mass hp.le t).continuousAt
  have hmono : MonotoneOn H (Icc 0 B) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      ((weight_continuous hp.le).sub (continuous_const.mul hc)).continuousOn
      (f' := fun t => ((m + q - 1) / t - l) * weight m q l t - m / 2 * weight m q l t) ?_ ?_
    · rw [interior_Icc]
      intro t ht
      exact ((hasDerivAt_weight ht.1).sub
        ((hasDerivAt_mass hp.le t).const_mul (m / 2))).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
        (logSlope_lower hm hq hδ hqd hl hB ht.1 ht.2.le) (weight_pos ht.1).le)
  have h := hmono (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb.le
  have hzero : weight m q l 0 = 0 := by simp [weight, Real.zero_rpow hp.ne']
  simp only [H, hzero, mass_zero, mul_zero, sub_zero] at h
  rw [le_div_iff₀ (by linarith : 0 < m)]
  linarith

variable (hscale : 1 / m ≤ δ)

include hscale

/-- When the central radius covers 1/m, the log slope is at most 2m
throughout the final segment of length 2/m. -/
theorem logSlope_upper (hx : B - 2 / m ≤ x) :
    (m + q - 1) / x - l ≤ 2 * m := by
  rw [show 2 / m = 2 * (1 / m) by ring] at hx
  have hxδ : 1 - 3 * δ ≤ x := by linarith [(abs_le.mp hB).1]
  have hx₀ : 5 / 8 ≤ x := by linarith
  have hxp : 0 < x := by linarith
  rw [sub_le_iff_le_add, div_le_iff₀ hxp]
  linarith only [hm, hqd, mul_le_mul_of_nonneg_left hxδ hq,
    mul_le_mul_of_nonneg_right (abs_le.mp hl).1 hxp.le,
    mul_le_mul_of_nonneg_left hx₀ (show 0 ≤ m by linarith)]

/-- When 1/m ≤ δ, the density on the last 2/m is at least exp(-4)
times the endpoint density. -/
theorem weight_near_lower (hx : x ∈ Icc (B - 2 / m) B) :
    Real.exp (-4) * weight m q l B ≤ weight m q l x := by
  have hm₀ : 0 < m := by linarith
  have hb : 0 < B := by linarith [(abs_le.mp hB).1]
  have hx₀ : 0 < x := by
    have h2 : 2 / m ≤ 1 / 4 := by
      rw [div_le_iff₀ hm₀]
      linarith
    linarith [hx.1, (abs_le.mp hB).1]
  have hd : DifferentiableOn ℝ (fun t => Real.log (weight m q l t)) (Icc x B) :=
    fun _ ht =>
      (hasDerivAt_log_weight (hx₀.trans_le ht.1)).differentiableAt.differentiableWithinAt
  have hlog : Real.log (weight m q l B) - Real.log (weight m q l x) ≤ 2 * m * (B - x) := by
    refine (convex_Icc x B).image_sub_le_mul_sub_of_deriv_le hd.continuousOn
      (hd.mono interior_subset) ?_ x (left_mem_Icc.mpr hx.2) B (right_mem_Icc.mpr hx.2) hx.2
    intro t ht
    have hxt := (interior_subset ht : t ∈ Icc x B).1
    rw [(hasDerivAt_log_weight (hx₀.trans_le hxt)).deriv]
    exact logSlope_upper hm hq hδ hqd hl hB hscale (hx.1.trans hxt)
  have h4 : 2 * m * (B - x) ≤ 4 := by
    calc
      _ ≤ 2 * m * (2 / m) := mul_le_mul_of_nonneg_left (by linarith [hx.1]) (by positivity)
      _ = _ := by
        field_simp
        norm_num
  rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos _) (weight_pos hb)) (weight_pos hx₀),
    Real.log_mul (Real.exp_pos _).ne' (weight_pos hb).ne', Real.log_exp]
  linarith

/-- When 1/m ≤ δ, the strip from B-2/m to B-1/m has at least
exp(-4)/2 of the total mass. -/
theorem strip_mass_lower :
    Real.exp (-4) / 2 * mass m q l B ≤
      ∫ t in (B - 2 / m)..(B - 1 / m), weight m q l t := by
  have hm₀ : 0 < m := by linarith
  have hab : B - 2 / m ≤ B - 1 / m :=
    sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) hm₀.le) B
  have htop : B - 1 / m ≤ B := sub_le_self _ (by positivity)
  calc
    _ ≤ Real.exp (-4) / 2 * (2 * weight m q l B / m) :=
      mul_le_mul_of_nonneg_left (mass_le hm hq hδ hqd hl hB) (by positivity)
    _ = ∫ _t in (B - 2 / m)..(B - 1 / m), Real.exp (-4) * weight m q l B := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ _ := intervalIntegral.integral_mono_on hab intervalIntegrable_const
      ((weight_continuous (by linarith)).intervalIntegrable _ _)
      (fun _ ht => weight_near_lower hm hq hδ hqd hl hB hscale ⟨ht.1, ht.2.trans htop⟩)

end MassBounds

/-! ### Specialization to the batch count and central radius in Section 2 -/

/-- For m ≥ 32^12 and q ≤ m^(5/4), the radius m^(-1/3) satisfies the
scale and count hypotheses. The threshold ensures m^(1/12) ≥ 32. -/
theorem paper_scale_bounds (hm : 32 ^ 12 ≤ m) (hcount : q ≤ m ^ (5 / 4 : ℝ)) :
    8 ≤ m ∧ 1 / m ≤ m ^ (-(1 / 3) : ℝ) ∧ m ^ (-(1 / 3) : ℝ) ≤ 1 / 8 ∧
      q * m ^ (-(1 / 3) : ℝ) ≤ m / 32 := by
  have hm₁ : 1 ≤ m := by linarith
  have hm₀ : 0 < m := by linarith
  have hroot : 32 ≤ m ^ (1 / 12 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num) hm (show (0 : ℝ) ≤ 1 / 12 by norm_num)
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 32),
      show (↑(12 : ℕ) : ℝ) * (1 / 12) = 1 by norm_num, Real.rpow_one] at h
    exact h
  refine ⟨by linarith, one_div_le_radius hm₁, ?_, ?_⟩
  · have hthird : 8 ≤ m ^ (1 / 3 : ℝ) :=
      (show (8 : ℝ) ≤ 32 by norm_num).trans
        (hroot.trans (Real.rpow_le_rpow_of_exponent_le hm₁ (by norm_num)))
    rw [Real.rpow_neg hm₀.le, one_div (8 : ℝ)]
    exact inv_anti₀ (by norm_num) hthird
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 32)]
    calc
      _ ≤ m ^ (5 / 4 : ℝ) * m ^ (-(1 / 3) : ℝ) * m ^ (1 / 12 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcount (by positivity)) hroot
          (by norm_num) (by positivity)
      _ = m := by
        rw [← Real.rpow_add hm₀, ← Real.rpow_add hm₀,
          show (5 / 4 : ℝ) + -(1 / 3) + 1 / 12 = 1 by norm_num, Real.rpow_one]

/-- The derivative estimate for the paper's batch bound and central radius. -/
theorem paper_directinverse (hm : 32 ^ 12 ≤ m) (hq : 0 ≤ q)
    (hcount : q ≤ m ^ (5 / 4 : ℝ)) (hl : |l - q| ≤ m / 8)
    (hB : |B - 1| ≤ m ^ (-(1 / 3) : ℝ)) :
    -deriv (prob m q l) B =
      weight m q l B / mass m q l B * (prob m q l B - Real.exp (-B)) ∧
    Real.exp (-2) / 2 ≤ -deriv (prob m q l) B := by
  obtain ⟨hm₈, _, hδ, hqd⟩ := paper_scale_bounds hm hcount
  exact directinverse hm₈ hq hδ hqd hl hB

/-- The uniform inverse Lipschitz bound for the paper's batch bound and radius. -/
theorem paper_inverse_lipschitz (hm : 32 ^ 12 ≤ m) (hq : 0 ≤ q)
    (hcount : q ≤ m ^ (5 / 4 : ℝ)) (hl : |l - q| ≤ m / 8) :
    LipschitzWith (Real.toNNReal (2 * Real.exp 2)) (inverse m q l (m ^ (-(1 / 3) : ℝ))) := by
  obtain ⟨hm₈, _, hδ, hqd⟩ := paper_scale_bounds hm hcount
  have hm₀ : 0 < m := by linarith
  exact inverse_lipschitz hm₈ hq (by positivity) hδ hqd hl

end BlockMax.Inverse
