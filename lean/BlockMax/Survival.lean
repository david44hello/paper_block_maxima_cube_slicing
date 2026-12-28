-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Rigidity
public import BlockMax.Support.CubeLocal.Brunn.PDEFoundation.FunctionalInequalities.PrekopaLeindler.Induction

@[expose] public section
noncomputable section
namespace BlockMax.Survival

open Set MeasureTheory Filter
open scoped ENNReal

/-! ### Superlevel sets and volume -/

/-- Prékopa–Leindler for measurable sets of points with any finite coordinate type. -/
theorem volume_interpolate {ι : Type} [Fintype ι]
    {A B C : Set (ι → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (h : ∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) :
    volume A ^ a * volume B ^ b ≤ volume C := by
  classical
  obtain rfl : b = 1 - a := by linarith
  let e := MeasurableEquiv.arrowCongr' (Fintype.equivFin ι).symm (MeasurableEquiv.refl ℝ)
  have he : MeasurePreserving e volume volume :=
    volume_preserving_arrowCongr' _ _ (MeasurePreserving.id _)
  let F := fun (s : Set (ι → ℝ)) => s.indicator (1 : (ι → ℝ) → ℝ≥0∞) ∘ e
  have meas {s} (hs : MeasurableSet s) : Measurable (F s) :=
    (measurable_one.indicator hs).comp he.measurable
  have val {s} (hs : MeasurableSet s) : (∫⁻ x, F s x) = volume s :=
    (he.lintegral_comp' (measurable_one.indicator hs).aemeasurable).trans
      (lintegral_indicator_one hs)
  rw [← val hA, ← val hB, ← val hC]
  apply PDE.PrekopaLeindlerProof.ennreal_vec _ ha (by linarith)
    (meas hA) (meas hB) (meas hC)
  intro x y
  by_cases hx : e x ∈ A
  · by_cases hy : e y ∈ B
    · have hc : e (a • x + (1 - a) • y) ∈ C := h _ hx _ hy
      simp [F, hx, hy, hc]
    · simp [F, hy, ENNReal.zero_rpow_of_pos hb]
  · simp [F, hx, ENNReal.zero_rpow_of_pos ha]

variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

/-- The closed superlevel set includes the body constraint. -/
def level (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (t : ℝ) : Set (Point m) :=
  {x ∈ body P m | t ≤ permitted P i x}

/-- For admissible radii, every real threshold gives a compact set of body points. -/
theorem level_compact (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) (t : ℝ) :
    IsCompact (level P m i t) := by
  have eq : level P m i t =
      body P m ∩ (fun x => Function.update (radius x) i (max 0 t)) ⁻¹' P := by
    ext x
    refine and_congr_right fun hx => ?_
    have hr : radius x ∈ P := hx
    have hw : 0 ≤ width P i (radius x) := (radius_nonneg x i).trans (hP.le_width hr i)
    simp only [mem_preimage, hP.fiber_iff hr, mem_Icc, le_max_left, true_and,
      max_le_iff, hw, permitted]
  rw [eq]
  exact (hP.body_compact m).inter_right
    (hP.compact.isClosed.preimage (continuous_radius.update i continuous_const))

/-- Convexity and downward closure interpolate permitted widths at two body points. -/
theorem level_interpolate (hP : Admissible P) {i : Fin k} {s t a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {x y : Point m} (hx : x ∈ level P m i s) (hy : y ∈ level P m i t) :
    a • x + b • y ∈ level P m i (a * s + b * t) := by
  have hz := hP.body_convex m hx.1 hy.1 ha hb hab
  let w := a * permitted P i x + b * permitted P i y
  have hw : 0 ≤ w := add_nonneg
    (mul_nonneg ha ((radius_nonneg x i).trans (hP.le_width hx.1 i)))
    (mul_nonneg hb ((radius_nonneg y i).trans (hP.le_width hy.1 i)))
  refine ⟨hz, (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
    (mul_le_mul_of_nonneg_left hy.2 hb)).trans ?_⟩
  apply le_csSup (hP.bounded_fiber i _)
  change Function.update (radius (a • x + b • y)) i w ∈ P
  apply hP.down _ (hP.convex (hP.width_mem hx.1 i) (hP.width_mem hy.1 i) ha hb hab)
  · intro j
    by_cases h : j = i
    · subst j
      simpa using hw
    · rw [Function.update_of_ne h]
      exact radius_nonneg _ _
  · intro j
    by_cases h : j = i
    · subst j
      simp [w, permitted]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_of_ne h]
      let u := fun l : Fin (m j) => x ⟨j,l⟩
      let v := fun l : Fin (m j) => y ⟨j,l⟩
      change ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖
      simpa only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
        norm_add_le (a • u) (b • v)

/-- Superlevel sets of the permitted width on an admissible body are convex. -/
theorem level_convex (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) (t : ℝ) :
    Convex ℝ (level P m i t) := by
  intro x hx y hy a b ha hb hab
  simpa only [← add_mul, hab, one_mul] using level_interpolate hP ha hb hab hx hy

/-! ### Survival under the uniform law -/

/-- Survival at an inclusive threshold under the original uniform body law. -/
def survival (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (t : ℝ) : ℝ :=
  (uniform (body P m)).real {x | t ≤ permitted P i x}

/-- Admissibility identifies the survival event with a normalized volume. -/
theorem survival_eq (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) (t : ℝ) :
    survival P m i t = ((volume (body P m))⁻¹ * volume (level P m i t)).toReal := by
  rw [survival, measureReal_def, uniform, smul_apply,
    Measure.restrict_apply' (hP.body_closed m).measurableSet, smul_eq_mul, inter_comm]
  rfl

/-- Multiplicative log-concavity, including zero values and the segment endpoints. -/
def LogConcave (S : ℝ → ℝ) : Prop :=
  ∀ (s t : ℝ) {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
    S s ^ a * S t ^ b ≤ S (a * s + b * t)

/-- For an admissible body with positive block dimensions, survival is log-concave
on the entire real line, with no positivity hypothesis on the surviving volume. -/
theorem survival_logConcave (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k) :
    LogConcave (survival P m i) := by
  intro s t a b ha hb hab
  rcases ha.eq_or_lt with ha | ha
  · subst a
    simp only [zero_add] at hab
    simp [hab]
  rcases hb.eq_or_lt with hb | hb
  · subst b
    simp only [add_zero] at hab
    simp [hab]
  have ms (u : ℝ) := (level_compact hP m i u).measurableSet
  have hvol := volume_interpolate (ms s) (ms t) (ms (a * s + b * t)) ha hb hab
    (fun _ hx _ hy => level_interpolate hP ha.le hb.le hab hx hy)
  simp only [survival_eq hP, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
    (hP.volume_pos hm).ne') (level_compact hP m i _).measure_lt_top.ne) ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le,
    mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ ha.le hb.le, hab, ENNReal.rpow_one]
  exact mul_le_mul_right hvol _

/-- Chebyshev at two standard deviations, using the centered second moment. -/
theorem survival_secants (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    (hv : 0 < widthVar P m i) :
    3 / 4 ≤ survival P m i (meanWidth P m i - 2 * Real.sqrt (widthVar P m i)) ∧
    survival P m i (meanWidth P m i + 2 * Real.sqrt (widthVar P m i)) ≤ 1 / 4 := by
  let μ := uniform (body P m)
  let _ : IsProbabilityMeasure μ := hP.uniform_probability hm
  let M := meanWidth P m i
  let d := Real.sqrt (widthVar P m i)
  have hd : 0 < d := Real.sqrt_pos.2 hv
  let A := {x : Point m | 4 * widthVar P m i ≤ (permitted P i x - M)^2}
  have hA : μ.real A ≤ 1 / 4 := by
    have h : 4 * widthVar P m i * μ.real A ≤ widthVar P m i :=
      mul_meas_ge_le_integral_of_nonneg (f := fun x : Point m => (permitted P i x - M)^2)
        (ae_of_all _ fun _ => sq_nonneg _)
        ((hP.permitted_memLp hm i).sub (memLp_const M)).integrable_sq _
    apply le_of_mul_le_mul_left _ hv
    linarith
  have hsq : d ^ 2 = widthVar P m i := Real.sq_sqrt hv.le
  change 3 / 4 ≤ μ.real {x | M - 2 * d ≤ permitted P i x} ∧
    μ.real {x | M + 2 * d ≤ permitted P i x} ≤ 1 / 4
  constructor
  · let S := {x : Point m | M - 2 * d ≤ permitted P i x}
    have hc : (univ : Set (Point m)) ⊆ A ∪ S := by
      intro x _
      by_cases hx : M - 2 * d ≤ permitted P i x
      · exact Or.inr hx
      left
      change 4 * widthVar P m i ≤ (permitted P i x - M)^2
      nlinarith [sq_le_sq' (show -(M - permitted P i x) ≤ 2 * d by linarith)
        (show 2 * d ≤ M - permitted P i x by linarith)]
    have h := (measureReal_mono (μ := μ) hc).trans (measureReal_union_le A S)
    rw [probReal_univ] at h
    change 3 / 4 ≤ μ.real S
    linarith
  · refine le_trans (measureReal_mono ?_) hA
    intro x hx
    change M + 2 * d ≤ permitted P i x at hx
    change 4 * widthVar P m i ≤ (permitted P i x - M)^2
    nlinarith [sq_le_sq' (show -(permitted P i x - M) ≤ 2 * d by linarith)
      (show 2 * d ≤ permitted P i x - M by linarith)]

/-! ### Extrapolation from the two Chebyshev points -/

/-- A log-concave survival with the two Chebyshev bounds decays exponentially
beyond the second point. The far survival may vanish. -/
theorem secant_exp_bound {S : ℝ → ℝ} (hS : LogConcave S) {M d : ℝ}
    (hl : 3 / 4 ≤ S (M - 2 * d)) (hu : S (M + 2 * d) ≤ 1 / 4)
    {x : ℝ} (hx : 2 ≤ x) :
    S (M + x * d) ≤ Real.exp (-(x + 2) / 4) := by
  by_cases hp : 0 < S (M + x * d)
  · let a := 4 / (x + 2)
    have hden : 0 < x + 2 := by linarith
    have ha : 0 < a := div_pos (by norm_num) hden
    have hb : 0 ≤ 1 - a := sub_nonneg.mpr ((div_le_iff₀ hden).mpr (by linarith))
    have he : a * (M + x * d) + (1 - a) * (M - 2 * d) = M + 2 * d := by
      dsimp [a]
      field_simp
      ring
    have h := hS (M + x * d) (M - 2 * d) ha.le hb (by ring)
    rw [he] at h
    have h' : S (M + x * d) ^ a * (3 / 4 : ℝ) ^ (1 - a) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) hl hb)
        (Real.rpow_nonneg hp.le a)).trans (h.trans hu)
    rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3 / 4),
      ← Real.exp_add] at h'
    have hh := Real.log_le_log (Real.exp_pos _) h'
    rw [Real.log_exp, Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one] at hh
    have h3 : 1 ≤ Real.log 3 := by
      rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
      exact Real.exp_one_lt_three.le
    have h34 := Real.log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 4)
    have hlog : Real.log (S (M + x * d)) ≤ -(x + 2) / 4 := by
      apply le_of_mul_le_mul_right _ ha
      have hd : -(x + 2) / 4 * a = -1 := by
        dsimp [a]
        field_simp
      rw [hd]
      nlinarith [mul_le_mul_of_nonneg_right h34 ha.le]
    exact (Real.exp_log hp).symm.le.trans (Real.exp_le_exp.mpr hlog)
  · exact (le_of_not_gt hp).trans (Real.exp_pos _).le

/-- Inclusive upper tail of a permitted width with positive variance at x ≥ 2. -/
theorem survival_upper_of_two_le (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    (hv : 0 < widthVar P m i) {x : ℝ} (hx : 2 ≤ x) :
    survival P m i (meanWidth P m i + x * Real.sqrt (widthVar P m i)) ≤
      Real.exp (-(x + 2) / 4) := by
  obtain ⟨hl, hu⟩ := survival_secants hP hm i hv
  exact secant_exp_bound (survival_logConcave hP hm i) hl hu hx

/-- Uniform envelope at all real multiples of a positive standard deviation. -/
theorem survival_upper (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    (hv : 0 < widthVar P m i) (x : ℝ) :
    survival P m i (meanWidth P m i + x * Real.sqrt (widthVar P m i)) ≤
      2 * Real.exp (-x / 4) := by
  let _ := hP.uniform_probability hm
  rcases le_total 2 x with hx2 | hx2
  · exact (survival_upper_of_two_le hP hm i hv hx2).trans
      ((Real.exp_le_exp.mpr (show -(x + 2) / 4 ≤ -x / 4 by linarith)).trans
        (by linarith [Real.exp_pos (-x / 4)]))
  apply le_trans (show survival P m i _ ≤ 1 from measureReal_le_one)
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul]
  apply (Real.exp_le_exp.mpr (show x / 4 ≤ 1 / 2 by linarith)).trans
  have hh := Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  norm_num at hh
  exact hh

/-- The strict survival bound also holds for constant widths. -/
theorem upper_tail (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k) (x : ℝ) :
    (uniform (body P m)).real {p | meanWidth P m i + x * Real.sqrt (widthVar P m i) <
      permitted P i p} ≤ 2 * Real.exp (-x / 4) := by
  let _ := hP.uniform_probability hm
  rcases (Admissible.widthVar_nonneg P m i).eq_or_lt with hv | hv
  · have hz : uniform (body P m) {p | meanWidth P m i + x * Real.sqrt (widthVar P m i) <
        permitted P i p} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hP.zero_var_ae hm hv.symm] with p hp
      simp [← hv, hp]
    rw [measureReal_def, hz, ENNReal.toReal_zero]
    positivity
  apply le_trans _ (survival_upper hP hm i hv x)
  unfold survival
  refine measureReal_mono ?_
  intro p hp
  simp only [mem_ofPred_eq] at hp ⊢
  exact le_of_lt hp

/-! ### Layer cake and moments -/

/-- Layer cake for a nonnegative variable on a probability space with a quadratic
tail above one. The constant includes the full contribution below one. -/
theorem integral_le_three_of_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hi : Integrable f μ) (hn : 0 ≤ᵐ[μ] f)
    (h : ∀ t : ℝ, 1 < t → μ.real {p | t ≤ f p} ≤ 2 * t ^ (-2 : ℝ)) :
    ∫ p, f p ∂μ ≤ 3 := by
  let S := fun t : ℝ => μ.real {p | t ≤ f p}
  have hm : Antitone S := by
    intro t u htu
    exact measureReal_mono (fun _ hu => htu.trans hu)
  have hl : ∫ t in (0:ℝ)..1, S t ≤ 1 := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (f := S) (g := fun _ => (1:ℝ))
      zero_le_one hm.intervalIntegrable intervalIntegrable_const
      (fun _ _ => measureReal_le_one)
    simpa using h1
  have h2 : Integrable (fun t : ℝ => 2 * t ^ (-2 : ℝ)) (volume.restrict (Ioi 1)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) zero_lt_one).integrable.const_mul 2
  have hnS : 0 ≤ᵐ[volume.restrict (Ioi (1:ℝ))] S :=
    ae_of_all _ fun _ => measureReal_nonneg
  have hle : S ≤ᵐ[volume.restrict (Ioi 1)] (fun t => 2 * t ^ (-2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using h t ht
  have hsi : IntegrableOn S (Ioi 1) :=
    h2.mono_nonneg hm.measurable.aestronglyMeasurable hnS hle
  have hu := integral_mono_of_nonneg hnS h2 hle
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one] at hu
  norm_num at hu
  rw [hi.integral_eq_integral_meas_le hn,
    ← intervalIntegral.integral_interval_add_Ioi' hm.intervalIntegrable hsi]
  linarith

/-- A continuous function of the permitted width is integrable by compactness
of the admissible radius set, even at discontinuities of the width. -/
theorem integrable_comp_permitted (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun p => g (permitted P i p)) (uniform (body P m)) := by
  let _ := hP.uniform_probability hm
  obtain ⟨C, hC⟩ := hP.upper i
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := C)).exists_bound_of_continuousOn
    hg.continuousOn
  apply (integrable_const D).mono'
    (hg.comp_aestronglyMeasurable (hP.permitted_memLp hm i).aestronglyMeasurable)
  filter_upwards [hP.ae_body m] with p hp
  refine hD _ ⟨(radius_nonneg p i).trans (hP.le_width hp i), ?_⟩
  simpa [permitted] using hC _ (hP.width_mem hp i)

/-- The centered width in units of eight standard deviations has exponential
moment at most three. Division at zero variance uses Lean's real division. -/
theorem exp_moment (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k) :
    ∫ p, Real.exp ((permitted P i p - meanWidth P m i) / (8 * Real.sqrt (widthVar P m i)))
      ∂uniform (body P m) ≤ 3 := by
  let _ := hP.uniform_probability hm
  rcases (Admissible.widthVar_nonneg P m i).eq_or_lt with hv | hv
  · simp [← hv]
  apply integral_le_three_of_tail
    (integrable_comp_permitted hP hm i
      (g := fun y => Real.exp ((y - meanWidth P m i) / (8 * Real.sqrt (widthVar P m i))))
      (by fun_prop))
    (ae_of_all _ fun _ => (Real.exp_pos _).le)
  intro t ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hd := Real.sqrt_pos.2 hv
  have he : 2 * Real.exp (-(8 * Real.log t) / 4) = 2 * t ^ (-2 : ℝ) := by
    rw [Real.rpow_def_of_pos ht0]
    ring_nf
  rw [← he]
  apply le_trans _ (survival_upper hP hm i hv (8 * Real.log t))
  unfold survival
  refine measureReal_mono ?_
  intro p hp
  have hp' := (Real.log_le_iff_le_exp ht0).mpr hp
  rw [le_div_iff₀ (by positivity)] at hp'
  change meanWidth P m i + 8 * Real.log t * Real.sqrt (widthVar P m i) ≤ permitted P i p
  linarith

/-- Splitting the exponential in half pays for both a positive power and
the truncation threshold in units of d. -/
private lemma pow_le_exp {d y x : ℝ} (hd : 0 < d) (hy : 0 ≤ y) (hx : x * d ≤ y) (n : ℕ) :
    y ^ n ≤ (n.factorial : ℝ) * (16 * d) ^ n * Real.exp (-x / 16) *
      Real.exp (y / (8 * d)) := by
  have h := Real.pow_div_factorial_le_exp (y / (16 * d)) (by positivity) n
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  rw [div_le_iff₀ hfac] at h
  have ha : y / (16 * d) ≤ -x / 16 + y / (8 * d) := by
    field_simp
    linarith
  calc
    y ^ n = (y / (16 * d)) ^ n * (16 * d) ^ n := by
      rw [← mul_pow, div_mul_cancel₀ _ (by positivity)]
    _ ≤ (Real.exp (y / (16 * d)) * n.factorial) * (16 * d) ^ n :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ (Real.exp (-x / 16 + y / (8 * d)) * n.factorial) * (16 * d) ^ n := by
      gcongr
    _ = _ := by rw [Real.exp_add]; ring

/-- On any event where the positive deviation is at least x standard deviations,
all positive integer moments have an exponentially small upper bound. -/
theorem upper_moment_on (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    {n : ℕ} (hn : 0 < n) {x : ℝ} {s : Set (Point m)}
    (hs : ∀ᵐ p ∂(uniform (body P m)).restrict s, x * Real.sqrt (widthVar P m i) ≤
      max (permitted P i p - meanWidth P m i) 0) :
    ∫ p in s, max (permitted P i p - meanWidth P m i) 0 ^ n ∂uniform (body P m) ≤
      3 * n.factorial * (16 * Real.sqrt (widthVar P m i)) ^ n * Real.exp (-x / 16) := by
  let μ := uniform (body P m)
  let M := meanWidth P m i
  let d := Real.sqrt (widthVar P m i)
  let f := fun p : Point m => Real.exp ((permitted P i p - M) / (8 * d))
  let C := (n.factorial : ℝ) * (16 * d) ^ n * Real.exp (-x / 16)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hC : 0 ≤ C := by unfold C; positivity
  have hi : Integrable f μ :=
    integrable_comp_permitted hP hm i (g := fun y => Real.exp ((y - M) / (8 * d)))
      (by fun_prop)
  have hle : ∀ᵐ p ∂μ.restrict s, max (permitted P i p - M) 0 ^ n ≤ C * f p := by
    rcases (Admissible.widthVar_nonneg P m i).eq_or_lt with hv | hv
    · filter_upwards [ae_restrict_of_ae (s := s) (hP.zero_var_ae hm hv.symm)] with p hp
      change permitted P i p = M at hp
      rw [hp, sub_self, max_self, zero_pow hn.ne']
      exact mul_nonneg hC (Real.exp_pos _).le
    filter_upwards [hs] with p hp
    by_cases hy : 0 ≤ permitted P i p - M
    · change x * d ≤ max (permitted P i p - M) 0 at hp
      rw [max_eq_left hy] at hp ⊢
      exact pow_le_exp (Real.sqrt_pos.2 hv) hy hp n
    rw [max_eq_right (le_of_not_ge hy), zero_pow hn.ne']
    exact mul_nonneg hC (Real.exp_pos _).le
  calc
    _ ≤ ∫ p in s, C * f p ∂μ := integral_mono_ae
      (integrable_comp_permitted hP hm i (g := fun y => max (y - M) 0 ^ n)
        (by fun_prop)).integrableOn (hi.const_mul C).integrableOn hle
    _ ≤ ∫ p, C * f p ∂μ := setIntegral_le_integral (hi.const_mul C)
      (ae_of_all _ fun _ => mul_nonneg hC (Real.exp_pos _).le)
    _ ≤ C * 3 := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (exp_moment hP hm i) hC
    _ = _ := by unfold C d; ring

/-- The fourth moment of the positive part is bounded by a universal constant
times the squared variance, also for a constant permitted width. -/
theorem upper_fourth_moment (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k) :
    ∫ p, max (permitted P i p - meanWidth P m i) 0 ^ 4 ∂uniform (body P m) ≤
      4718592 * widthVar P m i ^ 2 := by
  have h := upper_moment_on hP hm i (n := 4) (by decide) (s := univ) (x := 0)
    (ae_of_all _ fun p => by rw [zero_mul]; exact le_max_right _ _)
  rw [Measure.restrict_univ] at h
  apply h.trans
  rw [mul_pow, show Real.sqrt (widthVar P m i) ^ 4 = widthVar P m i ^ 2 by
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Admissible.widthVar_nonneg _ _ _)]]
  apply le_of_eq
  norm_num [Nat.factorial]
  ring

/-- Above a cutoff at least x standard deviations from the mean, the upper
second moment is exponentially small relative to the variance. -/
theorem upper_second_moment (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    {x δ : ℝ} (hδ : 0 ≤ δ) (hx : x * Real.sqrt (widthVar P m i) ≤ δ) :
    ∫ p in {p | meanWidth P m i + δ < permitted P i p},
      (permitted P i p - meanWidth P m i) ^ 2 ∂uniform (body P m) ≤
      1536 * Real.exp (-x / 16) * widthVar P m i := by
  let s := {p : Point m | meanWidth P m i + δ < permitted P i p}
  have hs : NullMeasurableSet s (uniform (body P m)) :=
    nullMeasurableSet_lt aemeasurable_const (hP.permitted_memLp hm i).aemeasurable
  have ha : ∀ᵐ p ∂(uniform (body P m)).restrict s,
      δ ≤ permitted P i p - meanWidth P m i := by
    filter_upwards [ae_restrict_mem₀ hs] with p hp
    change meanWidth P m i + δ < permitted P i p at hp
    linarith
  have h := upper_moment_on hP hm i (n := 2) (by decide) (s := s) (x := x)
    (ha.mono fun _ hp => (hx.trans hp).trans (le_max_left _ _))
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (h.trans ?_)
  · filter_upwards [ha] with p hp
    rw [max_eq_left (hδ.trans hp)]
  · rw [mul_pow, Real.sq_sqrt (Admissible.widthVar_nonneg _ _ _)]
    apply le_of_eq
    norm_num [Nat.factorial]
    ring

/-! ### Mean normalization and the logarithmic weight -/

/-- The permitted width in the units of Section 2, for arbitrary input units. -/
def relativeWidth (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (p : Point m) : ℝ :=
  permitted P i p / meanWidth P m i

/-- The positive mean rescales thresholds without changing the underlying body law. -/
theorem relative_survival_eq (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k) (t : ℝ) :
    (uniform (body P m)).real {p | t ≤ relativeWidth P m i p} =
      survival P m i (t * meanWidth P m i) := by
  simp only [relativeWidth, le_div_iff₀ (hP.meanWidth_pos hm i), survival]

/-- Survival in the mean-one normalization is log-concave on all real thresholds. -/
theorem relative_survival_logConcave (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k) :
    LogConcave (fun t => (uniform (body P m)).real {p | t ≤ relativeWidth P m i p}) := by
  intro s t a b ha hb hab
  simp only [relative_survival_eq hP hm, add_mul, mul_assoc]
  exact survival_logConcave hP hm i _ _ ha hb hab

/-- The standard deviation in mean-one units, for positive block dimensions. -/
theorem sqrt_v (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k) :
    Real.sqrt (v P m i) = Real.sqrt (widthVar P m i) / meanWidth P m i := by
  rw [v, Real.sqrt_div (Admissible.widthVar_nonneg _ _ _), Real.sqrt_sq (hP.meanWidth_pos hm i).le]

/-- The strict survival estimate in mean-one units, including zero variance. -/
theorem relative_upper_tail (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k) (x : ℝ) :
    (uniform (body P m)).real {p | 1 + x * Real.sqrt (v P m i) < relativeWidth P m i p} ≤
      2 * Real.exp (-x / 4) := by
  have hM := hP.meanWidth_pos hm i
  rw [sqrt_v hP hm i]
  simp only [relativeWidth, lt_div_iff₀ hM, add_mul, one_mul, mul_assoc,
    div_mul_cancel₀ _ hM.ne']
  exact upper_tail hP hm i x

/-- In mean-one units, a cutoff δ at least x standard deviations above the
mean gives an upper second moment bounded relative to the normalized variance. -/
theorem relative_upper_second_moment (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    {x δ : ℝ} (hδ : 0 ≤ δ) (hx : x * Real.sqrt (v P m i) ≤ δ) :
    ∫ p in {p | 1 + δ < relativeWidth P m i p}, (relativeWidth P m i p - 1) ^ 2
      ∂uniform (body P m) ≤ 1536 * Real.exp (-x / 16) * v P m i := by
  have hM := hP.meanWidth_pos hm i
  rw [sqrt_v hP hm i, ← mul_div_assoc, div_le_iff₀ hM] at hx
  have h := upper_second_moment hP hm i (mul_nonneg hδ hM.le) hx
  simp only [relativeWidth, lt_div_iff₀ hM, add_mul, one_mul,
    div_sub_one hM.ne', div_pow, integral_div, v]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

/-- On the strict upper tail above 1 + δ with δ positive, the logarithmic
weight is controlled by the squared deviation divided by δ. -/
lemma log_weight_le {δ z : ℝ} (hδ : 0 < δ) (hz : 1 + δ < z) :
    (z - 1) ^ 2 + |Real.log z| ≤ (1 + 1 / δ) * (z - 1) ^ 2 := by
  rw [abs_of_nonneg (Real.log_nonneg (by linarith)), add_mul, one_mul, one_div,
    inv_mul_eq_div]
  apply add_le_add le_rfl
  refine (Real.log_le_sub_one_of_pos (by linarith : 0 < z)).trans ?_
  rw [le_div_iff₀ hδ]
  nlinarith [mul_nonneg (show 0 ≤ z - 1 by linarith) (show 0 ≤ z - 1 - δ by linarith)]

/-- For a positive cutoff at least x standard deviations above one, the upper
tail cost including the absolute log is integrable and exponentially controlled. -/
theorem weighted_upper_tail (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    {x δ : ℝ} (hδ : 0 < δ) (hx : x * Real.sqrt (v P m i) ≤ δ) :
    IntegrableOn (fun p => (relativeWidth P m i p - 1) ^ 2 + |Real.log (relativeWidth P m i p)|)
      {p | 1 + δ < relativeWidth P m i p} (uniform (body P m)) ∧
    ∫ p in {p | 1 + δ < relativeWidth P m i p},
      ((relativeWidth P m i p - 1) ^ 2 + |Real.log (relativeWidth P m i p)|)
      ∂uniform (body P m) ≤ (1 + 1 / δ) * (1536 * Real.exp (-x / 16) * v P m i) := by
  let B := relativeWidth P m i
  let s := {p | 1 + δ < B p}
  let μ := uniform (body P m)
  let C := 1 + 1 / δ
  let f := fun p => (B p - 1) ^ 2 + |Real.log (B p)|
  have hB : AEMeasurable B μ := (hP.permitted_memLp hm i).aemeasurable.div_const _
  have hs : NullMeasurableSet s μ := nullMeasurableSet_lt aemeasurable_const hB
  have hi : Integrable (fun p => C * (B p - 1) ^ 2) μ :=
    integrable_comp_permitted hP hm i (g := fun y => C * (y / meanWidth P m i - 1) ^ 2)
      (by fun_prop)
  have hle : ∀ᵐ p ∂μ.restrict s, f p ≤ C * (B p - 1) ^ 2 :=
    (ae_restrict_mem₀ hs).mono fun _ hp => log_weight_le hδ hp
  have hf : Integrable f (μ.restrict s) := by
    apply hi.integrableOn.mono_nonneg _ _ hle
    · have hfm : AEMeasurable f μ := ((hB.sub aemeasurable_const).pow_const 2).add hB.log.abs
      exact hfm.restrict.aestronglyMeasurable
    · exact ae_of_all _ fun _ => add_nonneg (sq_nonneg _) (abs_nonneg _)
  refine ⟨hf, (integral_mono_ae hf hi.integrableOn hle).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (relative_upper_second_moment hP hm i hδ.le hx) (by
    unfold C
    positivity)

/-- A variance bound A/m puts the cutoff m^(-1/3) at least m^(1/6)/√A
standard deviations above the mean. -/
lemma cutoff_scale {D A w : ℝ} (hD : 0 < D) (hA : 0 < A) (hw : w ≤ A / D) :
    D ^ (1 / 6 : ℝ) / Real.sqrt A * Real.sqrt w ≤ D ^ (-1 / 3 : ℝ) := by
  calc
    _ ≤ D ^ (1 / 6 : ℝ) / Real.sqrt A * Real.sqrt (A / D) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw) (by positivity)
    _ = D ^ (1 / 6 : ℝ) / Real.sqrt D := by
      rw [Real.sqrt_div hA.le]
      field_simp
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hD]; norm_num

/-- Absorb the inverse cutoff from the log weight into half the exponential. -/
private lemma absorb_cutoff {D A w : ℝ} (hD : 0 < D) (hA : 0 < A) (hw : 0 ≤ w) :
    (1 + 1 / D ^ (-1 / 3 : ℝ)) *
        (1536 * Real.exp (-(D ^ (1 / 6 : ℝ) / Real.sqrt A) / 16) * w) ≤
      1536 * (1 + 2048 * A) * Real.exp (-(D ^ (1 / 6 : ℝ)) / (32 * Real.sqrt A)) * w := by
  let u := D ^ (1 / 6 : ℝ)
  let y := u / (32 * Real.sqrt A)
  have hy : 0 ≤ y := by unfold y u; positivity
  have hcut : 1 / D ^ (-1 / 3 : ℝ) = u ^ 2 := by
    unfold u
    rw [← Real.rpow_mul_natCast hD.le, show (-1 / 3 : ℝ) = -(1 / 3) by ring,
      Real.rpow_neg hD.le, one_div, inv_inv]
    norm_num
  have hsq : u ^ 2 ≤ 2048 * A * Real.exp y := by
    have h := Real.pow_div_factorial_le_exp y hy 2
    norm_num [Nat.factorial] at h
    calc
      _ = 2048 * A * (y ^ 2 / 2) := by
        unfold y
        rw [div_pow, mul_pow, Real.sq_sqrt hA.le]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hfactor : 1 + 1 / D ^ (-1 / 3 : ℝ) ≤ (1 + 2048 * A) * Real.exp y := by
    rw [hcut, add_mul, one_mul]
    exact add_le_add (Real.one_le_exp hy) hsq
  have hexp : Real.exp y * Real.exp (-(D ^ (1 / 6 : ℝ) / Real.sqrt A) / 16) =
      Real.exp (-(D ^ (1 / 6 : ℝ)) / (32 * Real.sqrt A)) := by
    rw [← Real.exp_add]
    congr 1
    unfold y u
    ring
  apply (mul_le_mul_of_nonneg_right hfactor (by positivity :
    0 ≤ 1536 * Real.exp (-(D ^ (1 / 6 : ℝ) / Real.sqrt A) / 16) * w)).trans
  rw [← hexp]
  exact le_of_eq (by ring)

/-- Section 2 upper half of the weighted tail estimate in mean-one units.
The only quantitative input is v ≤ A/m for this block, with A positive. -/
theorem direct_upper_tail (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    {A : ℝ} (hA : 0 < A) (hv : v P m i ≤ A / (m i : ℝ)) :
    ∫ p in {p | 1 + (m i : ℝ) ^ (-1 / 3 : ℝ) < relativeWidth P m i p},
      ((relativeWidth P m i p - 1) ^ 2 + |Real.log (relativeWidth P m i p)|)
      ∂uniform (body P m) ≤
      1536 * (1 + 2048 * A) *
        Real.exp (-((m i : ℝ) ^ (1 / 6 : ℝ)) / (32 * Real.sqrt A)) * v P m i := by
  have hD : 0 < (m i : ℝ) := by exact_mod_cast hm i
  exact (weighted_upper_tail hP hm i (Real.rpow_pos_of_pos hD _)
    (cutoff_scale hD hA hv)).2.trans (absorb_cutoff hD hA (Admissible.v_nonneg P m i))

/-- The same estimate for the permitted width itself if its mean is one. -/
theorem direct_upper_tail_of_mean_one (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k)
    (hM : meanWidth P m i = 1) {A : ℝ} (hA : 0 < A) (hv : widthVar P m i ≤ A / (m i : ℝ)) :
    ∫ p in {p | 1 + (m i : ℝ) ^ (-1 / 3 : ℝ) < permitted P i p},
      ((permitted P i p - 1) ^ 2 + |Real.log (permitted P i p)|) ∂uniform (body P m) ≤
      1536 * (1 + 2048 * A) *
        Real.exp (-((m i : ℝ) ^ (1 / 6 : ℝ)) / (32 * Real.sqrt A)) * widthVar P m i := by
  simpa [relativeWidth, hM, v] using direct_upper_tail hP hm i hA (by simpa [v, hM] using hv)

end BlockMax.Survival
