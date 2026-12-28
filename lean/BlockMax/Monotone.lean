-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Prior
public import BlockMax.Projection

@[expose] public section
noncomputable section
namespace BlockMax.Monotone

open MeasureTheory Set Filter
open scoped ENNReal

section Abstract

/-! ### Log-concavity and the positive support of the radial density -/

/-- The multiplicative inequality of `Survival.LogConcave` with both inputs positive. -/
def LogConcaveOnPos (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
    f x ^ a * f y ^ b ≤ f (a * x + b * y)

variable {f S : ℝ → ℝ} {A M d C : ℝ} {m : ℕ}

/-- A positive constant and a natural power preserve log-concavity of nonnegative survival
on the positive half-line. Values of the density elsewhere are immaterial. -/
theorem logConcaveOnPos_of_factorization
    (hA : 0 < A) (hS : ∀ x, 0 ≤ S x) (hlc : Survival.LogConcave S)
    (hform : ∀ x, 0 < x → f x = A * x ^ (m - 1) * S x) :
    LogConcaveOnPos f := by
  intro x y hx hy a b ha hb hab
  have hpos : 0 < a * x + b * y := by
    rcases ha.eq_or_lt with h | h
    · subst a
      rw [zero_add] at hab
      simpa only [zero_mul, zero_add, hab, one_mul] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
  have hpow {z : ℝ} (hz : 0 < z) (r : ℝ) :
      f z ^ r = A ^ r * (z ^ r) ^ (m - 1) * S z ^ r := by
    rw [hform z hz, Real.mul_rpow (mul_nonneg hA.le (pow_nonneg hz.le _)) (hS z),
      Real.mul_rpow hA.le (pow_nonneg hz.le _), ← Real.rpow_natCast_mul hz.le,
      mul_comm ((m - 1 : ℕ) : ℝ), Real.rpow_mul_natCast hz.le]
  have hg := Real.geom_mean_le_arith_mean2_weighted ha hb hx.le hy.le hab
  have hn := mul_nonneg (Real.rpow_nonneg hx.le a) (Real.rpow_nonneg hy.le b)
  rw [hpow hx, hpow hy, hform _ hpos, mul_mul_mul_comm, mul_mul_mul_comm (A ^ a),
    ← Real.rpow_add hA, hab, Real.rpow_one, ← mul_pow]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hg _) hA.le)
    (hlc x y ha hb hab)
    (mul_nonneg (Real.rpow_nonneg (hS x) _) (Real.rpow_nonneg (hS y) _))
    (mul_nonneg hA.le (pow_nonneg hpos.le _))

/-- On a positive interval, a nonnegative log-concave density is bounded below
by the smaller of its endpoint values. -/
theorem min_le_of_logConcaveOnPos (hf : ∀ x, 0 < x → 0 ≤ f x) (hlc : LogConcaveOnPos f)
    {u v w : ℝ} (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w) :
    min (f u) (f w) ≤ f v := by
  have hw := hu.trans_le (huv.trans hvw)
  obtain ⟨a, b, ha, hb, hab, he⟩ := (Convex.mem_Icc (huv.trans hvw)).mp
    (show v ∈ Icc u w from ⟨huv, hvw⟩)
  have hn := le_min (hf u hu) (hf w hw)
  calc
    _ = min (f u) (f w) ^ a * min (f u) (f w) ^ b := by
      rw [← Real.rpow_add_of_nonneg hn ha hb, hab, Real.rpow_one]
    _ ≤ f u ^ a * f w ^ b := mul_le_mul (Real.rpow_le_rpow hn (min_le_left _ _) ha)
      (Real.rpow_le_rpow hn (min_le_right _ _) hb) (Real.rpow_nonneg hn _)
      (Real.rpow_nonneg (hf u hu) _)
    _ ≤ f v := he ▸ hlc hu hw ha hb hab

/-- A strict rise from `x` to `y` forces a nonnegative log-concave density to be
nondecreasing at all positive arguments up to `x`. -/
theorem monotoneOn_of_rise (hf : ∀ x, 0 < x → 0 ≤ f x) (hlc : LogConcaveOnPos f)
    {x y : ℝ} (hxy : x ≤ y) (hrise : f x < f y) :
    MonotoneOn f (Ioc 0 x) := by
  intro u hu v hv huv
  have hux : f u ≤ f x := by
    by_contra! h
    exact (not_lt.mpr (min_le_of_logConcaveOnPos hf hlc hu.1 hu.2 hxy)) (lt_min h hrise)
  exact (le_min le_rfl (hux.trans hrise.le)).trans
    (min_le_of_logConcaveOnPos hf hlc hu.1 huv (hv.2.trans hxy))

/-! ### Concentration forces a rise between adjacent intervals -/

variable {ν : Measure ℝ}

/-- The law has Lebesgue density `f` on the positive ray, with no condition at zero or below. -/
def HasDensityOnPos (ν : Measure ℝ) (f : ℝ → ℝ) : Prop :=
  ν.restrict (Ioi 0) =
    (volume.withDensity (fun x => ENNReal.ofReal (f x))).restrict (Ioi 0)

private theorem mass_eq (hν : HasDensityOnPos ν f) {s : Set ℝ}
    (hs : MeasurableSet s) (hp : s ⊆ Ioi 0) :
    ν s = ∫⁻ x in s, ENNReal.ofReal (f x) := by
  rw [← Measure.restrict_eq_self ν hp, hν, Measure.restrict_eq_self _ hp, withDensity_apply _ hs]

variable [IsProbabilityMeasure ν]

/-- If the second moment about `M` is less than `d²/3`, the open interval of radius `d`
about `M` has more than two thirds of the mass. -/
theorem central_mass (hd : 0 < d)
    (hint : Integrable (fun x => (x - M) ^ 2) ν)
    (hsmall : (∫ x, (x - M) ^ 2 ∂ν) < d ^ 2 / 3) :
    2 / 3 < ν.real (Ioo (M - d) (M + d)) := by
  have hsub : (Ioo (M - d) (M + d))ᶜ ⊆ {x | d ^ 2 ≤ (x - M) ^ 2} := by
    intro x hx
    change d ^ 2 ≤ (x - M) ^ 2
    rw [sq_le_sq, abs_of_pos hd]
    by_contra! h
    exact hx ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
  have htail := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := ν) hsub)
    (sq_nonneg d)).trans (mul_meas_ge_le_integral_of_nonneg
      (f := fun x => (x - M) ^ 2) (ae_of_all _ fun _ => sq_nonneg _) hint _)
  rw [probReal_compl_eq_one_sub measurableSet_Ioo] at htail
  apply lt_of_mul_lt_mul_left _ (sq_nonneg d)
  linarith

/-- With positive left endpoint and small second moment about `M`, the density
at some point in the central interval exceeds a value in the left interval. -/
theorem exists_rise (hν : HasDensityOnPos ν f) (hd : 0 < d) (hz : 0 < M - 2 * d)
    (hint : Integrable (fun x => (x - M) ^ 2) ν)
    (hsmall : (∫ x, (x - M) ^ 2 ∂ν) < d ^ 2 / 3) :
    ∃ x ∈ Icc (M - 2 * d) (M - d), ∃ y ∈ Ioo (M - d) (M + d), f x < f y := by
  have hmid := central_mass hd hint hsmall
  have hleft : ν.real (Icc (M - 2 * d) (M - d)) < 1 / 3 := by
    have hsub : Icc (M - 2 * d) (M - d) ⊆ (Ioo (M - d) (M + d))ᶜ :=
      fun _ hx hy => not_lt.mpr hx.2 hy.1
    refine (measureReal_mono hsub).trans_lt ?_
    rw [probReal_compl_eq_one_sub measurableSet_Ioo]
    linarith
  -- The constant density `c` would give the two intervals masses `1/3` and `2/3`.
  let c := 1 / (3 * d)
  have hc : 0 ≤ c := by unfold c; positivity
  have hlow : ∃ x ∈ Icc (M - 2 * d) (M - d), f x < c := by
    by_contra! h
    have hle : ENNReal.ofReal (1 / 3) ≤ ν (Icc (M - 2 * d) (M - d)) := by
      rw [mass_eq hν measurableSet_Icc (fun _ hx => hz.trans_le hx.1)]
      refine le_trans ?_ (setLIntegral_mono' measurableSet_Icc
        (f := fun _ => ENNReal.ofReal c) (fun x hx => ENNReal.ofReal_le_ofReal (h x hx)))
      rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hc]
      apply le_of_eq
      congr 1
      unfold c
      field_simp
      ring
    have ht := ENNReal.toReal_mono (measure_ne_top ν _) hle
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)] at ht
    exact hleft.not_ge ht
  obtain ⟨x, hx, hxc⟩ := hlow
  refine ⟨x, hx, ?_⟩
  by_contra! h
  have hle : ν (Ioo (M - d) (M + d)) ≤ ENNReal.ofReal (2 / 3) := by
    have hp : Ioo (M - d) (M + d) ⊆ Ioi 0 :=
      fun _ hy => lt_trans (by linarith : 0 < M - d) hy.1
    rw [mass_eq hν measurableSet_Ioo hp]
    refine le_trans (setLIntegral_mono' measurableSet_Ioo
      (g := fun _ => ENNReal.ofReal c)
      (fun y hy => ENNReal.ofReal_le_ofReal ((h y hy).trans hxc.le))) ?_
    rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul hc]
    apply le_of_eq
    congr 1
    unfold c
    field_simp
    ring
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3)] at ht
  exact hmid.not_ge ht

/-- For small integrable second moment, a nonnegative log-concave density is nondecreasing
up to `M - 2*d` and is positive somewhere strictly to its right. -/
theorem monotoneOn_of_small_moment (hν : HasDensityOnPos ν f)
    (hf : ∀ x, 0 < x → 0 ≤ f x) (hlc : LogConcaveOnPos f)
    (hd : 0 < d) (hz : 0 < M - 2 * d)
    (hint : Integrable (fun x => (x - M) ^ 2) ν)
    (hsmall : (∫ x, (x - M) ^ 2 ∂ν) < d ^ 2 / 3) :
    MonotoneOn f (Ioc 0 (M - 2 * d)) ∧ ∃ y, M - 2 * d < y ∧ 0 < f y := by
  obtain ⟨x, hx, y, hy, hr⟩ := exists_rise hν hd hz hint hsmall
  have hxy := hx.2.trans_lt hy.1
  exact ⟨(monotoneOn_of_rise hf hlc hxy.le hr).mono (Ioc_subset_Ioc_right hx.1),
    y, hx.1.trans_lt hxy, (hf x (hz.trans_le hx.1)).trans_lt hr⟩

/-- For the power times survival density, antitonicity of survival propagates positivity
back to every positive argument below the cutoff. -/
theorem pos_monotoneOn_of_small_moment (hν : HasDensityOnPos ν f)
    (hA : 0 < A) (hS : ∀ x, 0 ≤ S x) (hanti : Antitone S) (hlc : Survival.LogConcave S)
    (hform : ∀ x, 0 < x → f x = A * x ^ (m - 1) * S x)
    (hd : 0 < d) (hz : 0 < M - 2 * d)
    (hint : Integrable (fun x => (x - M) ^ 2) ν)
    (hsmall : (∫ x, (x - M) ^ 2 ∂ν) < d ^ 2 / 3) :
    (∀ x ∈ Ioc 0 (M - 2 * d), 0 < f x) ∧ MonotoneOn f (Ioc 0 (M - 2 * d)) := by
  have hf (x : ℝ) (hx : 0 < x) : 0 ≤ f x := by
    rw [hform x hx]
    exact mul_nonneg (mul_pos hA (pow_pos hx _)).le (hS x)
  obtain ⟨hmono, y, hy, hfy⟩ := monotoneOn_of_small_moment hν hf
    (logConcaveOnPos_of_factorization hA hS hlc hform) hd hz hint hsmall
  rw [hform y (hz.trans hy)] at hfy
  have hSy := pos_of_mul_pos_right hfy (mul_pos hA (pow_pos (hz.trans hy) _)).le
  refine ⟨fun x hx => ?_, hmono⟩
  rw [hform x hx.1]
  exact mul_pos (mul_pos hA (pow_pos hx.1 _)) (hSy.trans_le (hanti (hx.2.trans hy.le)))

/-! ### The cutoff for large block dimension -/

/-- For `m > 0` and `m^(1/3) > 192*C`, the moment bound at scale `M` suffices for the
lower-tail conclusion at relative distance `m^(-1/3)/4`. -/
theorem pos_monotoneOn_of_moment (hm : 0 < m) (hC : 192 * C < (m : ℝ) ^ (1 / 3 : ℝ))
    (hM : 0 < M) (hν : HasDensityOnPos ν f)
    (hA : 0 < A) (hS : ∀ x, 0 ≤ S x) (hanti : Antitone S) (hlc : Survival.LogConcave S)
    (hform : ∀ x, 0 < x → f x = A * x ^ (m - 1) * S x)
    (hint : Integrable (fun x => (x - M) ^ 2) ν)
    (hmom : (∫ x, (x - M) ^ 2 ∂ν) ≤ C * M ^ 2 / m) :
    (∀ x ∈ Ioc 0 (M * (1 - (m : ℝ) ^ (-1 / 3 : ℝ) / 4)), 0 < f x) ∧
      MonotoneOn f (Ioc 0 (M * (1 - (m : ℝ) ^ (-1 / 3 : ℝ) / 4))) := by
  let δ := (m : ℝ) ^ (-1 / 3 : ℝ)
  let d := M * δ / 8
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hδ : 0 < δ := Real.rpow_pos_of_pos hm' _
  have hδ' : δ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ m from hm)) (by norm_num)
  have hd : 0 < d := by unfold d; positivity
  have hz : 0 < M - 2 * d := by
    unfold d
    linarith [mul_le_mul_of_nonneg_left hδ' hM.le]
  have hpow : δ ^ 2 * (m : ℝ) = (m : ℝ) ^ (1 / 3 : ℝ) := by
    unfold δ
    rw [← Real.rpow_mul_natCast hm'.le, ← Real.rpow_add_one hm'.ne']
    norm_num
  have hsmall : C * M ^ 2 / m < d ^ 2 / 3 := by
    rw [div_lt_iff₀ hm']
    calc
      C * M ^ 2 = 192 * C * (M ^ 2 / 192) := by ring
      _ < (m : ℝ) ^ (1 / 3 : ℝ) * (M ^ 2 / 192) :=
        mul_lt_mul_of_pos_right hC (by positivity)
      _ = d ^ 2 / 3 * m := by rw [← hpow]; unfold d; ring
  have he : M * (1 - δ / 4) = M - 2 * d := by unfold d; ring
  rw [he]
  exact pos_monotoneOn_of_small_moment hν hA hS hanti hlc hform hd hz hint
    (hmom.trans_lt hsmall)

/-- For fixed `C`, the dimension requirement is eventually satisfied independently of the law. -/
theorem eventually_dimension (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, 0 < m ∧ 192 * C < (m : ℝ) ^ (1 / 3 : ℝ) := by
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  exact (eventually_gt_atTop 0).and (hlim.eventually (eventually_gt_atTop _))

/-- Uniformly for large `m`, any probability law with the stated integrable second moment
and power times nonnegative antitone log-concave survival density satisfies the cutoff claim. -/
theorem eventually_pos_monotoneOn (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ {ν : Measure ℝ} [IsProbabilityMeasure ν] {M A : ℝ} {f S : ℝ → ℝ},
      0 < M → HasDensityOnPos ν f →
      0 < A → (∀ x, 0 ≤ S x) → Antitone S → Survival.LogConcave S →
      (∀ x, 0 < x → f x = A * x ^ (m - 1) * S x) →
      Integrable (fun x => (x - M) ^ 2) ν →
      (∫ x, (x - M) ^ 2 ∂ν) ≤ C * M ^ 2 / m →
      (∀ x ∈ Ioc 0 (M * (1 - (m : ℝ) ^ (-1 / 3 : ℝ) / 4)), 0 < f x) ∧
        MonotoneOn f (Ioc 0 (M * (1 - (m : ℝ) ^ (-1 / 3 : ℝ) / 4))) := by
  filter_upwards [eventually_dimension C] with m hm
  intro ν hprob M A f S
  exact pos_monotoneOn_of_moment hm.1 hm.2

end Abstract

/-! ### The realized radius under uniform volume -/

variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

private lemma integral_sq_about {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (M : ℝ) :
    (∫ x, (X x - M) ^ 2 ∂μ) =
      (∫ x, X x ^ 2 ∂μ) - 2 * M * (∫ x, X x ∂μ) + M ^ 2 := by
  have hs : Integrable (fun x => X x ^ 2) μ := hX.integrable_sq
  have hl : Integrable (fun x => 2 * M * X x) μ :=
    (hX.integrable (by norm_num)).const_mul (2 * M)
  have hdiff : Integrable (fun x => X x ^ 2 - 2 * M * X x) μ := hs.sub hl
  simp_rw [sub_sq, mul_right_comm (2 : ℝ) _ M]
  rw [integral_add hdiff (integrable_const (M ^ 2)), integral_sub hs hl,
    integral_const_mul, integral_const, probReal_univ, one_smul]

/-- For an admissible body with all block sizes at least four, the second moment of
the radius about the mean permitted width `M` is at most `10 * M² / mᵢ`. -/
theorem radius_moment_le (hP : Admissible P) (hm : ∀ j, 4 ≤ m j) (i : Fin k) :
    (∫ x, (radius x i - meanWidth P m i) ^ 2 ∂uniform (body P m)) ≤
      10 * (meanWidth P m i) ^ 2 / (m i : ℝ) := by
  have hm0 : ∀ j, 0 < m j := fun j => lt_of_lt_of_le (by decide : 0 < 4) (hm j)
  let _ := hP.uniform_probability hm0
  let M := meanWidth P m i
  let D := (m i : ℝ)
  have hM : 0 < M := hP.meanWidth_pos hm0 i
  have hD : 0 < D := by unfold D; exact_mod_cast hm0 i
  have hR := (Prior.radius_estimate hP (fun j => le_trans (by decide : 2 ≤ 4) (hm j)) i).1
  have hw : second P m i - M ^ 2 ≤ 8 / D * M ^ 2 := by
    have hv := Prior.v_le hP hm i
    rw [v, var_formula hP hm0] at hv
    exact (div_le_iff₀ (sq_pos_of_pos hM)).mp hv
  have hfrac : D / (D + 2) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [integral_sq_about hR, Prior.second_radius hP (hm0 i), Prior.mean_radius hP (hm0 i)]
  calc
    _ ≤ second P m i - 2 * M * (M * (D / (D + 1))) + M ^ 2 :=
      add_le_add (sub_le_sub (mul_le_of_le_one_right (second_pos hP hm0 i).le hfrac)
        le_rfl) le_rfl
    _ = (second P m i - M ^ 2) + 2 * M ^ 2 / (D + 1) := by field_simp; ring
    _ ≤ 8 / D * M ^ 2 + 2 * M ^ 2 / D :=
      add_le_add hw (div_le_div_of_nonneg_left (by positivity) hD (by linarith))
    _ = 10 * M ^ 2 / D := by ring

/-- Under admissibility and block sizes at least four, a sufficiently large selected
block has a positive nondecreasing normalized radius density up to the lower-tail cutoff. -/
theorem radiusPDF_pos_monotoneOn (hP : Admissible P) (hm : ∀ j, 4 ≤ m j) (i : Fin k)
    (hlarge : 192 * 10 < (m i : ℝ) ^ (1 / 3 : ℝ)) :
    let M := meanWidth P m i
    let δ := (m i : ℝ) ^ (-1 / 3 : ℝ)
    (∀ x ∈ Ioc 0 (M * (1 - δ / 4)), 0 < Projection.radiusPDF P m i x) ∧
      MonotoneOn (Projection.radiusPDF P m i) (Ioc 0 (M * (1 - δ / 4))) := by
  have hm0 : ∀ j, 0 < m j := fun j => lt_of_lt_of_le (by decide : 0 < 4) (hm j)
  let _ := hP.uniform_probability hm0
  let M := meanWidth P m i
  let ν := (uniform (body P m)).map (fun x => radius x i)
  have hr : Measurable (fun x : Point m => radius x i) :=
    ((continuous_apply i).comp continuous_radius).measurable
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
  have hν : HasDensityOnPos ν (Projection.radiusPDF P m i) := by
    unfold HasDensityOnPos ν
    rw [Projection.map_radius_pdf hP (hm0 i)]
  have hs : AEStronglyMeasurable (fun x => (x - M) ^ 2) ν :=
    (show Continuous (fun x : ℝ => (x - M) ^ 2) by fun_prop).aestronglyMeasurable
  have hint : Integrable (fun x => (x - M) ^ 2) ν := by
    have hR := (Prior.radius_estimate hP (fun j => le_trans (by decide : 2 ≤ 4) (hm j)) i).1
    exact (integrable_map_measure hs hr.aemeasurable).mpr
      ((hR.sub (memLp_const M)).integrable_sq)
  have hmom : (∫ x, (x - M) ^ 2 ∂ν) ≤ 10 * M ^ 2 / (m i : ℝ) := by
    unfold ν
    rw [integral_map hr.aemeasurable hs]
    exact radius_moment_le hP hm i
  have hA := div_pos (Nat.cast_pos.mpr (hm0 i)) (Projection.mass_pos hP m i)
  exact pos_monotoneOn_of_moment (hm0 i) hlarge (hP.meanWidth_pos hm0 i) hν hA
    (Projection.S_nonneg P m i) (Projection.S_antitone hP m i) (Projection.S_logConcave hP m i)
    (fun _ hx => Projection.radiusPDF_of_pos P m i hx) hint hmom

/-- Section 2 lower-tail premise for an admissible body. If all block sizes are at least
four and `(m i)^(1/3) > 192 * 10`, projection survival is positive and its radial
weight is nondecreasing through the cutoff, including the right endpoint. -/
theorem projection_pos_monotoneOn (hP : Admissible P) (hm : ∀ j, 4 ≤ m j) (i : Fin k)
    (hlarge : 192 * 10 < (m i : ℝ) ^ (1 / 3 : ℝ)) :
    let M := meanWidth P m i
    let δ := (m i : ℝ) ^ (-1 / 3 : ℝ)
    (∀ x ∈ Ioc 0 (M * (1 - δ / 4)), 0 < Projection.S P m i x) ∧
      MonotoneOn (fun t => t ^ (m i - 1) * Projection.S P m i t)
        (Ioc 0 (M * (1 - δ / 4))) := by
  obtain ⟨hpos, hmono⟩ := radiusPDF_pos_monotoneOn hP hm i hlarge
  have hi : 0 < m i := lt_of_lt_of_le (by decide : 0 < 4) (hm i)
  have hA := div_pos (Nat.cast_pos.mpr hi) (Projection.mass_pos hP m i)
  constructor
  · intro x hx
    have hp := hpos x hx
    rw [Projection.radiusPDF_of_pos P m i hx.1] at hp
    exact pos_of_mul_pos_right hp (mul_pos hA (pow_pos hx.1 _)).le
  · intro x hx y hy hxy
    have h := hmono hx hy hxy
    rw [Projection.radiusPDF_of_pos P m i hx.1, Projection.radiusPDF_of_pos P m i hy.1,
      mul_assoc, mul_assoc] at h
    exact le_of_mul_le_mul_left h hA

end BlockMax.Monotone
