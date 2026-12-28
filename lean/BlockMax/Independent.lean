-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Width
public import BlockMax.Relative

/-! # The block law under uniform volume

Version 1.00. Scaling one block preserves all other coordinates and gives the exact
distribution of its radius divided by the permitted radius, including the endpoint zero.
-/

@[expose] public section
noncomputable section

namespace BlockMax.Independent

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

/-- The fraction of the permitted radius attained by block `i`. -/
def fraction (P : Set (Radii k)) (i : Fin k) (x : Point m) : ℝ :=
  radius x i / permitted P i x

/-- An admissible set has the compact down-set structure used in Section 3. -/
theorem compactDownSet (hP : Admissible P) : Relative.CompactDownSet P :=
  ⟨hP.compact, fun {_} h => hP.nonneg _ h, fun {_ _} h h₀ hle => hP.down _ h _ h₀ hle⟩

/-- On an admissible set, inserting zero in a section leaves its supremum unchanged. -/
theorem width_eq_sectionWidth (hP : Admissible P) (i : Fin k) :
    width P i = Relative.sectionWidth P i := by
  funext r
  unfold width Relative.sectionWidth
  rcases eq_empty_or_nonempty {t : ℝ | Function.update r i t ∈ P} with he | ⟨t, ht⟩
  · simp [he, Real.sSup_empty]
  have h₀ : 0 ≤ Function.update r i t := hP.nonneg _ ht
  have hz : (0 : ℝ) ∈ {u : ℝ | Function.update r i u ∈ P} :=
    hP.down _ ht _ (le_update_iff.mpr ⟨le_rfl, (le_update_iff.mp h₀).2⟩)
      (update_le_update_iff'.mpr (le_update_iff.mp h₀).1)
  rw [insert_eq_of_mem hz]

/-- For admissible `P`, the actual permitted radius is measurable on the whole space. -/
theorem measurable_permitted (hP : Admissible P) (i : Fin k) :
    Measurable (permitted (m := m) P i) := by
  change Measurable (width P i ∘ radius (m := m))
  rw [width_eq_sectionWidth hP]
  exact ((compactDownSet hP).measurable_width i).comp continuous_radius.measurable

/-- For admissible `P`, the fraction is measurable even at zero widths. -/
theorem measurable_fraction (hP : Admissible P) (i : Fin k) :
    Measurable (fraction (m := m) P i) :=
  ((measurable_pi_apply i).comp continuous_radius.measurable).div (measurable_permitted hP i)

/-- On the body, a nonnegative threshold can be multiplied by the width even when it vanishes. -/
theorem fraction_le_iff (hP : Admissible P) {x : Point m} (hx : x ∈ body P m)
    (i : Fin k) {u : ℝ} (hu : 0 ≤ u) :
    fraction P i x ≤ u ↔ radius x i ≤ u * permitted P i x := by
  have hr : radius x i ≤ permitted P i x := hP.le_width hx i
  have hn : 0 ≤ radius x i := radius_nonneg x i
  rcases (hn.trans hr).eq_or_lt with hz | hp
  · have he : radius x i = 0 := le_antisymm (hr.trans_eq hz.symm) hn
    simp [fraction, he, hu, ← hz]
  exact div_le_iff₀ hp

/-- On the body of an admissible set, the fraction lies in the closed unit interval. -/
theorem fraction_mem (hP : Admissible P) {x : Point m} (hx : x ∈ body P m) (i : Fin k) :
    fraction P i x ∈ Icc (0 : ℝ) 1 := by
  have hr : radius x i ≤ permitted P i x := hP.le_width hx i
  have hn : 0 ≤ radius x i := radius_nonneg x i
  exact ⟨div_nonneg hn (hn.trans hr), (fraction_le_iff hP hx i zero_le_one).mpr
    (by rwa [one_mul])⟩

/-- Every point in the body satisfies the radius factorization, including degenerate fibers. -/
theorem radius_eq_mul (hP : Admissible P) {x : Point m} (hx : x ∈ body P m) (i : Fin k) :
    radius x i = permitted P i x * fraction P i x := by
  have hr : radius x i ≤ permitted P i x := hP.le_width hx i
  by_cases hz : permitted P i x = 0
  · rw [hz, zero_mul]
    exact le_antisymm (hr.trans_eq hz) (radius_nonneg x i)
  exact (mul_div_cancel₀ _ hz).symm

/-- Diagonal linear map multiplying just the coordinates of block `i` by `u`. -/
def dilate (i : Fin k) (u : ℝ) : Point m →ₗ[ℝ] Point m :=
  (Matrix.diagonal (fun p : Coord m => if p.1 = i then u else 1)).mulVecLin

/-- The diagonal entries of a block dilation. -/
theorem dilate_apply (i : Fin k) (u : ℝ) (x : Point m) (p : Coord m) :
    dilate i u x p = (if p.1 = i then u else 1) * x p :=
  Matrix.mulVec_diagonal _ _ _

/-- There are exactly `m i` scaled coordinates. -/
theorem det_dilate (i : Fin k) (u : ℝ) :
    LinearMap.det (dilate (m := m) i u) = u ^ m i := by
  rw [dilate, Matrix.det_mulVecLin, Matrix.det_diagonal, Fintype.prod_sigma,
    Finset.prod_eq_single i]
  · simp [Finset.prod_const]
  · intro j _ hj
    simp [hj]
  · simp

/-- Nonnegative block dilations scale volume by the dimension power, including at zero. -/
theorem volume_dilate (i : Fin k) {u : ℝ} (hu : 0 ≤ u) (s : Set (Point m)) :
    volume (dilate i u '' s) = ENNReal.ofReal (u ^ m i) * volume s := by
  rw [Measure.addHaar_image_linearMap, det_dilate, abs_of_nonneg (pow_nonneg hu _)]

/-- For a nonnegative dilation the same factor acts on the selected radius. -/
theorem radius_dilate (i : Fin k) {u : ℝ} (hu : 0 ≤ u) (x : Point m) :
    radius (dilate i u x) = Function.update (radius x) i (u * radius x i) := by
  funext j
  by_cases he : j = i
  · subst j
    rw [Function.update_self]
    have h : (fun l : Fin (m i) => dilate i u x ⟨i, l⟩) =
        u • (fun l : Fin (m i) => x ⟨i, l⟩) := by
      funext l
      simp [dilate_apply]
    rw [radius, h, norm_smul, Real.norm_of_nonneg hu]
    rfl
  · simp [radius, dilate_apply, he]

/-- A block dilation preserves its own permitted radius because the other radii stay fixed. -/
theorem permitted_dilate (P : Set (Radii k)) (i : Fin k) {u : ℝ} (hu : 0 ≤ u) (x : Point m) :
    permitted P i (dilate i u x) = permitted P i x := by
  simp only [permitted, width, radius_dilate i hu, Function.update_idem]

/-- On the sublevel set, scaling by the reciprocal stays in the body and recovers the point.
When `u = 0`, the entire selected block already vanishes. -/
private theorem dilate_preimage (hP : Admissible P) {x : Point m} (hx : x ∈ body P m)
    (i : Fin k) {u : ℝ} (hu : 0 ≤ u) (hx₁ : fraction P i x ≤ u) :
    dilate i u⁻¹ x ∈ body P m ∧ dilate i u (dilate i u⁻¹ x) = x := by
  have hr := (fraction_le_iff hP hx i hu).mp hx₁
  have hn : 0 ≤ radius x i := radius_nonneg x i
  constructor
  · rw [body, mem_preimage, radius_dilate i (inv_nonneg.mpr hu), hP.fiber_iff hx]
    refine ⟨mul_nonneg (inv_nonneg.mpr hu) hn, ?_⟩
    rcases hu.eq_or_lt with he | hp
    · have hb : 0 ≤ permitted P i x := hn.trans (hP.le_width hx i)
      simpa [← he, permitted] using hb
    exact (inv_mul_le_iff₀ hp).mpr hr
  · funext p
    rcases p with ⟨j,l⟩
    by_cases he : j = i
    · subst j
      rcases hu.eq_or_lt with hz | hp
      · have hr₀ : radius x i = 0 := le_antisymm (by simpa [← hz] using hr) hn
        have hzero : (fun l : Fin (m i) => x ⟨i,l⟩) = 0 := norm_eq_zero.mp hr₀
        have hl : x ⟨i,l⟩ = 0 := congrFun hzero l
        simp [dilate_apply, hl]
      · simp [dilate_apply, hp.ne']
    · simp [dilate_apply, he]

/-- Within any event stable under nonnegative block dilations, scaling the body by
`u ∈ [0,1]` gives exactly the event that the fraction is at most `u`. -/
theorem image_dilate (hP : Admissible P) (i : Fin k) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {s : Set (Point m)} (hs : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ s, dilate i t x ∈ s) :
    dilate i u '' (s ∩ body P m) = (fraction P i ⁻¹' Iic u ∩ s) ∩ body P m := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxs,hx⟩, rfl⟩
    have hr : radius x i ≤ permitted P i x := hP.le_width hx i
    have hn : 0 ≤ radius x i := radius_nonneg x i
    have hy : dilate i u x ∈ body P m := by
      rw [body, mem_preimage, radius_dilate i hu.1, hP.fiber_iff hx]
      exact ⟨mul_nonneg hu.1 hn, (mul_le_of_le_one_left hn hu.2).trans hr⟩
    refine ⟨⟨(fraction_le_iff hP hy i hu.1).mpr ?_, hs u hu.1 x hxs⟩, hy⟩
    rw [permitted_dilate P i hu.1, radius_dilate i hu.1, Function.update_self]
    exact mul_le_mul_of_nonneg_left hr hu.1
  · rintro ⟨⟨hyu,hys⟩,hy⟩
    obtain ⟨hx,he⟩ := dilate_preimage hP hy i hu.1 hyu
    exact ⟨_, ⟨hs u⁻¹ (inv_nonneg.mpr hu.1) y hys, hx⟩, he⟩

/-- The exact sublevel probability inside any event stable under nonnegative dilations. -/
theorem measure_inter_fraction_le (hP : Admissible P) (i : Fin k)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {s : Set (Point m)}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ s, dilate i t x ∈ s) :
    uniform (body P m) (fraction P i ⁻¹' Iic u ∩ s) =
      ENNReal.ofReal (u ^ m i) * uniform (body P m) s := by
  simp only [uniform, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (hP.body_closed m).measurableSet]
  rw [← image_dilate hP i hu hs, volume_dilate i hu.1, mul_left_comm]

/-- An admissible body has a probability law even if some other blocks have size zero. -/
theorem uniform_probability (hP : Admissible P) (m : Fin k → ℕ) :
    IsProbabilityMeasure (uniform (body P m)) := by
  obtain ⟨r,hr⟩ := hP.interior
  let s := ⋂ i, {x : Point m | radius x i < r i}
  have ho : IsOpen s := isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i).comp continuous_radius) continuous_const
  have hz : (0 : Point m) ∈ s := by
    refine mem_iInter.mpr fun i => ?_
    change ‖(0 : Fin (m i) → ℝ)‖ < r i
    rw [norm_zero]
    exact Level.pos_of_mem_interior hP.nonneg hr i
  have hsub : s ⊆ body P m := fun x hx =>
    hP.down _ (interior_subset hr) _ (radius_nonneg x)
      (fun i => le_of_lt (mem_iInter.mp hx i))
  have hv := (ho.measure_pos volume ⟨0,hz⟩).trans_le (measure_mono hsub)
  constructor
  rw [uniform, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    smul_eq_mul, ENNReal.inv_mul_cancel hv.ne' (hP.body_compact m).measure_lt_top.ne]

/-- For the uniform law of an admissible body, the CDF on `[0,1]` is the block-size power. -/
theorem measure_fraction_le (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    uniform (body P m) {x | fraction P i x ≤ u} = ENNReal.ofReal (u ^ m i) := by
  let _ := uniform_probability hP m
  change uniform (body P m) (fraction P i ⁻¹' Iic u) = _
  simpa only [inter_univ, measure_univ, mul_one] using
    measure_inter_fraction_le (m := m) hP i hu (s := univ) (fun _ _ _ _ => mem_univ _)

/-- Real-valued form of the CDF for `Relative.Inputs.of_downSet`. -/
theorem cdf (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    (uniform (body P m)).real {x | fraction P i x ≤ u} = u ^ m i := by
  rw [Measure.real, measure_fraction_le hP m i hu, ENNReal.toReal_ofReal (pow_nonneg hu.1 _)]

/-- In a positive-dimensional block, the fraction is almost surely positive. -/
theorem ae_fraction_pos (hP : Admissible P) {i : Fin k} (hi : 0 < m i) :
    ∀ᵐ x ∂uniform (body P m), 0 < fraction P i x := by
  rw [ae_iff]
  simp only [not_lt, measure_fraction_le hP m i (left_mem_Icc.mpr zero_le_one),
    zero_pow hi.ne', ENNReal.ofReal_zero]

/-- In the uniform law of an admissible body the fraction is almost surely at most one. -/
theorem ae_fraction_le_one (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    ∀ᵐ x ∂uniform (body P m), fraction P i x ≤ 1 :=
  (hP.ae_body m).mono fun _ hx => (fraction_mem hP hx i).2

/-- The almost sure factorization under the uniform law of an admissible body. -/
theorem ae_radius_eq_mul (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    ∀ᵐ x ∂uniform (body P m), radius x i = permitted P i x * fraction P i x :=
  (hP.ae_body m).mono fun _ hx => radius_eq_mul hP hx i

/-- The joint probability factors on every real half-line, by the unit-interval support. -/
private theorem inter_Iic (hP : Admissible P) (i : Fin k) (u : ℝ) {s : Set (Point m)}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ s, dilate i t x ∈ s) :
    uniform (body P m) (fraction P i ⁻¹' Iic u ∩ s) =
      uniform (body P m) (fraction P i ⁻¹' Iic u) * uniform (body P m) s := by
  let _ := uniform_probability hP m
  rcases lt_or_ge u 0 with hu | hu
  · have hz : uniform (body P m) (fraction P i ⁻¹' Iic u) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hP.ae_body m] with x hx
      exact not_le.mpr (hu.trans_le (fraction_mem hP hx i).1)
    rw [hz, zero_mul]
    exact measure_mono_null inter_subset_left hz
  rcases le_or_gt u 1 with hu' | hu'
  · rw [measure_inter_fraction_le hP i ⟨hu,hu'⟩ hs]
    have he : uniform (body P m) (fraction P i ⁻¹' Iic u) = ENNReal.ofReal (u ^ m i) :=
      measure_fraction_le hP m i ⟨hu,hu'⟩
    rw [he]
  · have he : fraction P i ⁻¹' Iic u =ᵐ[uniform (body P m)] univ := by
      filter_upwards [ae_fraction_le_one hP m i] with x hx
      exact ⟨fun _ => mem_univ _, fun _ => hx.trans hu'.le⟩
    rw [measure_congr he, measure_univ, one_mul]
    apply measure_congr
    filter_upwards [ae_fraction_le_one hP m i] with x hx
    exact and_iff_right (show x ∈ fraction P i ⁻¹' Iic u from hx.trans hu'.le)

/-- Any observation unchanged by nonnegative dilations of block `i` is independent of
its fraction under the uniform law of an admissible body. -/
theorem indepFun_of_dilate (hP : Admissible P) (i : Fin k)
    {β : Type*} [MeasurableSpace β] {f : Point m → β}
    (hf : ∀ t : ℝ, 0 ≤ t → ∀ x, f (dilate i t x) = f x) :
    IndepFun f (fraction P i) (uniform (body P m)) := by
  let μ := uniform (body P m)
  let _ : IsProbabilityMeasure μ := uniform_probability hP m
  have hT : Measurable (fraction (m := m) P i) := measurable_fraction hP i
  apply IndepFun.symm
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro t s ht _
  have hs : ∀ u : ℝ, 0 ≤ u → ∀ x ∈ f ⁻¹' s, dilate i u x ∈ f ⁻¹' s := by
    intro u hu x hx
    rwa [mem_preimage, hf u hu]
  have he : (μ.restrict (f ⁻¹' s)).map (fraction P i) =
      μ (f ⁻¹' s) • μ.map (fraction P i) := by
    apply Measure.ext_of_Iic
    intro u
    rw [Measure.map_apply hT measurableSet_Iic, Measure.restrict_apply (hT measurableSet_Iic),
      smul_apply, smul_eq_mul, Measure.map_apply hT measurableSet_Iic, mul_comm]
    exact inter_Iic hP i u hs
  have h : (μ.restrict (f ⁻¹' s)).map (fraction P i) t =
      (μ (f ⁻¹' s) • μ.map (fraction P i)) t := congrArg (fun ν : Measure ℝ => ν t) he
  rw [Measure.map_apply hT ht, Measure.restrict_apply (hT ht), smul_apply, smul_eq_mul,
    Measure.map_apply hT ht, mul_comm] at h
  exact h

/-- All raw coordinates outside block `i`, with their original coordinate indices. -/
def otherBlocks (i : Fin k) (x : Point m) : {p : Coord m // p.1 ≠ i} → ℝ :=
  fun p => x p.val

/-- The raw coordinates outside any fixed block form a measurable vector. -/
theorem measurable_otherBlocks (i : Fin k) : Measurable (otherBlocks (m := m) i) :=
  Measurable.of_eval fun p => measurable_pi_apply p.val

/-- The zeroed vector of other radii is measurable for any block sizes. -/
theorem measurable_otherRadii (i : Fin k) :
    Measurable (Relative.otherRadii (fun j (x : Point m) => radius x j) i) :=
  (continuous_radius.update i continuous_const).measurable

/-- The Section 2 law for all other raw coordinates jointly, for every admissible body. -/
theorem indepFun_otherBlocks (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    IndepFun (otherBlocks i) (fraction P i) (uniform (body P m)) := by
  apply indepFun_of_dilate hP
  intro t _ x
  funext p
  simp [otherBlocks, dilate_apply, p.property]

/-- Independence in the exact zeroed-radius convention of `Relative.Inputs.of_downSet`. -/
theorem indepFun_otherRadii (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    IndepFun (Relative.otherRadii (fun j x => radius x j) i) (fraction P i)
      (uniform (body P m)) := by
  apply indepFun_of_dilate hP
  intro t ht x
  simp only [Relative.otherRadii, radius_dilate i ht, Function.update_idem]

/-- For admissible `P`, the width and the fraction of a block are independent. -/
theorem indepFun_permitted (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    IndepFun (permitted P i) (fraction P i) (uniform (body P m)) :=
  indepFun_of_dilate hP i fun _ ht => permitted_dilate P i ht

/-- A positive-dimensional block has positive radius almost surely. -/
theorem ae_radius_pos (hP : Admissible P) {i : Fin k} (hi : 0 < m i) :
    ∀ᵐ x ∂uniform (body P m), 0 < radius x i := by
  filter_upwards [ae_fraction_pos hP hi] with x hx
  refine (show 0 ≤ radius x i from radius_nonneg x i).lt_of_ne ?_
  intro hz
  simp [fraction, ← hz] at hx

/-- A positive-dimensional block has positive permitted radius almost surely. -/
theorem ae_permitted_pos (hP : Admissible P) {i : Fin k} (hi : 0 < m i) :
    ∀ᵐ x ∂uniform (body P m), 0 < permitted P i x := by
  filter_upwards [ae_radius_pos hP hi, hP.ae_body m] with x hr hx
  exact hr.trans_le (hP.le_width hx i)

/-- Section 2 for one positive-dimensional block of any admissible body. -/
theorem block_law (hP : Admissible P) {i : Fin k} (hi : 0 < m i) :
    IndepFun (otherBlocks i) (fraction P i) (uniform (body P m)) ∧
    IndepFun (Relative.otherRadii (fun j x => radius x j) i) (fraction P i)
      (uniform (body P m)) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, (uniform (body P m)).real {x | fraction P i x ≤ u} = u ^ m i) ∧
    ∀ᵐ x ∂uniform (body P m), 0 < fraction P i x ∧ fraction P i x ≤ 1 ∧
      radius x i = permitted P i x * fraction P i x := by
  refine ⟨indepFun_otherBlocks hP m i, indepFun_otherRadii hP m i, cdf hP m i, ?_⟩
  filter_upwards [ae_fraction_pos hP hi, ae_fraction_le_one hP m i,
    ae_radius_eq_mul hP m i] with x hp hu he
  exact ⟨hp, hu, he⟩

section RelativeInputs

/-- For admissible `P`, each permitted radius is almost surely the greatest in its section. -/
theorem ae_isGreatest (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    ∀ᵐ x ∂uniform (body P m), IsGreatest {t : ℝ | Function.update (radius x) i t ∈ P}
      (permitted P i x) := by
  filter_upwards [hP.ae_body m] with x hx
  exact ⟨hP.width_mem hx i, fun t ht => ((hP.fiber_iff hx i t).mp ht).2⟩

/-- A coordinate bound on admissible `P` supplies the width bound for Section 3. -/
theorem blockData (hP : Admissible P) (m : Fin k → ℕ) {K : ℝ}
    (hK : ∀ r ∈ P, ∀ i, r i ≤ K) :
    Relative.BlockData (uniform (body P m)) (permitted P) (fun i x => radius x i)
      (fraction P) K := by
  refine ⟨measurable_permitted hP, fun i => (measurable_pi_apply i).comp continuous_radius.measurable,
    measurable_fraction hP, ?_, ?_, ae_radius_eq_mul hP m⟩
  · intro i
    filter_upwards [hP.ae_body m] with x hx
    refine ⟨(radius_nonneg x i).trans (hP.le_width hx i), ?_⟩
    simpa only [permitted, Function.update_self] using hK _ (hP.width_mem hx i) i
  · exact fun i => (hP.ae_body m).mono fun _ hx => fraction_mem hP hx i

/-- Product normalization at one bounds every admissible coordinate by the block count. -/
theorem le_blockCount (hP : Admissible P) (h1 : AtOne P) (r : Radii k) (hr : r ∈ P)
    (i : Fin k) : r i ≤ (k : ℝ) := by
  have hm : ∀ x ∈ P, (∏ j, x j) ≤ ∏ j, (1 : Radii k) j := by
    simpa using h1.2
  have hsum : (∑ j, r j) ≤ (k : ℝ) := by
    simpa using Level.sum_div_le_of_prod_max hP.convex h1.1 (by simp) hm hr
  exact (Finset.single_le_sum (fun j _ => hP.nonneg _ hr j) (Finset.mem_univ i)).trans hsum

/-- The block data of a product-normalized admissible body, with the uniform bound `k`. -/
theorem blockData_atOne (hP : Admissible P) (h1 : AtOne P) (m : Fin k → ℕ) :
    Relative.BlockData (uniform (body P m)) (permitted P) (fun i x => radius x i)
      (fraction P) k :=
  blockData hP m (le_blockCount hP h1)

/-- Admissibility alone yields the monotone section law of Section 3. -/
theorem sectionLaw (hP : Admissible P) (m : Fin k → ℕ) :
    Relative.SectionLaw (uniform (body P m)) (permitted P) (fraction P) := by
  obtain ⟨K, hK⟩ := hP.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  have hb : ∀ r ∈ P, ∀ i, r i ≤ K := fun r hr i =>
    (le_abs_self _).trans ((norm_le_pi_norm r i).trans (hK r hr))
  exact Relative.sectionLaw_of_downSet (blockData hP m hb) (compactDownSet hP)
    (indepFun_otherRadii hP m) (ae_isGreatest hP m)

variable {d : ℕ} {σ H A₀ C a D c : ℝ}

local notation "μ" => uniform (body P (equal k d))

/-- For an admissible, normalized body with equal blocks, only the scale, radius mean,
width tail and fourth moment estimates remain to construct the Section 3 inputs. -/
theorem relativeInputs (hP : Admissible P) (h1 : AtOne P) (hk : 1 ≤ k)
    (hc : 0 < c) (hscale : c ≤ d * σ)
    (hr : ∀ i, |(∫ x, radius x i ∂μ) - 1| ≤ H * σ)
    (htail : ∀ i, ∀ A ≥ A₀, (∫ x in Relative.tailSet μ (permitted P i) (A * σ),
      Relative.sqDev μ (permitted P i) x ∂μ) ≤ C * Real.exp (-a * A) * Var[permitted P i; μ])
    (h4 : ∀ i, (∫ x, max (permitted P i x - meanWidth P (equal k d) i) 0 ^ 4 ∂μ) ≤
      D * Var[permitted P i; μ] ^ 2) :
    Relative.Inputs μ (permitted P) (fun i x => radius x i) (fraction P) d σ k
      (H + k / c) A₀ C a D c := by
  let _ := uniform_probability hP (equal k d)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  exact Relative.Inputs.of_downSet (blockData_atOne hP h1 (equal k d)) (compactDownSet hP)
    (indepFun_otherRadii hP _) (ae_isGreatest hP _) hk' hc hscale hr
    (fun i t ht => (cdf hP (equal k d) i t ht).le) htail h4

end RelativeInputs

end BlockMax.Independent
