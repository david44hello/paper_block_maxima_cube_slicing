-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.MidReference
public import BlockMax.Channel
public import BlockMax.PairSlice
public import BlockMax.HalfLength

@[expose] public section
noncomputable section

namespace BlockMax.GivenRest

open MeasureTheory ProbabilityTheory Set Filter Symbols
open scoped ENNReal

/-! # Conditioning on the other coordinates

Version 1.00. Split both body samples and the auxiliary cube at one coordinate.
On every nonempty section the three free variables range over a product of intervals.
-/

variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)}

private def averageMass (d j : ℕ) (a b : ℝ) : ℝ :=
  ∫ u, symbolMass d j u * Scalar.f a b u

/-- Positive half-widths give a probability density, preserving both channel bounds. -/
private theorem averageMass_bounds (d j : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    averageMass d j a b ∈ Icc (0 : ℝ) 1 ∧
      (j ≤ scales d → mesh (scales d) ^ 2 / 4 ≤ averageMass d j a b) := by
  have hf := (Scalar.integrable_trapezoid ha hb).1
  have hn := Scalar.f_nonneg ha hb
  have h0 (u : ℝ) := mul_nonneg (Channel.symbolMass_nonneg d j u) (hn u)
  have h1 (u : ℝ) : symbolMass d j u * Scalar.f a b u ≤ Scalar.f a b u :=
    mul_le_of_le_one_left (hn u) (Channel.symbolMass_le_one d j u)
  have hi : Integrable (fun u => symbolMass d j u * Scalar.f a b u) := by
    apply hf.mono' ((Channel.continuous_symbolMass d j).measurable.mul
      ((Scalar.continuous_ℓ a b).measurable.div_const _)).aestronglyMeasurable
    exact ae_of_all _ fun u => (Real.norm_of_nonneg (h0 u)).le.trans (h1 u)
  unfold averageMass
  refine ⟨⟨integral_nonneg h0, (integral_mono hi hf h1).trans_eq (Scalar.trapezoid ha hb).1⟩,
    fun hj => ?_⟩
  have hl := integral_mono (hf.const_mul (mesh (scales d) ^ 2 / 4)) hi
    (fun u => mul_le_mul_of_nonneg_right (Channel.symbolMass_uniform_lower hj u).2 (hn u))
  rwa [integral_const_mul, (Scalar.trapezoid ha hb).1, mul_one] at hl

/-- Rescaling both positive widths and the input by the same positive mean. -/
private theorem density_scale {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (u : ℝ) :
    Scalar.f (a / w) (b / w) (u / w) = w * Scalar.f a b u := by
  have hmax (x y : ℝ) : max (x / w) (y / w) = max x y / w := by
    simp only [div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr hw.le)]
  have hR : Scalar.R (a / w) (b / w) = Scalar.R a b / w := by unfold Scalar.R; ring
  have hH : Scalar.H (a / w) (b / w) = Scalar.H a b / w := by unfold Scalar.H; ring
  have hL : Scalar.ℓ (a / w) (b / w) (u / w) = Scalar.ℓ a b u / w := by
    unfold Scalar.ℓ
    rw [hR, hH, abs_div, abs_div, abs_of_pos hw, hmax, ← sub_div]
    change max _ 0 = max _ 0 / w
    simpa only [zero_div] using
      hmax (Scalar.R a b - max |u| |Scalar.H a b|) 0
  unfold Scalar.f
  rw [hL]
  field_simp

/-- Substitution by a positive mean in the scalar midpoint integral. -/
private theorem averageMass_scale (d j : ℕ) {a b w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : 0 < w) :
    (∫ u, symbolMass d j (u / w) * Scalar.f a b u) = averageMass d j (a / w) (b / w) := by
  apply mul_left_cancel₀ hw.ne'
  unfold averageMass
  have h := Measure.integral_comp_div
    (fun u => symbolMass d j u * Scalar.f (a / w) (b / w) u) w
  rw [abs_of_pos hw, smul_eq_mul] at h
  rw [← integral_const_mul, ← h]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [density_scale ha hb hw]
  ring

section Box

variable {ι : Type} [Fintype ι]

private abbrev Three (ι : Type) := ((ι → ℝ) × (ι → ℝ)) × (ι → ℝ)

private def window (a b : ι → ℝ) : Set (Three ι) :=
  (Icc (-a) a ×ˢ Icc (-b) b) ×ˢ Icc 0 1

private def success (d j : ℕ) (w : ℝ) (i : ι) : Set (Three ι) :=
  {p | observe d ((p.1.1 i + p.1.2 i) / (2 * w)) (p.2 i) = j}

/-- The two endpoint normalizations are constant factors on the product domain. -/
private theorem product_eq (A B : Set (ι → ℝ)) :
    ((uniform A).prod (uniform B)).prod (volume.restrict (Icc (0 : ι → ℝ) 1)) =
      (volume A)⁻¹ • (volume B)⁻¹ • volume.restrict ((A ×ˢ B) ×ˢ Icc 0 1) := by
  unfold uniform
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_smul_left,
    Measure.prod_smul_left, Measure.prod_restrict, Measure.prod_restrict]
  rfl

/-- Each noise coordinate of a finite unit cube has the prescribed channel frequencies. -/
private theorem integral_noise (d j : ℕ) (x : ℝ) (i : ι) :
    (∫ v in Icc (0 : ι → ℝ) 1,
      {z | observe d x (z i) = j}.indicator (1 : (ι → ℝ) → ℝ) v) = symbolMass d j x := by
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν, Measure.restrict_apply, Real.volume_Icc]⟩
  have he : volume.restrict (Icc (0 : ι → ℝ) 1) = Measure.pi (fun _ : ι => ν) := by
    rw [volume_pi, ← pi_univ_Icc, Measure.restrict_pi_pi]
    rfl
  have hs : MeasurableSet {u | observe d x u = j} :=
    measurableSet_eq.preimage (Channel.measurable_observe_right d x)
  have ht : MeasurableSet {z : ι → ℝ | observe d x (z i) = j} :=
    hs.preimage (measurable_pi_apply i)
  rw [integral_indicator_one ht, he, measureReal_def]
  change ((Measure.pi fun _ : ι => ν) (Function.eval i ⁻¹' {u | observe d x u = j})).toReal = _
  rw [← Measure.map_apply (measurable_pi_apply i) hs, (measurePreserving_eval _ i).map_eq]
  exact Channel.measureReal_observe_eq d j x

/-- For positive boxes the normalized midpoint has the rescaled trapezoid law. -/
private theorem integral_pair (d j : ℕ) {a b : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) {w : ℝ} (hw : 0 < w) (i : ι) :
    (∫ p, symbolMass d j ((p.1 i + p.2 i) / (2 * w))
      ∂(uniform (Icc (-a) a)).prod (uniform (Icc (-b) b))) =
      averageMass d j (a i / w) (b i / w) := by
  let g := fun u : ℝ => symbolMass d j (u / w)
  have hg : Measurable g :=
    (Channel.continuous_symbolMass d j).measurable.comp (measurable_id.div_const w)
  have hmid : Measurable (fun p : (ι → ℝ) × (ι → ℝ) => (p.1 i + p.2 i) / 2) := by
    fun_prop
  simp_rw [div_mul_eq_div_div]
  change (∫ p, g ((p.1 i + p.2 i) / 2)
    ∂(uniform (Icc (-a) a)).prod (uniform (Icc (-b) b))) = _
  have hf : Measurable (fun u => ENNReal.ofReal (Scalar.f (a i) (b i) u)) :=
    ((Scalar.continuous_ℓ _ _).measurable.div_const _).ennreal_ofReal
  rw [← integral_map hmid.aemeasurable hg.aestronglyMeasurable, PairSlice.map_midpoint_coord ha hb i,
    integral_withDensity_eq_integral_toReal_smul hf (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← averageMass_scale d j (ha i) (hb i) hw]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Scalar.f_nonneg (ha i) (hb i) u), smul_eq_mul, mul_comm]

/-- Positive widths allow normalization of both endpoints. -/
private theorem box_pos {a : ι → ℝ} (ha : ∀ i, 0 < a i) : 0 < volume (Icc (-a) a) := by
  refine (ENNReal.toReal_pos_iff.mp ?_).1
  rw [← Measure.real, CubeGap.volume_real_symm ha]
  exact Finset.prod_pos fun i _ => mul_pos (by norm_num) (ha i)

/-- Averaging over both independent boxes and the auxiliary cube. -/
private theorem integral_window_pos (d j : ℕ) {a b : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) {w : ℝ} (hw : 0 < w) (i : ι) :
    (∫ _ in window a b, averageMass d j (a i / w) (b i / w)) =
      ∫ p in window a b, (success d j w i).indicator 1 p := by
  have hA := box_pos ha
  have hB := box_pos hb
  have hμ := MidpointLaw.uniform_probability hA isCompact_Icc.measure_lt_top
  have hν := MidpointLaw.uniform_probability hB isCompact_Icc.measure_lt_top
  have hη : IsProbabilityMeasure (volume.restrict (Icc (0 : ι → ℝ) 1)) := by
    constructor
    simp [Measure.restrict_apply, Real.volume_Icc_pi]
  let μ := ((uniform (Icc (-a) a)).prod (uniform (Icc (-b) b))).prod
    (volume.restrict (Icc (0 : ι → ℝ) 1))
  have hs : MeasurableSet (success d j w i) := by
    apply MeasurableSet.preimage (measurableSet_singleton j)
    exact Channel.measurable_observe_comp d (by fun_prop) (by fun_prop)
  have he : (∫ _ : Three ι, averageMass d j (a i / w) (b i / w) ∂μ) =
      ∫ p, (success d j w i).indicator (1 : Three ι → ℝ) p ∂μ := by
    have hi : Integrable ((success d j w i).indicator (1 : Three ι → ℝ)) μ :=
      (integrable_const _).indicator hs
    rw [integral_const, probReal_univ, one_smul, integral_prod _ hi, ← integral_pair d j ha hb hw i]
    exact integral_congr_ae (ae_of_all _ fun p => (integral_noise d j
      ((p.1 i + p.2 i) / (2 * w)) i).symm)
  have hμeq : μ = (volume (Icc (-a) a))⁻¹ • (volume (Icc (-b) b))⁻¹ •
      (volume.restrict (window a b)) := product_eq _ _
  simp only [hμeq, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv] at he
  have hA' := (MidpointLaw.volumeReal_pos isCompact_Icc hA).ne'
  have hB' := (MidpointLaw.volumeReal_pos isCompact_Icc hB).ne'
  exact mul_left_cancel₀ (inv_ne_zero hB') (mul_left_cancel₀ (inv_ne_zero hA') he)

/-- A collapsed box contributes zero on both sides of the section identity. -/
private theorem box_null {a : ι → ℝ} (ha : ¬ ∀ i, 0 < a i) :
    volume (Icc (-a) a) = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp ha
  rw [Real.volume_Icc_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [Pi.neg_apply, ENNReal.ofReal_eq_zero]
  linarith

private theorem integral_window (d j : ℕ) (a b : ι → ℝ) {w : ℝ} (hw : 0 < w) (i : ι) :
    (∫ _ in window a b, averageMass d j (a i / w) (b i / w)) =
      ∫ p in window a b, (success d j w i).indicator 1 p := by
  by_cases h : (∀ i, 0 < a i) ∧ ∀ i, 0 < b i
  · exact integral_window_pos d j h.1 h.2 hw i
  have hz : volume (window a b) = 0 := by
    unfold window
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
    rcases not_and_or.mp h with ha | hb
    · rw [box_null ha, zero_mul, zero_mul]
    · rw [box_null hb, mul_zero, zero_mul]
  simp [Measure.restrict_eq_zero.mpr hz]

end Box

section Splitting

open MeasurableEquiv

private def regroup {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] :
    (A × B) × (C × D) ≃ᵐ (A × C) × (B × D) :=
  (prodAssoc.trans ((MeasurableEquiv.refl _).prodCongr
    ((prodAssoc.symm.trans (prodComm.prodCongr (MeasurableEquiv.refl _))).trans prodAssoc))).trans
      prodAssoc.symm

/-- Reordering four independent factors preserves product volume. -/
private theorem volume_regroup {A B C D : Type} [MeasureSpace A] [MeasureSpace B]
    [MeasureSpace C] [MeasureSpace D] [SFinite (volume : Measure A)]
    [SFinite (volume : Measure B)] [SFinite (volume : Measure C)] [SFinite (volume : Measure D)] :
    MeasurePreserving (regroup (A := A) (B := B) (C := C) (D := D)) := by
  have h₁ := measurePreserving_prodAssoc (volume : Measure A) (volume : Measure B)
    (volume : Measure (C × D))
  have h₂ := (measurePreserving_prodAssoc (volume : Measure B) (volume : Measure C)
    (volume : Measure D)).symm
  have h₃ := (Measure.measurePreserving_swap (μ := (volume : Measure B))
    (ν := (volume : Measure C))).prod (MeasurePreserving.id (volume : Measure D))
  have h₄ := measurePreserving_prodAssoc (volume : Measure C) (volume : Measure B)
    (volume : Measure D)
  have h₅ := (measurePreserving_prodAssoc (volume : Measure A) (volume : Measure C)
    (volume : Measure (B × D))).symm
  exact h₅.comp (((MeasurePreserving.id (volume : Measure A)).prod
    (h₄.comp (h₃.comp h₂))).comp h₁)

private abbrev Here (t : Coord m) := {s : Coord m // s = t}
private abbrev Away (t : Coord m) := {s : Coord m // s ≠ t}

private def splitTrial (t : Coord m) : Trial m ≃ᵐ Three (Here t) × Three (Away t) :=
  let e := piEquivPiSubtypeProd (fun _ : Coord m => ℝ) (fun s => s = t)
  ((((e.prodCongr e).trans regroup).prodCongr e).trans regroup)

private theorem volume_splitTrial (t : Coord m) : MeasurePreserving (splitTrial t) := by
  have h := volume_preserving_piEquivPiSubtypeProd (fun _ : Coord m => ℝ) (fun s => s = t)
  have hf : @Subtype.fintype (Coord m) (fun s => s = t) _ _ = Fintype.subtypeEq t :=
    Subsingleton.elim _ _
  rw [hf] at h
  exact volume_regroup.comp ((volume_regroup.comp (h.prod h)).prod h)

end Splitting

/-- Restrict both body samples and the auxiliary noise to coordinates different from `t`. -/
def outside (t : Coord m) (x : Trial m) :
    (({s : Coord m // s ≠ t} → ℝ) × ({s : Coord m // s ≠ t} → ℝ)) ×
      ({s : Coord m // s ≠ t} → ℝ) :=
  ((fun s => x.1.1 s.val, fun s => x.1.2 s.val), fun s => x.2 s.val)

/-- The sigma-algebra of the other triples is exactly that generated by their restriction. -/
theorem rest_eq_comap (t : Coord m) :
    MidReference.rest t = MeasurableSpace.comap (outside t) inferInstance := by
  apply le_antisymm
  · refine iSup_le fun s => iSup_le fun h => ?_
    let i : Away t := ⟨s, h⟩
    have he : Measurable (fun z : Three (Away t) => ((z.1.1 i, z.1.2 i), z.2 i)) := by
      fun_prop
    exact (he.comp (comap_measurable (outside t))).comap_le
  · have he (i : Away t) : Measurable[MidReference.rest t] (MidReference.data i.val) :=
      Measurable.of_comap_le (le_iSup_of_le i.val (le_iSup_of_le i.property le_rfl))
    let _ : MeasurableSpace (Trial m) := MidReference.rest t
    have h : Measurable (outside t) :=
      ((Measurable.of_eval fun i => (he i).fst.fst).prodMk
        (Measurable.of_eval fun i => (he i).fst.snd)).prodMk
        (Measurable.of_eval fun i => (he i).snd)
    exact h.comap_le

/-- The information outside a coordinate is contained in the trial sigma-algebra. -/
theorem rest_le (t : Coord m) :
    MidReference.rest t ≤ (inferInstance : MeasurableSpace (Trial m)) := by
  rw [rest_eq_comap]
  exact (measurable_snd.comp (splitTrial t).measurable).comap_le

private theorem outside_join (t : Coord m) (u : Three (Here t)) (y : Three (Away t)) :
    outside t ((splitTrial t).symm (u, y)) = y :=
  congrArg Prod.snd ((splitTrial t).apply_symm_apply (u, y))

/-- Coordinates outside `t` determine the permitted width even off the body. -/
private theorem permitted_congr (P : Set (Radii k)) (t : Coord m) {x y : Point m}
    (h : ∀ s, s ≠ t → x s = y s) : permitted P t.1 x = permitted P t.1 y := by
  have he (u : ℝ) : Function.update (radius x) t.1 u = Function.update (radius y) t.1 u := by
    funext i
    by_cases hi : i = t.1
    · subst i
      simp
    rw [Function.update_of_ne hi, Function.update_of_ne hi]
    exact congrArg norm (funext fun j => h ⟨i, j⟩ (fun e => hi (congrArg Sigma.fst e)))
  simp only [permitted, width, he]

private theorem prob_congr (P : Set (Radii k)) (t : Coord m) (j : ℕ) {x y : Trial m}
    (h : outside t x = outside t y) : prob P t j x = prob P t j y := by
  have h₁ := permitted_congr P t (x := x.1.1) (y := y.1.1) fun s hs =>
    congrFun (congrArg (fun z => z.1.1) h) ⟨s, hs⟩
  have h₂ := permitted_congr P t (x := x.1.2) (y := y.1.2) fun s hs =>
    congrFun (congrArg (fun z => z.1.2) h) ⟨s, hs⟩
  simp only [prob, h₁, h₂]

private theorem measurable_averageMass (d j : ℕ) :
    Measurable (fun p : ℝ × ℝ => averageMass d j p.1 p.2) := by
  have hf : Measurable (fun x : (ℝ × ℝ) × ℝ => Scalar.f x.1.1 x.1.2 x.2) := by
    unfold Scalar.f Scalar.ℓ Scalar.R Scalar.H
    fun_prop
  exact (((Channel.continuous_symbolMass d j).measurable.comp measurable_snd).mul
    hf).stronglyMeasurable.integral_prod_right'.measurable

/-- For admissible radii every probability is measurable on the trial space. -/
theorem measurable_prob (hP : Admissible P) (t : Coord m) (j : ℕ) :
    Measurable (prob P t j) := by
  have h := (Independent.measurable_permitted (m := m) hP t.1).div_const (meanWidth P m t.1)
  exact (measurable_averageMass (m t.1) j).comp
    ((h.comp (measurable_fst.comp measurable_fst)).prodMk
      (h.comp (measurable_snd.comp measurable_fst)))

/-- For admissible radii the probabilities use only the other triples. -/
theorem measurable_prob_rest (hP : Admissible P) (t : Coord m) (j : ℕ) :
    Measurable[MidReference.rest t] (prob P t j) := by
  have he : prob P t j = fun x => prob P t j ((splitTrial t).symm (0, outside t x)) := by
    funext x
    exact prob_congr P t j (outside_join t 0 (outside t x)).symm
  rw [he, rest_eq_comap]
  have hg : Measurable (fun y : Three (Away t) => prob P t j ((splitTrial t).symm (0, y))) :=
    (measurable_prob hP t j).comp
      ((splitTrial t).symm.measurable.comp (measurable_const.prodMk measurable_id))
  exact hg.comp (comap_measurable (outside t))

/-- Positive block sizes make both permitted widths positive almost surely. -/
private theorem widths_pos (hP : Admissible P) (hm : ∀ i, 0 < m i) (t : Coord m) :
    ∀ᵐ x ∂base P m, 0 < permitted P t.1 x.1.1 ∧ 0 < permitted P t.1 x.1.2 := by
  have h := ConditionalCube.permitted_pos_ae hP t.1 (hm t.1)
  have he : ∀ᵐ p ∂(uniform (body P m)).prod (uniform (body P m)),
      0 < permitted P t.1 p.1 ∧ 0 < permitted P t.1 p.2 :=
    (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually h).and
      (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually h)
  exact Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually he

/-- With admissible radii and positive block sizes the channel average lies in [0,1]. -/
theorem prob_mem_Icc (hP : Admissible P) (hm : ∀ i, 0 < m i) (t : Coord m) (j : ℕ) :
    ∀ᵐ x ∂base P m, prob P t j x ∈ Icc (0 : ℝ) 1 := by
  have hw := hP.meanWidth_pos hm t.1
  filter_upwards [widths_pos hP hm t] with x hx
  exact (averageMass_bounds (m t.1) j (div_pos hx.1 hw) (div_pos hx.2 hw)).1

/-- The explicit common floor for all in-range symbols at a fixed coordinate. -/
theorem prob_lower (hP : Admissible P) (hm : ∀ i, 0 < m i) (t : Coord m) {j : ℕ}
    (hj : j < scales (m t.1) + 1) :
    ∀ᵐ x ∂base P m, mesh (scales (m t.1)) ^ 2 / 4 ≤ prob P t j x := by
  have hw := hP.meanWidth_pos hm t.1
  filter_upwards [widths_pos hP hm t] with x hx
  exact (averageMass_bounds (m t.1) j (div_pos hx.1 hw) (div_pos hx.2 hw)).2
    (Nat.le_of_lt_succ hj)

/-- Admissibility and positive block sizes give a uniform positive floor at fixed `t`. -/
theorem exists_prob_lower (hP : Admissible P) (hm : ∀ i, 0 < m i) (t : Coord m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j < scales (m t.1) + 1, ∀ᵐ x ∂base P m, δ ≤ prob P t j x :=
  ⟨mesh (scales (m t.1)) ^ 2 / 4,
    (Channel.symbolMass_uniform_lower (d := m t.1) le_rfl 0).1, fun _ => prob_lower hP hm t⟩

/-- Admissibility and positive sizes give integrability under the trial law. -/
theorem integrable_prob (hP : Admissible P) (hm : ∀ i, 0 < m i) (t : Coord m) (j : ℕ) :
    Integrable (prob P t j) (base P m) := by
  have hμ := Channel.base_probability hP hm
  refine (integrable_const (1 : ℝ)).mono' (measurable_prob hP t j).aestronglyMeasurable ?_
  filter_upwards [prob_mem_Icc hP hm t j] with x hx
  exact (Real.norm_of_nonneg hx.1).le.trans hx.2

private def domain (P : Set (Radii k)) (m : Fin k → ℕ) : Set (Trial m) :=
  (body P m ×ˢ body P m) ×ˢ Icc 0 1

private def fill (t : Coord m) (y : Three (Away t)) (u : Three (Here t)) : Trial m :=
  (splitTrial t).symm (u, y)

private def localBox (P : Set (Radii k)) (t : Coord m) (x : Trial m) : Set (Three (Here t)) :=
  window (fun _ => permitted P t.1 x.1.1) (fun _ => permitted P t.1 x.1.2)

/-- Reassembling at a fixed outside point changes just the three entries at `t`. -/
private theorem fill_outside (t : Coord m) (x : Trial m) (u : Three (Here t)) :
    fill t (outside t x) u =
      ((Function.update x.1.1 t (u.1.1 ⟨t, rfl⟩), Function.update x.1.2 t (u.1.2 ⟨t, rfl⟩)),
        Function.update x.2 t (u.2 ⟨t, rfl⟩)) := by
  have he (z : Point m) (v : Here t → ℝ) :
      (fun i : Here t => Function.update z t (v ⟨t, rfl⟩) i.val) = v := by
    funext i
    rcases i with ⟨s, rfl⟩
    exact Function.update_self ..
  have hf (z : Point m) (a : ℝ) :
      (fun i : Away t => Function.update z t a i.val) = (fun i : Away t => z i.val) :=
    funext fun i => Function.update_of_ne i.property _ _
  apply (splitTrial t).injective
  unfold fill
  rw [MeasurableEquiv.apply_symm_apply]
  exact Prod.ext (Prod.ext (Prod.ext (he _ _).symm (he _ _).symm) (he _ _).symm)
    (Prod.ext (Prod.ext (hf _ _).symm (hf _ _).symm) (hf _ _).symm)

private theorem noise_update (t : Coord m) {z : Point m} (hz : z ∈ Icc 0 1) (a : ℝ) :
    Function.update z t a ∈ Icc 0 1 ↔ a ∈ Icc (0 : ℝ) 1 := by
  constructor
  · intro h
    exact ⟨by simpa using h.1 t, by simpa using h.2 t⟩
  · intro h
    constructor
    · intro s
      by_cases hs : s = t
      · subst s
        simpa using h.1
      rw [Function.update_of_ne hs]
      exact hz.1 s
    · intro s
      by_cases hs : s = t
      · subst s
        simpa using h.2
      rw [Function.update_of_ne hs]
      exact hz.2 s

private theorem mem_here (t : Coord m) (v : Here t → ℝ) (a b : ℝ) :
    v ∈ Icc (fun _ => a) (fun _ => b) ↔ v ⟨t, rfl⟩ ∈ Icc a b := by
  refine ⟨fun h => ⟨h.1 _, h.2 _⟩, fun h => ⟨?_, ?_⟩⟩
  · rintro ⟨s, rfl⟩
    exact h.1
  · rintro ⟨s, rfl⟩
    exact h.2

/-- A point of the trial domain identifies the full section through it. -/
private theorem section_eq (hP : Admissible P) (t : Coord m) {x : Trial m}
    (hx : x ∈ domain P m) :
    fill t (outside t x) ⁻¹' domain P m = localBox P t x := by
  ext u
  rw [mem_preimage, fill_outside]
  simp only [domain, mem_prod, mem_replace hP hx.1.1, mem_replace hP hx.1.2,
    noise_update t hx.2, localBox, window]
  rw [abs_le, abs_le]
  exact and_congr (and_congr
    (mem_here t u.1.1 (-(permitted P t.1 x.1.1)) _).symm
    (mem_here t u.1.2 (-(permitted P t.1 x.1.2)) _).symm)
    (mem_here t u.2 0 1).symm

/-- In the free triple the symbol uses exactly the two selected entries and one noise value. -/
private theorem symbol_fill (P : Set (Radii k)) (t : Coord m) (j : ℕ) (x : Trial m) :
    fill t (outside t x) ⁻¹' {z | symbol P t z = j} =
      success (m t.1) j (meanWidth P m t.1) (⟨t, rfl⟩ : Here t) := by
  ext u
  simp only [mem_preimage, fill_outside, mem_ofPred_eq, symbol, Function.update_self, success]

/-- A rest-measurable event containing a point contains the entire section through it. -/
private theorem section_inter (hP : Admissible P) (t : Coord m) {s : Set (Trial m)}
    (hs : MeasurableSet[MidReference.rest t] s) {x : Trial m} (hx : x ∈ domain P m ∩ s) :
    fill t (outside t x) ⁻¹' (domain P m ∩ s) = localBox P t x := by
  rw [preimage_inter, section_eq hP t hx.1]
  rw [rest_eq_comap, MeasurableSpace.measurableSet_comap] at hs
  obtain ⟨S, _, rfl⟩ := hs
  refine inter_eq_left.mpr fun u _ => ?_
  change outside t ((splitTrial t).symm (u, outside t x)) ∈ S
  rw [outside_join]
  exact hx.2

/-- Integrate in the free triple, allowing empty sections and zero endpoints. -/
private theorem integral_section (hP : Admissible P) (hm : ∀ i, 0 < m i) (t : Coord m)
    (j : ℕ) {s : Set (Trial m)} (hs : MeasurableSet[MidReference.rest t] s)
    (y : Three (Away t)) :
    (∫ u, (domain P m ∩ s).indicator (prob P t j) (fill t y u)) =
    ∫ u, (domain P m ∩ s).indicator
      ({z | symbol P t z = j}.indicator (1 : Trial m → ℝ)) (fill t y u) := by
  simp only [← Set.indicator_comp_right (fill t y)]
  rcases (fill t y ⁻¹' (domain P m ∩ s)).eq_empty_or_nonempty with he | ⟨v, hv⟩
  · simp [he]
  let x := fill t y v
  have hx : x ∈ domain P m ∩ s := hv
  have hout : outside t x = y := outside_join t v y
  have hbox : fill t y ⁻¹' (domain P m ∩ s) = localBox P t x := by
    rw [← hout]
    exact section_inter hP t hs hx
  have hmBox : MeasurableSet (localBox P t x) :=
    (measurableSet_Icc.prod measurableSet_Icc).prod measurableSet_Icc
  have hprob : prob P t j ∘ fill t y = fun _ => prob P t j x := by
    funext u
    exact prob_congr P t j ((outside_join t u y).trans hout.symm)
  have hevent : {z | symbol P t z = j}.indicator (1 : Trial m → ℝ) ∘ fill t y =
      (success (m t.1) j (meanWidth P m t.1) (⟨t, rfl⟩ : Here t)).indicator 1 := by
    have hpre := symbol_fill P t j x
    rw [hout] at hpre
    funext u
    rw [Function.comp_apply, ← Set.indicator_comp_right, hpre]
    rfl
  rw [hbox, integral_indicator hmBox, integral_indicator hmBox, hprob, hevent]
  exact integral_window (m t.1) j (fun _ => permitted P t.1 x.1.1)
    (fun _ => permitted P t.1 x.1.2) (hP.meanWidth_pos hm t.1) (⟨t, rfl⟩ : Here t)

/-- The trial law is constant times volume on the domain of two samples and the unit cube. -/
private theorem base_eq (P : Set (Radii k)) (m : Fin k → ℕ) :
    base P m = (volume (body P m))⁻¹ • (volume (body P m))⁻¹ •
      volume.restrict (domain P m) := product_eq _ _

/-- Fubini for the trial law, with the selected triple integrated first. -/
private theorem integral_split (hP : Admissible P) (hm : ∀ i, 0 < m i) (t : Coord m)
    {s : Set (Trial m)} (hs : MeasurableSet s) {f : Trial m → ℝ} (hf : Integrable f (base P m)) :
    (∫ x in s, f x ∂base P m) = ((volume (body P m))⁻¹).toReal •
      ((volume (body P m))⁻¹).toReal •
        ∫ y, ∫ u, (domain P m ∩ s).indicator f (fill t y u) := by
  have hK := (hP.body_closed m).measurableSet
  have hd : MeasurableSet (domain P m) := (hK.prod hK).prod measurableSet_Icc
  have hV := (hP.volume_pos hm).ne'
  have hfin : volume (body P m) ≠ ∞ := (hP.body_compact m).measure_lt_top.ne
  have hi := hf.indicator hs
  rw [base_eq, integrable_inv_smul_measure hV hfin, integrable_inv_smul_measure hV hfin] at hi
  have hdint := (integrable_indicator_iff hd).mpr hi
  rw [Set.indicator_indicator] at hdint
  have he := (volume_splitTrial t).symm
  have hj := (he.integrable_comp_emb (splitTrial t).symm.measurableEmbedding).mpr hdint
  rw [← integral_indicator hs, base_eq, integral_smul_measure, integral_smul_measure,
    ← integral_indicator hd, Set.indicator_indicator, ← he.integral_comp']
  exact congrArg (fun r : ℝ => ((volume (body P m))⁻¹).toReal •
    ((volume (body P m))⁻¹).toReal • r) (integral_prod_symm _ hj)

/-- For admissible radii and positive sizes, every event observable off `t`
has the same integral against the probability and the symbol indicator. -/
theorem setIntegral_prob (hP : Admissible P) (hm : ∀ i, 0 < m i) (t : Coord m) (j : ℕ)
    {s : Set (Trial m)} (hs : MeasurableSet[MidReference.rest t] s) :
    (∫ x in s, prob P t j x ∂base P m) =
      ∫ x in s, {z | symbol P t z = j}.indicator (fun _ => (1 : ℝ)) x ∂base P m := by
  have hμ := Channel.base_probability hP hm
  have hj : MeasurableSet {z | symbol P t z = j} :=
    measurableSet_eq.preimage (Channel.measurable_symbol P t)
  have hf := (integrable_const (μ := base P m) (1 : ℝ)).indicator hj
  have hs' := rest_le t s hs
  rw [integral_split hP hm t hs' (integrable_prob hP hm t j), integral_split hP hm t hs' hf]
  simp_rw [integral_section hP hm t j hs]
  rfl

/-- Given all other triples, the symbol probability is the channel mass averaged
against the normalized midpoint density, for admissible radii and positive block sizes. -/
theorem condProb_symbol (hP : Admissible P) (hm : ∀ i, 0 < m i) (t : Coord m) (j : ℕ) :
    (base P m)⟦{x | symbol P t x = j} | MidReference.rest t⟧ =ᵐ[base P m] prob P t j := by
  have hμ := Channel.base_probability hP hm
  have hj : MeasurableSet {z | symbol P t z = j} :=
    measurableSet_eq.preimage (Channel.measurable_symbol P t)
  exact (ae_eq_condExp_of_forall_setIntegral_eq (rest_le t)
    ((integrable_const (μ := base P m) (1 : ℝ)).indicator hj)
    (fun _ _ _ => (integrable_prob hP hm t j).integrableOn)
    (fun _ hs _ => setIntegral_prob hP hm t j hs)
    (measurable_prob_rest hP t j).aestronglyMeasurable).symm

end BlockMax.GivenRest
