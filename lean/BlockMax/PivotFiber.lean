-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.MidpointLaw

/-! # Coordinate sections and the covariance determinant
Version 1.00. The deterministic pivot bound for a compact convex body of positive volume.

* `uniform_residual` integrates the one-dimensional variance estimate after centering
  the linear functional at its mean.
* `inv_diag` bounds each inverse diagonal entry using the corresponding section.
* `sum_integral_log_half_sq_le_log_det` combines the determinant bound with Jensen.
-/

@[expose] public section
noncomputable section

open MeasureTheory Matrix Filter ProbabilityTheory
open scoped ENNReal MatrixOrder

namespace BlockMax.PivotFiber

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Set (ι → ℝ)}

/-- Half the Lebesgue length of the coordinate section through `t`. -/
def half (K : Set (ι → ℝ)) (i : ι) (t : ι → ℝ) : ℝ :=
  volume.real {u : ℝ | Function.update t i u ∈ K} / 2

private def sectionAt (K : Set (ι → ℝ)) (i : ι) (t : ι → ℝ) : Set ℝ :=
  {u | Function.update t i u ∈ K}

omit [Fintype ι] in
private theorem section_closed (hk : IsCompact K) (i : ι) (t : ι → ℝ) :
    IsClosed (sectionAt K i t) :=
  hk.isClosed.preimage (show Continuous (fun u : ℝ => Function.update t i u) from
    continuous_const.update i continuous_id)

omit [Fintype ι] in
private theorem section_subset (K : Set (ι → ℝ)) (i : ι) (t : ι → ℝ) :
    sectionAt K i t ⊆ (fun x => x i) '' K :=
  fun u hu => ⟨Function.update t i u, hu, Function.update_self ..⟩

omit [Fintype ι] in
private theorem section_finite (hk : IsCompact K) (i : ι) (t : ι → ℝ) :
    volume (sectionAt K i t) < ∞ :=
  lt_of_le_of_lt (measure_mono (section_subset K i t))
    (hk.image (continuous_apply i)).measure_lt_top

omit [Fintype ι] in
/-- Replacing the selected coordinate preserves its section length. -/
theorem half_update (K : Set (ι → ℝ)) (i : ι) (t : ι → ℝ) (u : ℝ) :
    half K i (Function.update t i u) = half K i t := by
  simp [half]

/-- Coordinate half-lengths are measurable for measurable sets. -/
theorem measurable_half (hm : MeasurableSet K) (i : ι) : Measurable (half K i) := by
  have hs : MeasurableSet {p : (ι → ℝ) × ℝ | Function.update p.1 i p.2 ∈ K} :=
    hm.preimage (continuous_update i).measurable
  have hv : Measurable (fun t => volume (sectionAt K i t)) := measurable_measure_prodMk_left hs
  exact hv.ennreal_toReal.div_const _

omit [Fintype ι] in
/-- A compact set has bounded coordinate half-lengths, including off the set. -/
theorem bound_half (hk : IsCompact K) (i : ι) : ∃ C : ℝ, ∀ t, ‖half K i t‖ ≤ C := by
  refine ⟨volume.real ((fun x => x i) '' K) / 2, fun t => ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ half K i t by unfold half; positivity)]
  exact div_le_div_of_nonneg_right (measureReal_mono (section_subset K i t)
    (hk.image (continuous_apply i)).measure_lt_top.ne) (by norm_num)

/-- Almost every point of a compact convex set has positive section length. -/
theorem ae_half_pos (hk : IsCompact K) (hc : Convex ℝ K) (i : ι) :
    ∀ᵐ t ∂uniform K, 0 < half K i t := by
  apply Measure.ae_smul_measure
  have hf : ∀ᵐ t ∂volume, t ∉ frontier K := by
    simpa [ae_iff] using hc.addHaar_frontier volume
  filter_upwards [ae_restrict_mem hk.measurableSet, ae_restrict_of_ae hf] with t ht hf
  have ht' : t ∈ interior K := by
    by_contra he
    exact hf ⟨subset_closure ht, he⟩
  have hco : Continuous (fun u : ℝ => Function.update t i u) :=
    continuous_const.update i continuous_id
  have ho : sectionAt K i t ∈ nhds (t i) :=
    hco.continuousAt.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.mp ht')
  exact div_pos (ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds volume ho).ne'
    (section_finite hk i t).ne) (by norm_num)

/-- On a compact set of positive volume, squared half-lengths are integrable. -/
theorem integrable_half_sq (hk : IsCompact K) (hv : 0 < volume K) (i : ι) :
    Integrable (fun t => half K i t ^ 2) (uniform K) := by
  let := MidpointLaw.uniform_probability hv hk.measure_lt_top
  obtain ⟨C, hC⟩ := bound_half hk i
  have hw : MemLp (half K i) 2 (uniform K) :=
    MemLp.of_bound (measurable_half hk.measurableSet i).aestronglyMeasurable C
      (Eventually.of_forall hC)
  exact hw.integrable_sq

private abbrev Rest (i : ι) := {j : ι // j ≠ i} → ℝ

private def splitCoord (i : ι) : (ι → ℝ) ≃ᵐ ℝ × Rest i :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun j => j = i)).trans
    ((MeasurableEquiv.funUnique (↥({i} : Set ι)) ℝ).prodCongr (MeasurableEquiv.refl _))

private theorem volume_split (i : ι) :
    MeasurePreserving (splitCoord i) volume (volume.prod volume) := by
  have h := (volume_preserving_funUnique (↥({i} : Set ι)) ℝ).prod
    (MeasurePreserving.id (volume : Measure (Rest i)))
  have hp := volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun j => j = i)
  -- Identify the two finite enumerations of the singleton coordinate.
  have hF : @Subtype.fintype ι (fun j => j = i) _ _ =
      @Unique.fintype (↥({i} : Set ι)) _ := Subsingleton.elim _ _
  rw [hF] at hp
  exact h.comp hp

omit [Fintype ι] in
private theorem update_split (i : ι) (y : Rest i) (u : ℝ) :
    Function.update ((splitCoord i).symm (0, y)) i u = (splitCoord i).symm (u, y) := by
  apply (splitCoord i).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · exact Function.update_self ..
  · ext j
    change Function.update ((splitCoord i).symm (0, y)) i u j.val = y j
    rw [Function.update_of_ne j.property]
    exact congrFun (congrArg Prod.snd ((splitCoord i).apply_symm_apply (0, y))) j

omit [Fintype ι] in
private theorem indicator_line (K : Set (ι → ℝ)) (i : ι) (y : Rest i)
    (f : (ι → ℝ) → ℝ) :
    (fun u => K.indicator f ((splitCoord i).symm (u, y))) =
      (sectionAt K i ((splitCoord i).symm (0, y))).indicator
        (fun u => f (Function.update ((splitCoord i).symm (0, y)) i u)) := by
  funext u
  rw [← update_split]
  rfl

omit [Fintype ι] in
private theorem section_log_norm (K : Set (ι → ℝ)) (i : ι) (t : ι → ℝ) :
    ‖volume.real (sectionAt K i t) * ‖Real.log (half K i t ^ 2)‖‖ =
      4 * ‖half K i t * Real.log (half K i t)‖ := by
  have hv : volume.real (sectionAt K i t) = 2 * half K i t := by
    unfold half sectionAt
    ring
  rw [hv, Real.log_pow]
  norm_num [norm_mul]
  ring

/-- On a compact set, the length factor in Fubini controls the logarithm at thin sections. -/
theorem integrableOn_log_half_sq (hk : IsCompact K) (i : ι) :
    IntegrableOn (fun t => Real.log (half K i t ^ 2)) K := by
  let e := splitCoord i
  let x : Rest i → (ι → ℝ) := fun y => e.symm (0, y)
  let f := fun t => Real.log (half K i t ^ 2)
  let F : ℝ × Rest i → ℝ := K.indicator f ∘ e.symm
  have he : MeasurePreserving e.symm (volume.prod volume) volume := (volume_split i).symm
  have hF : StronglyMeasurable F :=
    (((Real.measurable_log.comp ((measurable_half hk.measurableSet i).pow_const 2)).indicator
      hk.measurableSet).comp e.symm.measurable).stronglyMeasurable
  have hline (y : Rest i) : (fun u => F (u, y)) =
      (sectionAt K i (x y)).indicator (fun _ => f (x y)) := by
    simpa only [F, e, f, x, Function.comp_apply, half_update] using indicator_line K i y f
  rw [← integrable_indicator_iff hk.measurableSet,
    ← he.integrable_comp_emb e.symm.measurableEmbedding]
  refine (integrable_prod_iff' (f := F) hF.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards with y
    rw [hline y, integrable_indicator_iff (section_closed hk i _).measurableSet]
    exact integrableOn_const (section_finite hk i _).ne
  · let S := (fun t : ι → ℝ => fun j : {j // j ≠ i} => t j.val) '' K
    have hS : IsCompact S := hk.image (by fun_prop)
    obtain ⟨C, hC⟩ := bound_half hk i
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C)).exists_bound_of_continuousOn
      Real.continuous_mul_log.continuousOn
    have hi : Integrable (S.indicator fun _ => 4 * B) volume :=
      (integrableOn_const hS.measure_lt_top.ne).integrable_indicator hS.measurableSet
    refine hi.mono' hF.norm.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards with y
    have hnorm : (fun u => ‖F (u, y)‖) =
        (sectionAt K i (x y)).indicator (fun _ => ‖f (x y)‖) := by
      ext u
      rw [congrFun (hline y) u, norm_indicator_eq_indicator_norm]
    rw [hnorm, integral_indicator (section_closed hk i _).measurableSet, setIntegral_const,
      smul_eq_mul]
    rcases (sectionAt K i (x y)).eq_empty_or_nonempty with hem | ⟨u, hu⟩
    · have hB0 : 0 ≤ B :=
        le_trans (norm_nonneg _) (hB 0 ⟨le_rfl, (norm_nonneg _).trans (hC (x y))⟩)
      simp [hem, Set.indicator, apply_ite, hB0]
    have hy : y ∈ S := by
      refine ⟨e.symm (u, y), ?_, congrArg Prod.snd (e.apply_symm_apply (u, y))⟩
      rw [← update_split]
      exact hu
    rw [Set.indicator_of_mem hy, section_log_norm]
    have hw0 : 0 ≤ half K i (x y) := by unfold half; positivity
    exact mul_le_mul_of_nonneg_left
      (hB _ ⟨hw0, (le_abs_self _).trans (hC (x y))⟩) (by norm_num)

/-- The log squared half-length is integrable under the uniform law of any compact set. -/
theorem integrable_log_half_sq (hk : IsCompact K) (i : ι) :
    Integrable (fun t => Real.log (half K i t ^ 2)) (uniform K) := by
  by_cases hv : volume K = 0
  · rw [uniform, Measure.restrict_eq_zero.mpr hv, smul_zero]
    exact integrable_zero_measure
  exact (integrableOn_log_half_sq hk i).smul_measure (ENNReal.inv_ne_top.mpr hv)

/-- Log half-lengths are integrable under the uniform law of any compact set. -/
theorem integrable_log_half (hk : IsCompact K) (i : ι) :
    Integrable (fun t => Real.log (half K i t)) (uniform K) := by
  refine ((integrable_log_half_sq hk i).div_const 2).congr ?_
  filter_upwards with t
  rw [Real.log_pow]
  norm_num

private theorem line_variance {l r : ℝ} (hlr : l ≤ r) (a b : ℝ) :
    0 ≤ ∫ u in Set.Icc l r, 3 * (a * u + b) ^ 2 - ((r - l) / 2) ^ 2 * a ^ 2 := by
  let k := 3 * b ^ 2 - ((r - l) / 2) ^ 2 * a ^ 2
  let F := fun u => a ^ 2 * u ^ 3 + 3 * a * b * u ^ 2 + k * u
  let f := fun u => 3 * (a * u + b) ^ 2 - ((r - l) / 2) ^ 2 * a ^ 2
  have hd (u : ℝ) : HasDerivAt F (f u) u := by
    have h := hasDerivAt_id' u
    convert (((h.pow 3).const_mul (a ^ 2)).add ((h.pow 2).const_mul (3 * a * b))).add
      (h.const_mul k) using 1
    unfold f k
    ring
  have hi : IntervalIntegrable f volume l r :=
    (show Continuous f by unfold f; fun_prop).intervalIntegrable l r
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hi]
  have he : F r - F l = 3 * (r - l) * (a * ((l + r) / 2) + b) ^ 2 := by unfold F k; ring
  rw [he]
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hlr)) (sq_nonneg _)

omit [Fintype ι] in
private theorem section_Icc (hk : IsCompact K) (hc : Convex ℝ K) (i : ι) (x : ι → ℝ)
    (hs : (sectionAt K i x).Nonempty) :
    sectionAt K i x = Set.Icc (sInf (sectionAt K i x)) (sSup (sectionAt K i x)) := by
  have hsub := section_subset K i x
  have hi := (hk.image (continuous_apply i)).bddBelow.mono hsub
  have hu := (hk.image (continuous_apply i)).bddAbove.mono hsub
  have hcl := section_closed hk i x
  have hcv : Convex ℝ (sectionAt K i x) := by
    intro u hu' v hv' p q hp hq he
    have h := hc hu' hv' hp hq he
    have hfun : Function.update x i (p • u + q • v) =
        p • Function.update x i u + q • Function.update x i v := by
      ext j
      by_cases hj : j = i
      · simp [hj]
      · simp [Function.update_of_ne hj, ← add_mul, he]
    change Function.update x i _ ∈ K
    rw [hfun]
    exact h
  refine Set.Subset.antisymm (fun u h => ⟨csInf_le hi h, le_csSup hu h⟩) ?_
  rw [← segment_eq_Icc (csInf_le hi (hcl.csSup_mem hs hu))]
  exact hcv.segment_subset (hcl.csInf_mem hs hi) (hcl.csSup_mem hs hu)

private theorem line_residual (hk : IsCompact K) (hc : Convex ℝ K) (i : ι) (x a : ι → ℝ)
    (c : ℝ) :
    0 ≤ ∫ u in sectionAt K i x, 3 * (a ⬝ᵥ Function.update x i u - c) ^ 2 -
      half K i (Function.update x i u) ^ 2 * a i ^ 2 := by
  rcases (sectionAt K i x).eq_empty_or_nonempty with he | hs
  · simp [he]
  let l := sInf (sectionAt K i x)
  let r := sSup (sectionAt K i x)
  have hI : sectionAt K i x = Set.Icc l r := section_Icc hk hc i x hs
  have hlr := Set.nonempty_Icc.mp (hI ▸ hs : (Set.Icc l r).Nonempty)
  have hw : half K i x = (r - l) / 2 := by
    change volume.real (sectionAt K i x) / 2 = _
    rw [hI, Real.volume_real_Icc_of_le hlr]
  have ha (u : ℝ) : a ⬝ᵥ Function.update x i u =
      a i * u + a ⬝ᵥ Function.update x i 0 := by
    have hx : Function.update x i u = Pi.single i u + Function.update x i 0 := by
      ext j
      by_cases hj : j = i <;> simp [hj, Function.update_of_ne]
    rw [hx, dotProduct_add]
    simp
  rw [hI]
  refine le_trans (line_variance hlr (a i) (a ⬝ᵥ Function.update x i 0 - c)) (le_of_eq ?_)
  apply integral_congr_ae
  filter_upwards with u
  rw [half_update, hw, ha u, add_sub_assoc]

private theorem uniform_nonneg_of_lines (hk : IsCompact K) (hv : 0 < volume K)
    (i : ι) (f : (ι → ℝ) → ℝ) (hf : Integrable f (uniform K))
    (hl : ∀ x, 0 ≤ ∫ u in sectionAt K i x, f (Function.update x i u)) :
    0 ≤ ∫ x, f x ∂uniform K := by
  have he := (volume_split i).symm
  have hi : Integrable (fun p => K.indicator f ((splitCoord i).symm p)) (volume.prod volume) := by
    change Integrable (K.indicator f ∘ (splitCoord i).symm) (volume.prod volume)
    apply (he.integrable_comp_emb (splitCoord i).symm.measurableEmbedding).mpr
    rw [integrable_indicator_iff hk.measurableSet]
    exact (integrable_smul_measure (ENNReal.inv_ne_zero.mpr hk.measure_lt_top.ne)
      (ENNReal.inv_ne_top.mpr hv.ne')).mp hf
  rw [uniform, integral_smul_measure, smul_eq_mul, ← integral_indicator hk.measurableSet]
  apply mul_nonneg ENNReal.toReal_nonneg
  rw [← he.integral_comp', integral_prod_symm _ hi]
  apply integral_nonneg
  intro y
  change 0 ≤ ∫ u, K.indicator f ((splitCoord i).symm (u, y))
  rw [indicator_line K i y f, integral_indicator (section_closed hk i _).measurableSet]
  exact hl _

/-- For a compact convex set of positive volume, a linear functional's variance
dominates its mean conditional variance along coordinate `i`. -/
theorem uniform_residual (hk : IsCompact K) (hc : Convex ℝ K) (hv : 0 < volume K)
    (i : ι) (a : ι → ℝ) :
    (∫ t, half K i t ^ 2 ∂uniform K) * a i ^ 2 ≤
      a ⬝ᵥ (((3 : ℝ) • cov K) *ᵥ a) := by
  let c := ∫ t, a ⬝ᵥ t ∂uniform K
  have hcont : Continuous (fun t : ι → ℝ => a ⬝ᵥ t) := by unfold dotProduct; fun_prop
  have ha : Integrable (fun t => 3 * (a ⬝ᵥ t - c) ^ 2) (uniform K) :=
    (MidpointLaw.memLp_uniform hk hv (hcont.sub continuous_const)).integrable_sq.const_mul _
  have h := uniform_nonneg_of_lines hk hv i
    (fun t => 3 * (a ⬝ᵥ t - c) ^ 2 - half K i t ^ 2 * a i ^ 2)
    (ha.sub ((integrable_half_sq hk hv i).mul_const _))
    (fun t => line_residual hk hc i t a c)
  rw [integral_sub ha ((integrable_half_sq hk hv i).mul_const _),
    integral_const_mul, integral_mul_const] at h
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← MidpointLaw.variance_dotProduct hk hv,
    variance_eq_integral hcont.aemeasurable]
  exact sub_nonneg.mp h

/-- Each diagonal entry of the inverse scaled covariance, multiplied by the
mean squared half-length, is at most one for a compact convex body. -/
theorem inv_diag (hk : IsCompact K) (hc : Convex ℝ K) (hv : 0 < volume K) (i : ι) :
    ((3 : ℝ) • cov K)⁻¹ i i * (∫ t, half K i t ^ 2 ∂uniform K) ≤ 1 := by
  let P := (3 : ℝ) • cov K
  have hP : P.PosDef := (MidpointLaw.cov_posDef hk hv).smul (by norm_num : (0 : ℝ) < 3)
  have h := uniform_residual hk hc hv i (P⁻¹ *ᵥ Pi.single i 1)
  have hs (v : ι → ℝ) : P *ᵥ (P⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP.det_pos.ne'), one_mulVec]
  rw [hs] at h
  have h' : (∫ t, half K i t ^ 2 ∂uniform K) * (P⁻¹ i i) ^ 2 ≤ P⁻¹ i i := by simpa using h
  apply le_of_mul_le_mul_left _ (show 0 < P⁻¹ i i from hP.inv.diag_pos)
  change P⁻¹ i i * (P⁻¹ i i * _) ≤ P⁻¹ i i * 1
  linarith only [h']

/-- Integrated inverse diagonal bound for a compact convex set of positive volume. -/
theorem integral_inv_diag_mul_half_sq_le_one (hk : IsCompact K) (hc : Convex ℝ K)
    (hv : 0 < volume K) (i : ι) :
    (∫ t, ((3 : ℝ) • cov K)⁻¹ i i * half K i t ^ 2 ∂uniform K) ≤ 1 := by
  rw [integral_const_mul]
  exact inv_diag hk hc hv i

/-- Jensen's inequality for the squared sections of a compact convex body. -/
theorem exp_integral_log_half_sq_le (hk : IsCompact K) (hc : Convex ℝ K)
    (hv : 0 < volume K) (i : ι) :
    Real.exp (∫ t, Real.log (half K i t ^ 2) ∂uniform K) ≤
      ∫ t, half K i t ^ 2 ∂uniform K := by
  let := MidpointLaw.uniform_probability hv hk.measure_lt_top
  let f := fun t => Real.log (half K i t ^ 2)
  have hae : Real.exp ∘ f =ᵐ[uniform K] fun t => half K i t ^ 2 := by
    filter_upwards [ae_half_pos hk hc i] with t ht
    exact Real.exp_log (sq_pos_of_pos ht)
  exact (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun t => Set.mem_univ (f t)) (integrable_log_half_sq hk i)
    ((integrable_half_sq hk hv i).congr hae.symm)).trans_eq (integral_congr_ae hae)

/-- Every squared section has strictly positive mean for a compact convex body. -/
theorem integral_half_sq_pos (hk : IsCompact K) (hc : Convex ℝ K) (hv : 0 < volume K)
    (i : ι) : 0 < ∫ t, half K i t ^ 2 ∂uniform K :=
  (Real.exp_pos _).trans_le (exp_integral_log_half_sq_le hk hc hv i)

variable {P M : Matrix ι ι ℝ}

private theorem logdet_le_trace (hP : P.PosDef) :
    Real.log P.det ≤ P.trace - Fintype.card ι := by
  rw [hP.isHermitian.det_eq_prod_eigenvalues, hP.isHermitian.trace_eq_sum_eigenvalues]
  change Real.log (∏ i, hP.isHermitian.eigenvalues i) ≤
    (∑ i, hP.isHermitian.eigenvalues i) - Fintype.card ι
  rw [Real.log_prod (fun i _ => (hP.eigenvalues_pos i).ne')]
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Real.log_le_sub_one_of_pos (hP.eigenvalues_pos i)

private theorem logdet_tangent (hM : M.PosDef) (hP : P.PosDef) :
    Real.log P.det - Real.log M.det ≤ (M⁻¹ * P).trace - Fintype.card ι := by
  let B := CFC.sqrt M⁻¹
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hBB : B * B = M⁻¹ := CFC.sqrt_mul_sqrt_self _ hM.inv.posSemidef.nonneg
  have hu := hM.inv.isUnit
  rw [← hBB] at hu
  have h := logdet_le_trace (hP.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit ((Commute.refl B).isUnit_mul_iff.mp hu).1))
  rw [hB.isHermitian.eq, det_mul_comm (B * P) B, ← Matrix.mul_assoc, hBB, det_mul,
    det_nonsing_inv, Ring.inverse_eq_inv, mul_comm _ P.det, ← div_eq_mul_inv,
    Real.log_div hP.det_pos.ne' hM.det_pos.ne', trace_mul_cycle, hBB] at h
  exact h

/-- A positive diagonal satisfying the inverse pivot bounds for a positive definite
matrix gives a lower bound on its log determinant. -/
theorem sum_log_le_log_det (hP : P.PosDef) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hp : ∀ i, P⁻¹ i i * d i ≤ 1) :
    ∑ i, Real.log (d i) ≤ Real.log P.det := by
  have ht : (P⁻¹ * diagonal d).trace ≤ Fintype.card ι := by
    simpa [trace, mul_diagonal] using Finset.sum_le_sum (s := Finset.univ) fun i _ => hp i
  have h := logdet_tangent hP (PosDef.diagonal hd)
  rw [det_diagonal, Real.log_prod (fun i _ => (hd i).ne')] at h
  exact sub_nonpos.mp (h.trans (sub_nonpos.mpr ht))

/-- For a compact convex set of positive volume, the determinant bound holds
even with the logarithm outside each coordinate integral. -/
theorem sum_log_integral_half_sq_le_log_det (hk : IsCompact K) (hc : Convex ℝ K)
    (hv : 0 < volume K) :
    ∑ i, Real.log (∫ t, half K i t ^ 2 ∂uniform K) ≤ Real.log ((3 : ℝ) • cov K).det :=
  sum_log_le_log_det ((MidpointLaw.cov_posDef hk hv).smul (by norm_num : (0 : ℝ) < 3))
    (integral_half_sq_pos hk hc hv) (inv_diag hk hc hv)

/-- Deterministic covariance pivot inequality for any compact convex set of positive volume. -/
theorem sum_integral_log_half_sq_le_log_det (hk : IsCompact K) (hc : Convex ℝ K)
    (hv : 0 < volume K) :
    ∑ i, ∫ t, Real.log (half K i t ^ 2) ∂uniform K ≤ Real.log ((3 : ℝ) • cov K).det := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (sum_log_integral_half_sq_le_log_det hk hc hv)
  rw [← Real.exp_le_exp, Real.exp_log (integral_half_sq_pos hk hc hv i)]
  exact exp_integral_log_half_sq_le hk hc hv i

end BlockMax.PivotFiber
