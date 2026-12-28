-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Bayes
public import BlockMax.Estimate
public import BlockMax.Projection

/-! Version 1.00. Section 2, predicting one exponential observation given the other blocks.

With the other blocks and their unit noises fixed, the scaled rate has a power density
up to the scaled permitted width. Only earlier observations from its own block update
that density. The resulting survival probability is measurable from the actual past and
the other blocks, so the extra noises can be dropped from the conditioning information.
-/

@[expose] public section
noncomputable section

namespace BlockMax.OneRate

open MeasureTheory ProbabilityTheory Filter Set Exponential RealBatch Inverse
open scoped ENNReal Classical

variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

/-- Density on the interval (0,b] of the scaled fraction in dimension d. -/
def powerDensity (d : ℕ) (b r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((d / b ^ d : ℝ) * r ^ (d - 1))

/-- For an admissible body and a positive block dimension, scaling the block
fraction by a positive cutoff gives the power density on that interval. -/
theorem scaled_fraction_law (hP : Admissible P) {i : Fin k} (hi : 0 < m i)
    {b : ℝ} (hb : 0 < b) :
    (uniform (body P m)).map (fun x => b * Independent.fraction P i x) =
      (volume.restrict (Ioc 0 b)).withDensity (powerDensity (m i) b) := by
  let _ := Independent.uniform_probability hP m
  have hT := Independent.measurable_fraction (m := m) hP i
  refine Measure.ext_of_Iic _ _ fun u => ?_
  rw [Measure.map_apply (show Measurable (fun x : Point m => b * Independent.fraction P i x)
    from measurable_const.mul hT) measurableSet_Iic,
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioc_inter_Iic]
  by_cases hu : 0 ≤ u
  · have hv : 0 ≤ min b u := le_min hb.le hu
    have hset : (fun x => b * Independent.fraction P i x) ⁻¹' Iic u
        =ᵐ[uniform (body P m)] {x | Independent.fraction P i x ≤ min b u / b} := by
      filter_upwards [Independent.ae_fraction_le_one hP m i] with x hx
      simp only [mem_preimage, mem_Iic, le_div_iff₀ hb, le_min_iff,
        mul_le_of_le_one_left hb.le hx, true_and, mul_comm b]
    have hi' : Integrable (fun r : ℝ => (m i / b ^ m i : ℝ) * r ^ (m i - 1))
        (volume.restrict (Ioc 0 (min b u))) :=
      (show Continuous _ from continuous_const.mul (continuous_id.pow _)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hn : ∀ᵐ r ∂volume.restrict (Ioc 0 (min b u)),
        0 ≤ (m i / b ^ m i : ℝ) * r ^ (m i - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact mul_nonneg (by positivity) (pow_nonneg hr.1.le _)
    rw [measure_congr hset, Independent.measure_fraction_le hP m i
      ⟨div_nonneg hv hb.le, (div_le_one hb).mpr (min_le_left _ _)⟩]
    unfold powerDensity
    rw [← ofReal_integral_eq_lintegral_ofReal hi' hn, integral_const_mul,
      ← intervalIntegral.integral_of_le hv, integral_pow,
      Nat.sub_add_cancel hi, zero_pow hi.ne', sub_zero, div_pow,
      show ((m i - 1 : ℕ) : ℝ) + 1 = m i by exact_mod_cast Nat.sub_add_cancel hi]
    congr 1
    field_simp
  · have he : Ioc 0 (min b u) = ∅ := Ioc_eq_empty_of_le ((min_le_right _ _).trans (le_of_not_ge hu))
    rw [he, setLIntegral_empty]
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [Independent.ae_fraction_pos hP hi] with x hx
    exact not_le.mpr ((lt_of_not_ge hu).trans (mul_pos hb hx))

section Scalar

variable {I : Type} [Fintype I] {d : ℕ} {b : ℝ}

private def posterior (d : ℕ) (b : ℝ) (z : I → ℝ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (weight d (Fintype.card I) (∑ t, z t) r /
    mass d (Fintype.card I) (∑ t, z t) b)

private def margin (d : ℕ) (b : ℝ) : (I → ℝ) → ℝ≥0∞ :=
  (Ici 0).indicator fun z =>
    ENNReal.ofReal ((d / b ^ d : ℝ) * mass d (Fintype.card I) (∑ t, z t) b)

private lemma exponent_nonneg (hd : 0 < d) (q : ℕ) : 0 ≤ (d : ℝ) + q - 1 := by
  exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ d + q by omega))

private lemma weight_mul (hd : 0 < d) (r : ℝ) (z : I → ℝ) (hz : 0 ≤ z) :
    r ^ (d - 1) * (∏ t, exponentialPDFReal r (z t)) =
    weight d (Fintype.card I) (∑ t, z t) r := by
  have he (t) : exponentialPDFReal r (z t) = r * Real.exp (-(r * z t)) := by
    simp [exponentialPDFReal, gammaPDFReal, show 0 ≤ z t from hz t]
  simp_rw [he]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    Finset.sum_neg_distrib, ← Finset.mul_sum, ← mul_assoc, ← pow_add, weight,
    show (d : ℝ) + Fintype.card I - 1 = ((d - 1 + Fintype.card I : ℕ) : ℝ) by
      rw [Nat.cast_add, Nat.cast_sub hd, Nat.cast_one]; ring,
    Real.rpow_natCast, neg_mul, mul_comm r]

/-- For positive rates, likelihood times the power prior factors for every record. -/
private lemma density_factor (hd : 0 < d) (hb : 0 < b) {r : ℝ} (hr : 0 < r) (z : I → ℝ) :
    powerDensity d b r * Bayes.likelihood (fun _ => r) z =
      margin d b z * posterior d b z r := by
  by_cases hz : 0 ≤ z
  · have hmass := mass_pos (l := ∑ t, z t) (exponent_nonneg hd (Fintype.card I)) hb
    rw [margin, indicator_of_mem (show z ∈ Ici 0 from hz)]
    unfold powerDensity Bayes.likelihood posterior
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      mul_assoc, weight_mul hd r z hz]
    congr 1
    field_simp
  · obtain ⟨t, ht⟩ := not_forall.mp (show ¬∀ t, 0 ≤ z t from hz)
    have hzero : exponentialPDFReal r (z t) = 0 := by
      simp [exponentialPDFReal, gammaPDFReal, ht]
    rw [margin, indicator_of_notMem (show z ∉ Ici 0 from hz), zero_mul,
      Bayes.likelihood, Finset.prod_eq_zero (Finset.mem_univ t) hzero,
      ENNReal.ofReal_zero, mul_zero]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {R : Ω → ℝ} {U : Ω → I → ℝ} {Z : Ω → I → ℝ}

/-- Given a positive cutoff and dimension, independent unit noises update the
power prior to the truncated rate law, also for the empty observation vector. -/
theorem posterior_fixed (hd : 0 < d) (hb : 0 < b)
    (hR : Measurable R) (hU : Measurable U) (hZ : Measurable Z)
    (hdef : ∀ ω t, Z ω t = U ω t / R ω)
    (hj : μ.map (fun ω => (R ω, U ω)) =
      ((volume.restrict (Ioc 0 b)).withDensity (powerDensity d b)).prod (units I)) :
    ∀ᵐ ω ∂μ, (condExpKernel μ (MeasurableSpace.comap Z inferInstance) ω).map R =
      Estimate.rateLaw d (Fintype.card I) (∑ t, Z ω t) b := by
  have hp := exponent_nonneg hd (Fintype.card I)
  have hw : Continuous (Function.uncurry (weight d (Fintype.card I))) :=
    (continuous_snd.rpow_const (fun _ => Or.inr hp)).mul
      (continuous_fst.neg.mul continuous_snd).rexp
  have hmass : Continuous (Function.uncurry (mass d (Fintype.card I))) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous hw
  have hsum : Measurable (fun z : I → ℝ => ∑ t, z t) := by fun_prop
  have hmg : Measurable (margin (I := I) d b) :=
    (measurable_const.mul (hmass.measurable.comp
      (hsum.prodMk measurable_const))).ennreal_ofReal.indicator measurableSet_Ici
  have hpost : Measurable (Function.uncurry (posterior (I := I) d b)) :=
    ((hw.measurable.comp ((hsum.comp measurable_fst).prodMk measurable_snd)).div
      (hmass.measurable.comp ((hsum.comp measurable_fst).prodMk measurable_const))).ennreal_ofReal
  let T (r : ℝ) (n : I → ℝ) := fun t => n t / r
  have hT : Measurable (Function.uncurry T) := by unfold T Function.uncurry; fun_prop
  have hf : Measurable (powerDensity d b) := by unfold powerDensity; fun_prop
  have hden : Measurable (fun p : (I → ℝ) × ℝ => margin d b p.1 * posterior d b p.1 p.2) :=
    (hmg.comp measurable_fst).mul hpost
  refine Bayes.conditional_of_density (ν := volume) (ρ := volume.restrict (Ioc 0 b))
    hR hZ hmg hpost (fun _ => Estimate.rateLaw_probability _ hp hb) ?_
  have he : Z = fun ω => T (R ω) (U ω) := funext fun ω => funext (hdef ω)
  rw [he]
  refine Bayes.joint_of_noise (T := T) (g := fun r => Bayes.likelihood (fun _ => r))
    hR hU hf hT hden hj ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact ⟨Bayes.measurable_likelihood _, Bayes.map_div_units (fun _ => hr.1),
    density_factor hd hb hr.1⟩

/-- For a power prior with positive dimension and cutoff and independent unit noises,
the conditional mean of the integrable survival equals the posterior quotient. -/
theorem survival_fixed (hd : 0 < d) (hb : 0 < b)
    (hR : Measurable R) (hU : Measurable U) (hZ : Measurable Z)
    (hdef : ∀ ω t, Z ω t = U ω t / R ω)
    (hj : μ.map (fun ω => (R ω, U ω)) =
      ((volume.restrict (Ioc 0 b)).withDensity (powerDensity d b)).prod (units I))
    (hint : Integrable (fun ω => Real.exp (-R ω)) μ) :
    μ[fun ω => Real.exp (-R ω) | MeasurableSpace.comap Z inferInstance] =ᵐ[μ]
      fun ω => prob d (Fintype.card I) (∑ t, Z ω t) b := by
  refine (condExp_ae_eq_integral_condExpKernel hZ.comap_le hint).trans ?_
  filter_upwards [posterior_fixed hd hb hR hU hZ hdef hj] with ω hω
  rw [← integral_map hR.aemeasurable
    (show AEStronglyMeasurable (fun r : ℝ => Real.exp (-r)) _ from
      continuous_id.neg.rexp.aestronglyMeasurable), hω, Estimate.integral_rateLaw _
      (exponent_nonneg hd _) hb]

end Scalar

section Regroup

variable {X Y A B C D : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]

private lemma regroup (μ : Measure A) (ν : Measure B) (ρ : Measure C) (η : Measure D)
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite η] :
    ((μ.prod ν).prod (ρ.prod η)).map (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) =
      (μ.prod ρ).prod (ν.prod η) := by
  let g (p : (A × B) × C × D) := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hg : Measurable g := by unfold g; fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hfg : Measurable (fun p => f (g p)) := hf.comp hg
  rw [lintegral_map hf hg, lintegral_prod _ hfg.aemeasurable,
    lintegral_prod _ hf.aemeasurable,
    lintegral_prod _ hfg.lintegral_prod_right'.aemeasurable,
    lintegral_prod _ hf.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun a => ?_
  have h (b : B) : Measurable (fun p : C × D => f ((a, p.1), (b, p.2))) :=
    hf.comp ((measurable_const.prodMk measurable_fst).prodMk
      (measurable_const.prodMk measurable_snd))
  have h' (c : C) : Measurable (fun p : B × D => f ((a, c), p)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ b, ∫⁻ p, f ((a, p.1), (b, p.2)) ∂ρ.prod η ∂ν) =
    ∫⁻ c, ∫⁻ p, f ((a, c), p) ∂ν.prod η ∂ρ
  refine (lintegral_congr fun b => lintegral_prod _ (h b).aemeasurable).trans
    (Eq.trans ?_ (lintegral_congr fun c => lintegral_prod _ (h' c).aemeasurable).symm)
  apply lintegral_lintegral_swap (f := fun b c => ∫⁻ v, f ((a, c), (b, v)) ∂η)
  exact (hf.comp (show Measurable (fun p : (B × C) × D =>
    ((a, p.1.2), (p.1.1, p.2))) by fun_prop)).lintegral_prod_right'.aemeasurable

/-- Two independent pairs from independent experiments may be regrouped by component. -/
private lemma independent_pairs {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → A} {g : X → B} {u : Y → C} {v : Y → D}
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u) (hv : Measurable v)
    (hx : IndepFun f g μ) (hy : IndepFun u v ν) :
    IndepFun (Prod.map f u) (Prod.map g v) (μ.prod ν) := by
  refine (indepFun_iff_map_prod_eq_prod_map_map (hf.prodMap hu).aemeasurable
    (hg.prodMap hv).aemeasurable).mpr ?_
  rw [← Measure.map_prod_map _ _ hf hu, ← Measure.map_prod_map _ _ hg hv, ← regroup,
    ← hx.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    ← hy.map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable,
    Measure.map_prod_map _ _ (hf.prodMk hg) (hu.prodMk hv),
    Measure.map_map (by fun_prop) ((hf.prodMk hg).prodMap (hu.prodMk hv))]
  rfl

end Regroup

section Conditioning

variable {Ω A Y : Type} {F G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  [mA : MeasurableSpace A] [mY : MeasurableSpace Y]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- An almost sure identity remains valid in almost every conditional kernel. -/
private lemma ae_inside {p : Ω → Prop} (hF : F ≤ mΩ) (h : ∀ᵐ ω ∂μ, p ω) :
    ∀ᵐ ω ∂μ, ∀ᵐ x ∂condExpKernel μ F ω, p x := by
  apply ae_of_ae_trim hF
  apply Measure.ae_ae_of_ae_comp
  rwa [condExpKernel_comp_trim hF]

/-- A countable vector known under F stays fixed under its conditional kernels. -/
private lemma vector_known {I : Type} [Countable I] {v : Ω → I → ℝ}
    (hF : F ≤ mΩ) (hv : Measurable[F] v) :
    ∀ᵐ ω ∂μ, v =ᵐ[condExpKernel μ F ω] fun _ => v ω := by
  filter_upwards [ae_all_iff.mpr fun i => Retain.known_in_kernel (μ := μ) hF
    ((measurable_pi_apply i).comp hv)] with ω hω
  filter_upwards [ae_all_iff.mpr hω] with x hx using funext hx

/-- Integrate a conditional expectation established separately for each value of D.
The target information must determine the answer and be determined by D and Z. -/
private theorem lift_condExp {D : Ω → A} {Z : Ω → Y}
    {f g : Ω → ℝ} (hD : Measurable D) (hZ : Measurable Z)
    (hG : G ≤ (mA.prod mY).comap (fun ω => (D ω, Z ω)))
    (hf : Integrable f μ) (hg : Integrable g μ) (hgm : Measurable[G] g)
    (hfixed : ∀ᵐ ω ∂μ, D =ᵐ[condExpKernel μ (mA.comap D) ω] fun _ => D ω)
    (hlocal : ∀ᵐ ω ∂μ, let ν := condExpKernel μ (mA.comap D) ω
      ν[f | mY.comap Z] =ᵐ[ν] g) :
    μ[f | G] =ᵐ[μ] g := by
  have hle := hG.trans (hD.prodMk hZ).comap_le
  refine (ae_eq_condExp_of_forall_setIntegral_eq (g := g) (μ := μ) hle hf
    (fun _ _ _ => hg.integrableOn) (fun s hs _ => ?_) hgm.stronglyMeasurable.aestronglyMeasurable).symm
  have hs' := hle s hs
  rw [← integral_indicator hs', ← integral_indicator hs',
    ← integral_condExp hD.comap_le (f := s.indicator g),
    ← integral_condExp hD.comap_le (f := s.indicator f)]
  refine integral_congr_ae ((condExp_ae_eq_integral_condExpKernel hD.comap_le
    (hg.indicator hs')).trans (EventuallyEq.trans ?_
      (condExp_ae_eq_integral_condExpKernel hD.comap_le (hf.indicator hs')).symm))
  obtain ⟨t, ht, hst⟩ := hG s hs
  filter_upwards [hfixed, hlocal, hf.condExpKernel_ae (m := mA.comap D)] with ω hω hν hi
  let ν := condExpKernel μ (mA.comap D) ω
  let u := (fun x => (D ω, Z x)) ⁻¹' t
  have hu : MeasurableSet[mY.comap Z] u :=
    (measurable_const.prodMk (show Measurable[mY.comap Z] Z from
      Measurable.of_comap_le le_rfl)) ht
  have he : s =ᵐ[ν] u := by
    rw [← hst]
    filter_upwards [hω] with x hx
    change (D x, Z x) ∈ t ↔ (D ω, Z x) ∈ t
    rw [hx]
  change (∫ x, s.indicator g x ∂ν) = ∫ x, s.indicator f x ∂ν
  rw [integral_indicator hs', integral_indicator hs', setIntegral_congr_set he,
    setIntegral_congr_set (f := f) he, ← setIntegral_condExp hZ.comap_le hi hu]
  exact integral_congr_ae (ae_restrict_of_ae hν.symm)

end Conditioning

section Prefix

variable (i : Fin k)

/-- The preceding observations from the same block, indexed without padding. -/
private def earlier (m : Fin k → ℕ) (i : Fin k) (j a : ℕ) :
    Finset (Fin (batches m) × Fin (size (m i))) :=
  Finset.univ.filter fun p => before (m := m) i j a ⟨i, p⟩

private lemma earlier_card (j : Fin (batches m)) (a : Fin (size (m i))) :
    Fintype.card ↥(earlier m i j a) = j.val * size (m i) + a.val := by
  rw [Fintype.card_coe]
  have he : earlier m i j a = (Finset.Iio j ×ˢ Finset.univ) ∪ ({j} ×ˢ Finset.Iio a) := by
    ext ⟨u, w⟩
    simp only [earlier, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, Finset.mem_singleton, Finset.mem_Iio, and_true]
    simp [before, Fin.lt_def, Fin.ext_iff, -Fin.val_fin_lt]
  rw [he, Finset.card_union_of_disjoint]
  · simp [Fin.card_Iio]
  · rw [Finset.disjoint_left]
    rintro ⟨u, w⟩ hu hw
    exact (Finset.mem_Iio.mp (Finset.mem_product.mp hu).1).ne
      (Finset.mem_singleton.mp (Finset.mem_product.mp hw).1)

variable (j a : ℕ)

private def ownSlot (p : ↥(earlier m i j a)) : Slot m := ⟨i, p.val⟩

private lemma own_injective : Function.Injective (ownSlot (m := m) i j a) := by
  intro p q h
  exact Subtype.ext (by simpa [ownSlot] using h)

private def own (P : Set (Radii k)) (i : Fin k) (j a : ℕ) (x : Experiment m)
    (p : ↥(earlier m i j a)) : ℝ := obs P (ownSlot i j a p) x

private lemma measurable_own (P : Set (Radii k)) :
    Measurable (own (m := m) P i j a) :=
  Measurable.of_eval fun _ => measurable_obs _ _

private lemma sum_own (P : Set (Radii k)) (x : Experiment m) :
    (∑ p, own P i j a x p) = priorSum P i j a x := by
  change (∑ p : ↥(earlier m i j a), obs P ⟨i, p.val⟩ x) = _
  rw [← Finset.sum_subtype (p := fun p => p ∈ earlier m i j a) (earlier m i j a) (fun _ => Iff.rfl)
    (fun p => obs P ⟨i, p⟩ x)]
  unfold earlier priorSum
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  rfl

/-- The sum entering the rate posterior is known from the actual past. -/
theorem measurable_priorSum (P : Set (Radii k)) :
    Measurable[past P m i j a] (priorSum (m := m) P i j a) := by
  have h : Measurable[past P m i j a] (prefixValues (m := m) P i j a) :=
    Measurable.of_comap_le le_rfl
  exact Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun b _ =>
    (measurable_pi_apply (⟨i, l, b⟩ : Slot m)).comp h

end Prefix

section OtherBlocks

open Independent

/-- The information in all raw body coordinates outside block i. -/
abbrev others (m : Fin k → ℕ) (i : Fin k) : MeasurableSpace (Experiment m) :=
  MeasurableSpace.comap (fun x : Experiment m => otherBlocks i x.1) inferInstance

/-- Raw coordinates outside any block are measurable in the experiment. -/
lemma others_le (m : Fin k → ℕ) (i : Fin k) :
    others m i ≤ (inferInstance : MeasurableSpace (Experiment m)) :=
  ((measurable_otherBlocks i).comp measurable_fst).comap_le

/-- For admissible P the cutoff in actual mean-width units depends only on other blocks. -/
theorem scaled_known (hP : Admissible P) (i : Fin k) :
    Measurable[others m i] (scaled (m := m) P i) := by
  have hr : Measurable[others m i] (fun x : Experiment m => ConditionalCube.rest i x.1) :=
    Measurable.of_comap_le le_rfl
  have he : scaled (m := m) P i = fun x : Experiment m =>
      Projection.W P i (ConditionalCube.rest i x.1) / meanWidth P m i := by
    simp only [Projection.W_rest]
    rfl
  rw [he]
  exact ((Projection.measurable_W hP i).comp hr).div_const _

private abbrev OtherSlots (m : Fin k → ℕ) (i : Fin k) := {t : Slot m // t.1 ≠ i}

/-- Reveal all noises of other blocks as well as their raw coordinates. -/
private def outside (i : Fin k) :
    Experiment m → ConditionalCube.Rest m i × (OtherSlots m i → ℝ) :=
  Prod.map (otherBlocks i) (readCoords Subtype.val)

private lemma measurable_outside (m : Fin k → ℕ) (i : Fin k) :
    Measurable (outside (m := m) i) :=
  (measurable_otherBlocks i).prodMap (measurable_readCoords _)

private abbrev external (m : Fin k → ℕ) (i : Fin k) :=
  MeasurableSpace.comap (outside (m := m) i) inferInstance

private lemma others_le_external (m : Fin k → ℕ) (i : Fin k) :
    others m i ≤ external m i := by
  have hd : Measurable[external m i] (outside (m := m) i) := Measurable.of_comap_le le_rfl
  exact (measurable_fst.comp hd).comap_le

private lemma outside_fixed (i : Fin k) {μ : Measure (Experiment m)} [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂μ, outside i =ᵐ[condExpKernel μ (external m i) ω] fun _ => outside i ω := by
  have hle : external m i ≤ (inferInstance : MeasurableSpace (Experiment m)) :=
    (measurable_outside m i).comap_le
  have hd : Measurable[external m i] (outside (m := m) i) := Measurable.of_comap_le le_rfl
  filter_upwards [vector_known (μ := μ) hle (measurable_fst.comp hd),
    vector_known (μ := μ) hle (measurable_snd.comp hd)] with ω h₁ h₂
  filter_upwards [h₁, h₂] with x hx hy using Prod.ext hx hy

/-- The other blocks and their noises determine every other block's observations. -/
private lemma obs_other (P : Set (Radii k)) (i : Fin k) (t : Slot m) (ht : t.1 ≠ i) :
    Measurable[external m i] (obs P t) := by
  let _ : MeasurableSpace (Experiment m) := external m i
  have hd : Measurable[external m i] (outside (m := m) i) := Measurable.of_comap_le le_rfl
  have hz := (measurable_pi_apply (⟨t, ht⟩ : OtherSlots m i)).comp (measurable_snd.comp hd)
  have hc : Measurable[external m i] (fun x : Experiment m =>
      fun b : Fin (m t.1) => x.1 ⟨t.1, b⟩) :=
    Measurable.of_eval fun b => (measurable_pi_apply
      (⟨⟨t.1, b⟩, ht⟩ : {c : Coord m // c.1 ≠ i})).comp (measurable_fst.comp hd)
  exact hz.div (hc.norm.div_const _)

/-- The entire prefix is recovered from the outside data and the own-block prefix. -/
private lemma info_le (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (j a : ℕ) :
    past P m i j a ⊔ others m i ≤ MeasurableSpace.comap
      (fun x : Experiment m => (outside i x, own P i j a x))
      (MeasurableSpace.prod inferInstance inferInstance) := by
  rw [MeasurableSpace.comap_prodMk, past_eq_observed]
  refine sup_le (iSup_le fun t => iSup_le fun ht => ?_)
    ((others_le_external m i).trans le_sup_left)
  by_cases he : t.1 = i
  · rcases t with ⟨u, p⟩
    change u = i at he
    subst u
    have hp : p ∈ earlier m i j a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    have ho : Measurable[MeasurableSpace.comap (own (m := m) P i j a) inferInstance]
        (own (m := m) P i j a) := Measurable.of_comap_le le_rfl
    exact ((measurable_pi_apply (⟨p, hp⟩ : ↥(earlier m i j a))).comp ho).comap_le.trans
      le_sup_right
  · exact (obs_other P i t he).comap_le.trans le_sup_left

end OtherBlocks

section OneBlock

open Independent

/-- Under the actual product experiment, revealing the outside data preserves
the independent laws of the fraction and the selected own-block noises. -/
private lemma joint_inside (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) (j a : ℕ) :
    letI := law_probability hP hm
    ∀ᵐ ω ∂law P m, (condExpKernel (law P m) (external m i) ω).map
        (fun x => (fraction P i x.1, fresh (ownSlot i j a) x)) =
      ((uniform (body P m)).map (fraction P i)).prod (units ↥(earlier m i j a)) := by
  let _ := law_probability hP hm
  let _ := hP.uniform_probability hm
  let v := (Subtype.val : OtherSlots m i → Slot m)
  let e := ownSlot (m := m) i j a
  have hd : Disjoint (Set.range v) (Set.range e) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨t, rfl⟩ ⟨p, hp⟩
    exact t.property (congrArg Sigma.fst hp.symm)
  have hT := measurable_fraction (m := m) hP i
  have hi : IndepFun (outside i)
      (fun x : Experiment m => (fraction P i x.1, fresh e x)) (law P m) :=
    independent_pairs (ν := units (Slot m)) (measurable_otherBlocks i) hT (measurable_readCoords v)
      (measurable_readCoords e) (indepFun_otherBlocks hP m i) (indep_readCoords hd)
  have hz : Measurable (fun x : Experiment m => (fraction P i x.1, fresh e x)) :=
    (hT.comp measurable_fst).prodMk (measurable_fresh _)
  filter_upwards [kernel_map_of_indep (μ := law P m)
    (measurable_outside m i).comap_le hz hi] with ω hω
  refine hω.trans ?_
  change ((uniform (body P m)).prod (units (Slot m))).map
    (Prod.map (fraction P i) (readCoords e)) = _
  rw [← Measure.map_prod_map _ _ hT (measurable_readCoords e),
    units_map_readCoords (own_injective i j a)]

private lemma scaled_pos (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    ∀ᵐ x ∂law P m, 0 < scaled P i x := by
  filter_upwards [(fst_preserving P m).quasiMeasurePreserving.ae
    (ae_permitted_pos hP (hm i))] with x hx
  exact div_pos hx (hP.meanWidth_pos hm i)

/-- At almost every outside record, the rate is the fixed cutoff times
the block fraction, jointly with the independent unit noises. -/
private lemma rate_inside (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) (j a : ℕ) :
    letI := law_probability hP hm
    ∀ᵐ ω ∂law P m, (condExpKernel (law P m) (external m i) ω).map
        (fun x => (rate P i x, fresh (ownSlot i j a) x)) =
      ((volume.restrict (Ioc 0 (scaled P i ω))).withDensity
        (powerDensity (m i) (scaled P i ω))).prod (units ↥(earlier m i j a)) := by
  let _ := law_probability hP hm
  have hle := (measurable_outside m i).comap_le
  have hk := Retain.known_in_kernel (μ := law P m) hle
    ((scaled_known hP i).mono (others_le_external m i) le_rfl)
  have he : ∀ᵐ x ∂law P m, rate P i x = scaled P i x * fraction P i x.1 := by
    filter_upwards [(fst_preserving P m).quasiMeasurePreserving.ae
      (ae_radius_eq_mul hP m i)] with x hx
    unfold rate scaled
    rw [hx, div_mul_eq_mul_div]
  filter_upwards [joint_inside hP hm i j a, hk, ae_inside hle he, scaled_pos hP hm i]
    with ω hj hb hr hp
  let f : ℝ → ℝ := fun t => scaled P i ω * t
  have hf : Measurable f := measurable_const.mul measurable_id
  have hmap := congrArg (Measure.map (Prod.map f id)) hj
  have hT : Measurable (fun x : Experiment m => fraction P i x.1) :=
    (measurable_fraction hP i).comp measurable_fst
  rw [Measure.map_map (hf.prodMap measurable_id) (hT.prodMk (measurable_fresh _)),
    ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id,
    Measure.map_map hf (measurable_fraction hP i)] at hmap
  rw [← scaled_fraction_law hP (hm i) hp]
  refine (Measure.map_congr ?_).trans hmap
  filter_upwards [hr, hb] with x hx hxb
  exact Prod.ext (hx.trans (congrArg (· * fraction P i x.1) hxb)) rfl

end OneBlock

section Sampling

private lemma measurable_record (s : Set (Slot m)) : Measurable (record s) :=
  measurable_id.prodMap (measurable_readCoords _)

/-- Given the point and the noises already used, an unused slot still has the
exponential law with its actual block rate, for positive dimensions. -/
theorem fresh_sampling (hP : Admissible P) (hm : ∀ i, 0 < m i) {s : Set (Slot m)}
    {t : Slot m} (ht : t ∉ s) :
    letI := law_probability hP hm
    ∀ᵐ x ∂law P m,
      (condExpKernel (law P m) (MeasurableSpace.comap (record s) inferInstance) x).map
        (obs P t) = expMeasure (rate P t.1 x) := by
  let _ := law_probability hP hm
  let _ := hP.uniform_probability hm
  let N (x : Experiment m) := x.2 t
  have hN : Measurable N := (measurable_pi_apply t).comp measurable_snd
  have hind : IndepFun (record s) N (law P m) :=
    (record_indep_fresh (e := fun _ : Unit => t) hP hm (fun _ => ht)).comp
      measurable_id (measurable_pi_apply ())
  have hmap : (law P m).map N = expMeasure 1 := by
    change ((uniform (body P m)).prod (units (Slot m))).map
      (Function.eval t ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_pi_apply t) measurable_snd, measurePreserving_snd.map_eq,
      units_eval]
  have hR : Measurable[MeasurableSpace.comap (record s) inferInstance] (rate P t.1) :=
    (measurable_rate P t.1).mono (le_sup_right.trans (observed_sup_le_record P s)) le_rfl
  have hle := (measurable_record s).comap_le
  filter_upwards [rates_pos hP hm, kernel_map_of_indep hle hN hind,
    Retain.known_in_kernel (μ := law P m) hle hR] with x hp hx hr
  have hn : HasLaw N (expMeasure 1)
      (condExpKernel (law P m) (MeasurableSpace.comap (record s) inferInstance) x) :=
    ⟨hN.aemeasurable, hx.trans hmap⟩
  have he : obs P t =ᵐ[condExpKernel (law P m) (MeasurableSpace.comap (record s) inferInstance) x]
      fun y => N y / rate P t.1 x :=
    hr.mono fun y hy => congrArg (N y / ·) hy
  exact ((exponential_div (hp t.1) hn).congr he).map_eq

/-- Under admissibility and positive dimensions, the fresh exceedance probability
given the point and any set of earlier noises is exponential survival. -/
theorem fresh_exceedance (hP : Admissible P) (hm : ∀ i, 0 < m i) {s : Set (Slot m)}
    {t : Slot m} (ht : t ∉ s) :
    (law P m)⟦obs P t ⁻¹' Ioi 1 | MeasurableSpace.comap (record s) inferInstance⟧ =ᵐ[law P m]
      fun x => Real.exp (-rate P t.1 x) := by
  let _ := law_probability hP hm
  have hZ := measurable_obs P t
  refine (condExpKernel_ae_eq_condExp (measurable_record s).comap_le
    (hZ measurableSet_Ioi)).symm.trans ?_
  filter_upwards [fresh_sampling hP hm ht, rates_pos hP hm] with x hx hp
  refine Eq.trans ?_ (Estimate.exponential_exceedance (hp t.1))
  rw [← hx, Measure.real, Measure.real, Measure.map_apply hZ measurableSet_Ioi]

end Sampling

/-- For admissible P and positive dimensions, the predictor is measurable from
the observed past and the raw coordinates outside the selected block. -/
theorem measurable_chance (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) (j a : ℕ) :
    Measurable[past P m i j a ⊔ others m i] (chance (m := m) P i j a) :=
  Estimate.measurable_prob (exponent_nonneg (hm i) (j * size (m i) + a))
    ((measurable_priorSum i j a P).mono le_sup_left le_rfl)
    ((scaled_known hP i).mono le_sup_right le_rfl)

/-- For admissible P and positive dimensions, conditioning the exponential
survival on the past and all other blocks yields the truncated-rate quotient. -/
theorem survival_actual (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (i : Fin k) (j : Fin (batches m)) (a : Fin (size (m i))) :
    (law P m)[fun x => Real.exp (-rate P i x) | past P m i j a ⊔ others m i] =ᵐ[law P m]
      chance P i j a := by
  let _ := law_probability hP hm
  have hR := (measurable_rate P i).mono (radiiInfo_le m) le_rfl
  have hf : Integrable (fun x => Real.exp (-rate P i x)) (law P m) := by
    refine (integrable_const (1 : ℝ)).mono' hR.neg.exp.aestronglyMeasurable ?_
    filter_upwards [rates_pos hP hm] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hx i).le)
  have hg : Integrable (chance P i j a) (law P m) :=
    (Estimate.signal_memLp (exponent_nonneg (hm i) (j.val * size (m i) + a.val))
      ((measurable_priorSum i j a P).mono (past_le P m i j a) le_rfl)
      (scaled_memLp hP hm i) (scaled_pos hP hm i)).integrable one_le_two
  refine lift_condExp (measurable_outside m i) (measurable_own i j a P)
    (info_le P m i j a) hf hg (measurable_chance hP hm i j a) (outside_fixed i) ?_
  have hk := Retain.known_in_kernel (μ := law P m) (measurable_outside m i).comap_le
    ((scaled_known hP i).mono (others_le_external m i) le_rfl)
  filter_upwards [rate_inside hP hm i j a, scaled_pos hP hm i, hk,
    hf.condExpKernel_ae (m := external m i)] with ω hj hb hfix hi
  refine (survival_fixed (hm i) hb hR (measurable_fresh (ownSlot i j a))
    (measurable_own i j a P) (fun _ _ => rfl) hj hi).trans ?_
  filter_upwards [hfix] with x hx
  simp only [earlier_card, sum_own, chance, hx]

/-- In the actual experiment on an admissible body with positive dimensions,
the fresh observation exceeds one with the predicted conditional probability. -/
theorem exceedance_pos (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (i : Fin k) (j : Fin (batches m)) (a : Fin (size (m i))) :
    (law P m)⟦obs P (m := m) ⟨i, j, a⟩ ⁻¹' Ioi 1 | past P m i j a ⊔ others m i⟧
      =ᵐ[law P m] chance P i j a := by
  let _ := law_probability hP hm
  let s : Set (Slot m) := {t | before i j a t}
  have ht : (⟨i, j, a⟩ : Slot m) ∉ s := by simp [s, before]
  have hr : Measurable[MeasurableSpace.comap (record s) inferInstance] (record s) :=
    Measurable.of_comap_le le_rfl
  have hle : past P m i j a ⊔ others m i ≤ MeasurableSpace.comap (record s) inferInstance := by
    rw [past_eq_observed]
    exact sup_le (le_sup_left.trans (observed_sup_le_record P s))
      ((Independent.measurable_otherBlocks i).comp (measurable_fst.comp hr)).comap_le
  refine (condExp_condExp_of_le hle (measurable_record s).comap_le).symm.trans ?_
  exact (condExp_congr_ae (fresh_exceedance hP hm ht)).trans (survival_actual hP hm i j a)

/-- Section 2 conditional exceedance for any experiment slot under admissibility
and the dimension bound two, given the past and all other raw blocks. -/
theorem exceedance (hP : Admissible P) (hm : ∀ i, 2 ≤ m i)
    (i : Fin k) (j : Fin (batches m)) (a : Fin (size (m i))) :
    (law P m)⟦obs P (m := m) ⟨i, j, a⟩ ⁻¹' Ioi 1 | past P m i j a ⊔
      MeasurableSpace.comap (fun x : Experiment m => Independent.otherBlocks i x.1)
        inferInstance⟧ =ᵐ[law P m] chance P i j a :=
  exceedance_pos hP (fun u => lt_of_lt_of_le (by decide : 0 < 2) (hm u)) i j a

/-- Section 2 conditional exceedance at a selected position, with the natural
batch and slot bounds of the direct information sum. -/
theorem exceedance_selected (hP : Admissible P) (hm : ∀ i, 2 ≤ m i)
    (i : Fin k) {j a : ℕ} (hj : j < count (m i)) (ha : a < size (m i)) :
    (law P m)⟦obs P (m := m) ⟨i, ⟨j, hj.trans_le
      (Finset.le_sup (f := fun u => count (m u)) (Finset.mem_univ i))⟩, ⟨a, ha⟩⟩ ⁻¹' Ioi 1 |
      past P m i j a ⊔ MeasurableSpace.comap
        (fun x : Experiment m => Independent.otherBlocks i x.1) inferInstance⟧
      =ᵐ[law P m] chance P i j a :=
  exceedance hP hm i ⟨j, hj.trans_le
    (Finset.le_sup (f := fun u => count (m u)) (Finset.mem_univ i))⟩ ⟨a, ha⟩

end BlockMax.OneRate
