-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.RealBatch
public import BlockMax.Variance
public import BlockMax.Prior
public import BlockMax.RadialLaw

/-! # Conditional law of the radii after completed batches

The measured observations are a rescaling of independent unit exponentials.
Their joint density with the radii factors into an observation density and
a normalized posterior density on the original body of radii.
-/

@[expose] public section
noncomputable section
namespace BlockMax.Bayes

open MeasureTheory ProbabilityTheory Filter Exponential RealBatch
open scoped ENNReal

section Disintegration

variable {Ω X Y : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] [mY : MeasurableSpace Y]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {R : Ω → X} {Z : Ω → Y}

/-- A joint law with a Markov factor gives the conditional law given the observation. -/
theorem conditional_of_compProd (hR : Measurable R) (hZ : Measurable Z)
    {ν : Measure Y} [SFinite ν] {κ : Kernel Y X} [IsMarkovKernel κ]
    (hj : μ.map (fun ω => (Z ω, R ω)) = ν ⊗ₘ κ) :
    ∀ᵐ ω ∂μ, (condExpKernel μ (mY.comap Z) ω).map R = κ (Z ω) := by
  have hz : μ.map Z = ν := by
    have h := congrArg Measure.fst hj
    rw [Measure.fst_compProd, Measure.fst, Measure.map_map measurable_fst (hZ.prodMk hR)] at h
    exact h
  have hz' : Measurable[mY.comap Z] Z := Measurable.of_comap_le le_rfl
  have he : (condExpKernel μ (mY.comap Z)).map R =ᵐ[μ.trim hZ.comap_le] κ.comap Z hz' := by
    apply Kernel.ae_eq_of_compProd_eq
    have hdiag : @Measurable Ω (Ω × Ω) mΩ ((mY.comap Z).prod mΩ) Function.diag :=
      (measurable_id'' hZ.comap_le).prodMk measurable_id
    rw [Measure.compProd_map hR, compProd_trim_condExpKernel,
      Measure.map_map ((@measurable_id Ω (mY.comap Z)).prodMap hR) hdiag]
    apply Measure.ext_prod
    rintro _ t ⟨s, hs, rfl⟩ ht
    have hpre : MeasurableSet[mY.comap Z] (Z ⁻¹' s) := hz' hs
    rw [Measure.map_apply (((@measurable_id Ω (mY.comap Z)).prodMap hR).comp hdiag) (hpre.prod ht),
      Measure.compProd_apply_prod hpre ht,
      setLIntegral_trim hZ.comap_le ((κ.comap Z hz').measurable_coe ht) hpre]
    simp_rw [Kernel.comap_apply]
    rw [← setLIntegral_map hs (κ.measurable_coe ht) hZ, hz,
      ← Measure.compProd_apply_prod hs ht, ← hj, Measure.map_apply (hZ.prodMk hR) (hs.prod ht)]
    rfl
  filter_upwards [ae_eq_of_ae_eq_trim he] with ω hω
  rwa [Kernel.map_apply _ hR, Kernel.comap_apply] at hω

/-- For a measurable factored density, the normalized second factor disintegrates the joint law. -/
theorem conditional_of_density (hR : Measurable R) (hZ : Measurable Z)
    {ρ : Measure X} [SFinite ρ] {ν : Measure Y} [SFinite ν]
    {d : Y → ℝ≥0∞} {p : Y → X → ℝ≥0∞} (hd : Measurable d)
    (hp : Measurable (Function.uncurry p)) (hn : ∀ y, IsProbabilityMeasure (ρ.withDensity (p y)))
    (hj : μ.map (fun ω => (Z ω, R ω)) =
      (ν.prod ρ).withDensity (fun a => d a.1 * p a.1 a.2)) :
    ∀ᵐ ω ∂μ, (condExpKernel μ (mY.comap Z) ω).map R = ρ.withDensity (p (Z ω)) := by
  let κ := (Kernel.const Y ρ).withDensity p
  have hk (y : Y) : κ y = ρ.withDensity (p y) := by
    exact (Kernel.withDensity_apply _ hp y).trans (by rw [Kernel.const_apply])
  let _ : IsMarkovKernel κ := ⟨fun y => by rw [hk]; exact hn y⟩
  have h : μ.map (fun ω => (Z ω, R ω)) = ν.withDensity d ⊗ₘ κ := by
    rw [hj, Measure.withDensity_compProd_withDensity hd hp, Measure.compProd_const]
  filter_upwards [conditional_of_compProd hR hZ h] with ω hω using hω.trans (hk _)

omit [StandardBorelSpace Ω] [MeasurableSpace.CountablyGenerated X] [IsProbabilityMeasure μ] in
/-- Push independent noise through a measurable observation map. A pointwise
factorization of prior times likelihood gives the joint density in observation-first order. -/
theorem joint_of_noise {N : Type} [MeasurableSpace N] {U : Ω → N}
    {ρ : Measure X} [SFinite ρ] {ν : Measure Y} [SFinite ν] {η : Measure N} [SFinite η]
    {f : X → ℝ≥0∞} {T : X → N → Y} {g : X → Y → ℝ≥0∞} {w : Y × X → ℝ≥0∞}
    (hR : Measurable R) (hU : Measurable U) (hf : Measurable f)
    (hT : Measurable (Function.uncurry T)) (hw : Measurable w)
    (hprior : μ.map (fun ω => (R ω, U ω)) = (ρ.withDensity f).prod η)
    (hl : ∀ᵐ r ∂ρ, Measurable (g r) ∧ η.map (T r) = ν.withDensity (g r) ∧
      ∀ z, f r * g r z = w (z, r)) :
    μ.map (fun ω => (T (R ω) (U ω), R ω)) = (ν.prod ρ).withDensity w := by
  let F (a : X × N) := (T a.1 a.2, a.1)
  have hF : Measurable F := hT.prodMk measurable_fst
  change μ.map (F ∘ (fun ω => (R ω, U ω))) = _
  rw [← Measure.map_map hF (hR.prodMk hU), hprior]
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hφF : Measurable (fun p => φ (F p)) := hφ.comp hF
  rw [lintegral_map hφ hF, lintegral_prod _ hφF.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hf hφF.lintegral_prod_right',
    lintegral_withDensity_eq_lintegral_mul _ hw hφ,
    lintegral_prod_symm _ (hw.mul hφ).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hl] with r hr
  obtain ⟨hg, hm, he⟩ := hr
  have hφr : Measurable (fun z => φ (z, r)) := hφ.comp (measurable_id.prodMk measurable_const)
  have hTr : Measurable (T r) := hT.comp (measurable_const.prodMk measurable_id)
  change f r * (∫⁻ n, φ (T r n, r) ∂η) = ∫⁻ z, w (z, r) * φ (z, r) ∂ν
  rw [← lintegral_map hφr hTr, hm, lintegral_withDensity_eq_lintegral_mul _ hg hφr,
    ← lintegral_const_mul _ (hg.mul hφr)]
  simp only [Pi.mul_apply, ← mul_assoc, he]

end Disintegration

section ExponentialProduct

variable {I : Type} [Fintype I]

/-- Joint likelihood for a finite collection of exponential rates. -/
def likelihood (a z : I → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ t, exponentialPDFReal (a t) (z t))

/-- The finite product likelihood is measurable for every rate vector. -/
lemma measurable_likelihood (a : I → ℝ) : Measurable (likelihood a) := by
  unfold likelihood
  fun_prop

/-- Positive rates give a product density on the entire observation space,
including when there are no observations. -/
theorem pi_expMeasure {a : I → ℝ} (ha : ∀ t, 0 < a t) :
    (Measure.pi fun t => expMeasure (a t)) = volume.withDensity (likelihood a) := by
  let f := fun t => exponentialPDFReal (a t)
  have h0 (t : I) (x : ℝ) : 0 ≤ f t x := exponentialPDFReal_nonneg (ha t) x
  have hi (t : I) : Integrable (f t) := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      (measurable_exponentialPDFReal (a t)).aestronglyMeasurable
      (ae_of_all _ (h0 t))).mp ?_
    change ∫⁻ x, exponentialPDF (a t) x ≠ ∞
    rw [lintegral_exponentialPDF_eq_one (ha t)]
    exact ENNReal.one_ne_top
  let _ (t : I) := isProbabilityMeasure_expMeasure (ha t)
  refine Measure.pi_eq fun s hs => ?_
  let ν := fun t => (volume : Measure ℝ).restrict (s t)
  have his (t : I) : Integrable (f t) (ν t) := (hi t).restrict
  have hprod := Integrable.fintype_prod his
  have hn : ∀ z : I → ℝ, 0 ≤ ∏ t, f t (z t) :=
    fun z => Finset.prod_nonneg fun t _ => h0 t (z t)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  change (∫⁻ z, ENNReal.ofReal (∏ t, f t (z t)) ∂Measure.pi ν) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hprod (ae_of_all _ hn),
    integral_fintype_prod_eq_prod (μ := ν) f,
    ENNReal.ofReal_prod_of_nonneg (fun t _ => integral_nonneg (h0 t))]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (his t) (ae_of_all _ (h0 t))]
  exact (withDensity_apply (exponentialPDF (a t)) (hs t)).symm

/-- Coordinatewise division of unit exponentials produces the likelihood for positive rates. -/
theorem map_div_units {a : I → ℝ} (ha : ∀ t, 0 < a t) :
    (units I).map (fun n t => n t / a t) = volume.withDensity (likelihood a) := by
  have h := (indep_units I).comp (fun t x => x / a t) (fun _ => measurable_id.div_const _)
  have he (t : I) : (units I).map (fun n => n t / a t) = expMeasure (a t) :=
    (exponential_div (ha t) (μ := units I) (Z := fun n => n t)
      ⟨(measurable_pi_apply t).aemeasurable, units_eval t⟩).map_eq
  rw [← pi_expMeasure ha]
  have hind : iIndepFun (fun t (n : I → ℝ) => n t / a t) (units I) := h
  have hh := hind.map_fun_eq_pi_map (fun t => ((measurable_pi_apply t).div_const _).aemeasurable)
  simp_rw [he] at hh
  exact hh

end ExponentialProduct

variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ} {j : ℕ}

/-- Slots belonging to the first `j` batches, grouped by block. -/
abbrev Seen (m : Fin k → ℕ) (j : ℕ) := Σ i : Fin k, Fin j × Fin (size (m i))

/-- Include a completed slot in the full array when the batch count permits it. -/
def includeSlot (hj : j ≤ batches m) (t : Seen m j) : Slot m :=
  ⟨t.1, t.2.1.castLE hj, t.2.2⟩

/-- Including `j` available batches keeps distinct slots distinct. -/
lemma includeSlot_injective (hj : j ≤ batches m) : Function.Injective (includeSlot hj) := by
  rintro ⟨i, a, b⟩ ⟨i', a', b'⟩ h
  have hi : i = i' := congrArg Sigma.fst h
  subst i'
  simp only [includeSlot, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h
  rw [Fin.castLE_injective hj h.1, h.2]

/-- The record contains the scaled observations, without any unrevealed noise. -/
def data (P : Set (Radii k)) (hj : j ≤ batches m) (ω : Experiment m) (t : Seen m j) : ℝ :=
  obs P (includeSlot hj t) ω

/-- Each available record is measurable in the full experiment. -/
lemma measurable_data (P : Set (Radii k)) (hj : j ≤ batches m) :
    Measurable (data P hj) :=
  Measurable.of_eval fun t => measurable_obs P (includeSlot hj t)

/-- For `j` available batches, their record generates exactly the completed filtration. -/
theorem completed_eq_comap (P : Set (Radii k)) (hj : j ≤ batches m) :
    completed P m j = MeasurableSpace.comap (data P hj) inferInstance := by
  apply le_antisymm
  · refine iSup_le fun t => iSup_le fun ht => ?_
    let u : Seen m j := ⟨t.1, ⟨t.2.1.val, ht⟩, t.2.2⟩
    have hd : Measurable[MeasurableSpace.comap (data P hj) inferInstance] (data P hj) :=
      Measurable.of_comap_le le_rfl
    exact ((measurable_pi_apply u).comp hd).comap_le
  · apply Measurable.comap_le
    refine @Measurable.of_eval _ _ _ (completed P m j) _ _ fun u => ?_
    exact Measurable.of_comap_le (le_iSup_of_le (includeSlot hj u)
      (le_iSup_of_le u.2.1.isLt le_rfl))

/-- The sum in a block uses exactly the entries of the completed record. -/
def total (z : Seen m j → ℝ) (i : Fin k) : ℝ :=
  ∑ a : Fin j, ∑ b : Fin (size (m i)), z ⟨i, a, b⟩

/-- At an available batch boundary the masked sum equals the record sum. -/
lemma total_data (P : Set (Radii k)) (hj : j ≤ batches m) (ω : Experiment m) (i : Fin k) :
    total (data P hj ω) i = priorSum P i j 0 ω := by
  unfold total priorSum
  apply Fintype.sum_of_injective (Fin.castLE hj) (Fin.castLE_injective hj)
  · intro a ha
    have h : ¬a.val < j := fun h => ha ⟨⟨a.val, h⟩, rfl⟩
    simp [prefixValues, before, h]
  · intro a
    simp [prefixValues, before, data, includeSlot, a.isLt]

/-- Rates in the units of the experiment for a fixed radius vector. -/
def rates (P : Set (Radii k)) (m : Fin k → ℕ) (j : ℕ) (r : Radii k) (t : Seen m j) : ℝ :=
  r t.1 / meanWidth P m t.1

/-- Weight after observing a specified record in the first `j` batches. -/
def weight (P : Set (Radii k)) (m : Fin k → ℕ) (j : ℕ) (z : Seen m j → ℝ) : Radii k → ℝ :=
  posteriorWeight m (fun i => j * size (m i)) (fun i => total z i / meanWidth P m i)

/-- Product of the scales for all observed slots, independent of the radii. -/
def scales (P : Set (Radii k)) (m : Fin k → ℕ) (j : ℕ) : ℝ :=
  ∏ i, meanWidth P m i ^ (j * size (m i))

/-- Density on `P` obtained by normalizing a real weight. -/
def normalized (P : Set (Radii k)) (p : Radii k → ℝ) (r : Radii k) : ℝ≥0∞ :=
  ENNReal.ofReal (p r / Cutoff.mass P p)

/-- Marginal observation density, extended by zero outside the nonnegative orthant. -/
def marginal (P : Set (Radii k)) (m : Fin k → ℕ) (j : ℕ) (z : Seen m j → ℝ) : ℝ≥0∞ :=
  Set.indicator {y : Seen m j → ℝ | 0 ≤ y}
    (fun y => ENNReal.ofReal (Cutoff.mass P (weight P m j y) /
      (Cutoff.mass P (posteriorWeight m 0 0) * scales P m j))) z

/-- The weight is jointly measurable in the record and the radius vector. -/
lemma measurable_weight (P : Set (Radii k)) (m : Fin k → ℕ) (j : ℕ) :
    Measurable (Function.uncurry (weight P m j)) := by
  unfold Function.uncurry weight posteriorWeight total
  fun_prop

/-- Integrating the joint weight over `P` gives a measurable function of the record. -/
lemma measurable_mass (P : Set (Radii k)) (m : Fin k → ℕ) (j : ℕ) :
    Measurable (fun z => Cutoff.mass P (weight P m j z)) :=
  (measurable_weight P m j).stronglyMeasurable.integral_prod_right.measurable

/-- The normalized density is jointly measurable in the record and the radii. -/
lemma measurable_posterior (P : Set (Radii k)) (m : Fin k → ℕ) (j : ℕ) :
    Measurable (Function.uncurry fun z => normalized P (weight P m j z)) :=
  ((measurable_weight P m j).div ((measurable_mass P m j).comp measurable_fst)).ennreal_ofReal

/-- The record density is measurable on the whole observation space. -/
lemma measurable_marginal (P : Set (Radii k)) (m : Fin k → ℕ) (j : ℕ) :
    Measurable (marginal P m j) :=
  (((measurable_mass P m j).div_const _).ennreal_ofReal).indicator measurableSet_Ici

/-- Admissibility gives positive mass for any counts and real tilt. -/
lemma weight_mass_pos (hP : Admissible P) (m q : Fin k → ℕ) (l : Radii k) :
    0 < Cutoff.mass P (posteriorWeight m q l) :=
  Cutoff.mass_pos hP (weight_continuous m q l).continuousOn
    (fun r _ hr => weight_pos m q l r hr)

/-- On an admissible set, normalization gives a probability law for every tilt. -/
lemma posterior_probability (hP : Admissible P) (m q : Fin k → ℕ) (l : Radii k) :
    IsProbabilityMeasure (Cutoff.law P (posteriorWeight m q l)) :=
  Cutoff.isProbabilityMeasure_law hP (weight_continuous m q l).continuousOn
    (fun r hr => weight_nonneg m q l r (hP.nonneg _ hr)) (fun r _ hr => weight_pos m q l r hr)

/-- The real exponential density vanishes on negative observations. -/
private lemma exp_pdf_real (a z : ℝ) :
    exponentialPDFReal a z = if 0 ≤ z then a * Real.exp (-(a * z)) else 0 := by
  simp [exponentialPDFReal, gammaPDFReal]

/-- For one block of positive dimension with positive scale, multiplying by
the likelihood adds the sample count to the power and the scaled sum to the tilt. -/
private lemma block_weight {d : ℕ} (hd : 0 < d) {w : ℝ} (hw : 0 < w) (r : ℝ)
    (z : Fin j × Fin (size d) → ℝ) (hz : 0 ≤ z) :
    r ^ (d - 1) * (∏ t, exponentialPDFReal (r / w) (z t)) * w ^ (j * size d) =
      r ^ (d + j * size d - 1) *
        Real.exp (-((∑ a, ∑ b, z (a, b)) / w) * r) := by
  have he (t) : exponentialPDFReal (r / w) (z t) =
      r / w * Real.exp (-(r / w * z t)) := by
    rw [exp_pdf_real, ite_eq_left (show 0 ≤ z t from hz t)]
  simp_rw [he]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Real.exp_sum,
    Finset.sum_neg_distrib, ← Finset.mul_sum, Fintype.sum_prod_type,
    show d + j * size d - 1 = d - 1 + j * size d by omega, pow_add, div_pow]
  rw [show -(r / w * (∑ a, ∑ b, z (a, b))) =
      -((∑ a, ∑ b, z (a, b)) / w) * r by ring]
  field_simp

/-- Multiplying the prior weight by all likelihoods gives the posterior weight
up to a fixed product of widths when every observation is nonnegative. -/
theorem weight_factor (hP : Admissible P) (hm : ∀ i, 0 < m i) (r : Radii k)
    (z : Seen m j → ℝ) (hz : 0 ≤ z) :
    posteriorWeight m 0 0 r * (∏ t, exponentialPDFReal (rates P m j r t) (z t)) *
      scales P m j = weight P m j z r := by
  rw [Prior.weight_zero, RadialLaw.weight, Fintype.prod_sigma, scales,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact block_weight (hm i) (hP.meanWidth_pos hm i) (r i) (fun t => z ⟨i, t⟩)
    (fun t => hz ⟨i, t⟩)

/-- On positive radii the prior times the exponential likelihood factors
into the record's marginal density times a normalized posterior, for all records. -/
theorem density_factor (hP : Admissible P) (hm : ∀ i, 0 < m i) {r : Radii k}
    (hr : ∀ i, 0 < r i) (z : Seen m j → ℝ) :
    normalized P (posteriorWeight m 0 0) r * likelihood (rates P m j r) z =
      marginal P m j z * normalized P (weight P m j z) r := by
  by_cases hz : 0 ≤ z
  · have h0 := weight_mass_pos hP m 0 0
    have h1 : 0 < Cutoff.mass P (weight P m j z) := weight_mass_pos hP _ _ _
    have hs : 0 < scales P m j :=
      Finset.prod_pos fun i _ => pow_pos (hP.meanWidth_pos hm i) _
    rw [marginal, Set.indicator_of_mem (show z ∈ {y | 0 ≤ y} from hz)]
    unfold normalized likelihood
    rw [← ENNReal.ofReal_mul (div_pos (weight_pos m 0 0 r hr) h0).le,
      ← ENNReal.ofReal_mul (div_pos h1 (mul_pos h0 hs)).le]
    congr 1
    field_simp
    exact weight_factor hP hm r z hz
  · obtain ⟨t, ht⟩ := not_forall.mp (show ¬∀ t, 0 ≤ z t from hz)
    have hzero : exponentialPDFReal (rates P m j r t) (z t) = 0 := by
      rw [exp_pdf_real, ite_eq_right ht]
    rw [marginal, Set.indicator_of_notMem (show z ∉ {y | 0 ≤ y} from hz), zero_mul,
      likelihood, Finset.prod_eq_zero (Finset.mem_univ t) hzero, ENNReal.ofReal_zero, mul_zero]

/-- On an admissible body with positive dimensions, the radii and the unit
noises selected by the completed record have the product of their two laws. -/
theorem radius_noise_law (hP : Admissible P) (hm : ∀ i, 0 < m i) (hj : j ≤ batches m) :
    (Exponential.law P m).map (fun ω => (radius ω.1, fresh (includeSlot hj) ω)) =
      ((volume.restrict P).withDensity (normalized P (posteriorWeight m 0 0))).prod
        (units (Seen m j)) := by
  change ((uniform (body P m)).prod (units (Slot m))).map
    (Prod.map radius (readCoords (includeSlot hj))) = _
  rw [← Measure.map_prod_map _ _ RadialLaw.continuous_radius.measurable
    (measurable_readCoords _), Prior.map_radius_prior hP hm,
    units_map_readCoords (includeSlot_injective hj)]
  rfl

/-- Joint density of the actual completed record and the radii, for admissible
`P`, positive dimensions, and an available number of complete batches. -/
theorem joint_completed (hP : Admissible P) (hm : ∀ i, 0 < m i) (hj : j ≤ batches m) :
    (Exponential.law P m).map (fun ω => (data P hj ω, radius ω.1)) =
      (volume.prod (volume.restrict P)).withDensity
        (fun a => marginal P m j a.1 * normalized P (weight P m j a.1) a.2) := by
  let T (r : Radii k) (n : Seen m j → ℝ) := fun t => n t / rates P m j r t
  have hT : Measurable (Function.uncurry T) := by
    unfold Function.uncurry T rates
    fun_prop
  have hf : Measurable (normalized P (posteriorWeight m 0 0)) :=
    ((weight_continuous m 0 0).measurable.div_const _).ennreal_ofReal
  have hw : Measurable (fun a : (Seen m j → ℝ) × Radii k =>
      marginal P m j a.1 * normalized P (weight P m j a.1) a.2) :=
    ((measurable_marginal P m j).comp measurable_fst).mul (measurable_posterior P m j)
  refine joint_of_noise (T := T) (g := fun r => likelihood (rates P m j r))
    (RadialLaw.continuous_radius.measurable.comp measurable_fst)
    (measurable_fresh _) hf hT hw (radius_noise_law hP hm hj) ?_
  filter_upwards [Cutoff.ae_mem_pos hP] with r hr
  have ha (t : Seen m j) : 0 < rates P m j r t :=
    div_pos (hr.2 t.1) (hP.meanWidth_pos hm t.1)
  exact ⟨measurable_likelihood _, map_div_units ha, density_factor hP hm hr.2⟩

/-- Given admissibility, positive block dimensions and `j` available batches,
the conditional radius law is the normalized posterior with the completed
counts and the sums of observations divided by the respective mean widths. -/
theorem posterior_completed (hP : Admissible P) (hm : ∀ i, 0 < m i) {j : ℕ}
    (hj : j ≤ Exponential.batches m) :
    letI := Exponential.law_probability hP hm
    ∀ᵐ ω ∂Exponential.law P m,
      (condExpKernel (Exponential.law P m) (RealBatch.completed P m j) ω).map
        (fun x => radius x.1) =
      Cutoff.law P (posteriorWeight m (fun i => j * Exponential.size (m i))
        (fun i => Exponential.priorSum P i j 0 ω / meanWidth P m i)) := by
  let _ := Exponential.law_probability hP hm
  have h := conditional_of_density (RadialLaw.continuous_radius.measurable.comp measurable_fst)
    (measurable_data P hj) (measurable_marginal P m j) (measurable_posterior P m j)
    (fun _ => posterior_probability hP _ _ _) (joint_completed hP hm hj)
  rw [completed_eq_comap P hj]
  filter_upwards [h] with ω hω
  change _ = Cutoff.law P (weight P m j (data P hj ω)) at hω
  simp only [weight, total_data] at hω
  exact hω

end BlockMax.Bayes
