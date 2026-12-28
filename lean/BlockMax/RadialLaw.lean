-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Definitions

/-! # Exact integration in block radii

Version 0.01. Identify the law on lower rectangles, then restrict it to the body of Section 2.
-/

@[expose] public section
noncomputable section
namespace BlockMax.RadialLaw

open MeasureTheory Set
open scoped ENNReal

variable {k : ℕ} {m : Fin k → ℕ}

/-- The block maximum map is continuous for every choice of block sizes. -/
theorem continuous_radius : Continuous (radius (m := m)) :=
  continuous_pi fun i => (continuous_pi fun j => continuous_apply (⟨i, j⟩ : Coord m)).norm

/-- The product of the one-block radial factors on the nonnegative orthant. -/
def density (m : Fin k → ℕ) (r : Radii k) : ℝ :=
  ∏ i, (2 : ℝ) ^ m i * (m i : ℝ) * r i ^ (m i - 1)

/-- The polynomial density is continuous for all block sizes. -/
theorem continuous_density : Continuous (density m) := by
  unfold density
  fun_prop

/-- Each factor of the density is nonnegative on the closed orthant. -/
theorem density_nonneg {r : Radii k} (hr : 0 ≤ r) : 0 ≤ density m r :=
  Finset.prod_nonneg fun i _ =>
    mul_nonneg (by positivity) (pow_nonneg (hr i) _)

/-- For positive block sizes, each lower rectangle pulls back to a product of cubes. -/
theorem preimage_Iic (hm : ∀ i, 0 < m i) (t : Radii k) :
    radius (m := m) ⁻¹' Iic t = Icc (fun a : Coord m => -t a.1) (fun a => t a.1) := by
  have (i : Fin k) : Nonempty (Fin (m i)) := ⟨⟨0, hm i⟩⟩
  ext x
  simp only [mem_preimage, mem_Iic, Pi.le_def, radius, pi_norm_le_iff_of_nonempty,
    Real.norm_eq_abs, abs_le, mem_Icc, Sigma.forall, forall_and]

/-- For positive block sizes the box volume formula includes negative upper endpoints. -/
theorem volume_preimage_Iic (hm : ∀ i, 0 < m i) (t : Radii k) :
    volume (radius (m := m) ⁻¹' Iic t) = ∏ i, ENNReal.ofReal (2 * t i) ^ m i := by
  rw [preimage_Iic hm t, Real.volume_Icc_pi, Fintype.prod_sigma]
  simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A positive-dimensional block contributes the volume of the cube of radius t. -/
private theorem integral_factor {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in Icc 0 t, (2 : ℝ) ^ d * d * x ^ (d - 1)) = (2 * t) ^ d := by
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    integral_pow, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hd,
    zero_pow hd.ne', sub_zero, mul_pow]
  have hd' : (d : ℝ) ≠ 0 := by positivity
  field_simp

/-- On a nonnegative box and for positive block sizes, the radial integral factors. -/
theorem integral_density_Icc (hm : ∀ i, 0 < m i) {t : Radii k} (ht : 0 ≤ t) :
    (∫ r in Icc 0 t, density m r) = ∏ i, (2 * t i) ^ m i := by
  rw [← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  unfold density
  rw [integral_fintype_prod_eq_prod
    (fun (i : Fin k) (x : ℝ) => (2 : ℝ) ^ m i * m i * x ^ (m i - 1))]
  exact Finset.prod_congr rfl fun i _ => integral_factor (hm i) (ht i)

/-- Lower rectangles determine a measure finite on them, including in dimension zero. -/
private theorem ext_Iic (μ ν : Measure (Radii k)) (hfin : ∀ t, μ (Iic t) < ∞)
    (heq : ∀ t, μ (Iic t) = ν (Iic t)) : μ = ν := by
  let C : Fin k → Set (Set ℝ) := fun _ => range Iic
  have hspan : ∀ i, IsCountablySpanning (C i) := by
    intro i
    refine ⟨fun n => Iic (n : ℝ), fun n => ⟨n, rfl⟩, eq_univ_of_forall fun x => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact mem_iUnion.2 ⟨n, hn.le⟩
  have hgen : ∀ i, MeasurableSpace.generateFrom (C i) = (inferInstance : MeasurableSpace ℝ) :=
    fun _ => (borel_eq_generateFrom_Iic ℝ).symm
  have h : μ.FiniteSpanningSetsIn (Set.pi univ '' Set.pi univ C) := by
    refine ⟨fun n => Iic (fun _ => (n : ℝ)), ?_, fun _ => hfin _, ?_⟩
    · intro n
      exact ⟨fun _ => Iic (n : ℝ), fun _ _ => ⟨n, rfl⟩, pi_univ_Iic _⟩
    · refine eq_univ_of_forall fun x => ?_
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      refine mem_iUnion.2 ⟨n, fun i => ?_⟩
      exact (le_abs_self _).trans ((norm_le_pi_norm x i).trans hn.le)
  refine h.ext (generateFrom_eq_pi hgen hspan).symm (IsPiSystem.pi fun _ => isPiSystem_Iic) ?_
  rintro _ ⟨s, hs, rfl⟩
  have hs' : ∀ i, ∃ a, Iic a = s i := fun i => hs i (mem_univ i)
  choose t ht using hs'
  rw [← funext ht, pi_univ_Iic, heq]

/-- For positive block sizes the full pushforward has the product density on the closed orthant. -/
theorem map_radius (hm : ∀ i, 0 < m i) :
    volume.map (radius (m := m)) =
      (volume.restrict (Ici (0 : Radii k))).withDensity (fun r => ENNReal.ofReal (density m r)) := by
  refine ext_Iic _ _ ?_ ?_
  · intro t
    rw [Measure.map_apply continuous_radius.measurable measurableSet_Iic, preimage_Iic hm]
    exact isCompact_Icc.measure_lt_top
  intro t
  rw [Measure.map_apply continuous_radius.measurable measurableSet_Iic,
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ici_inter_Iic]
  by_cases ht : 0 ≤ t
  · have hnn : 0 ≤ᵐ[volume.restrict (Icc 0 t)] density m :=
      (ae_restrict_mem measurableSet_Icc).mono fun _ hr => density_nonneg hr.1
    rw [← ofReal_integral_eq_lintegral_ofReal
      continuous_density.integrableOn_Icc hnn,
      integral_density_Icc hm ht, volume_preimage_Iic hm,
      ENNReal.ofReal_prod_of_nonneg (fun i _ =>
        pow_nonneg (mul_nonneg (by norm_num) (ht i)) _)]
    exact Finset.prod_congr rfl fun i _ =>
      (ENNReal.ofReal_pow (mul_nonneg (by norm_num) (ht i)) _).symm
  · have hempty : radius (m := m) ⁻¹' Iic t = ∅ :=
      eq_empty_of_forall_notMem fun x hx => ht fun i => (norm_nonneg _).trans (hx i)
    simp [hempty, Icc_eq_empty ht]

/-- For positive block sizes the same formula holds on the strictly positive orthant. -/
theorem map_radius_open (hm : ∀ i, 0 < m i) :
    volume.map (radius (m := m)) =
      (volume.restrict (Set.pi univ fun _ => Ioi (0 : ℝ))).withDensity
        (fun r => ENNReal.ofReal (density m r)) := by
  have h : (Set.pi univ fun _ => Ioi (0 : ℝ)) =ᵐ[volume] Ici (0 : Radii k) :=
    Measure.univ_pi_Ioi_ae_eq_Ici (μ := fun _ => volume) (f := (0 : Radii k))
  rw [Measure.restrict_congr_set h, map_radius hm]

variable {P : Set (Radii k)}

/-- Restriction to a measurable set of allowed radii keeps exactly its nonnegative part. -/
theorem map_radius_restrict_body (hm : ∀ i, 0 < m i) (hP : MeasurableSet P) :
    (volume.restrict (body P m)).map radius =
      (volume.restrict (P ∩ Ici 0)).withDensity (fun r => ENNReal.ofReal (density m r)) := by
  rw [body, ← Measure.restrict_map continuous_radius.measurable hP, map_radius hm,
    restrict_withDensity hP, Measure.restrict_restrict hP]

/-- For admissible P and positive block sizes, the body pushes forward to the density on P. -/
theorem map_radius_body (hm : ∀ i, 0 < m i) (hP : Admissible P) :
    (volume.restrict (body P m)).map radius =
      (volume.restrict P).withDensity (fun r => ENNReal.ofReal (density m r)) := by
  rw [map_radius_restrict_body hm hP.compact.measurableSet,
    inter_eq_self_of_subset_left (show P ⊆ Ici 0 from fun r hr => hP.nonneg r hr)]

/-- The uniform law of the body gives the normalized radial law on admissible P. -/
theorem map_radius_uniform (hm : ∀ i, 0 < m i) (hP : Admissible P) :
    (uniform (body P m)).map radius = (volume (body P m))⁻¹ •
      (volume.restrict P).withDensity (fun r => ENNReal.ofReal (density m r)) := by
  rw [uniform, Measure.map_smul _ continuous_radius.measurable.aemeasurable,
    map_radius_body hm hP]

/-- For positive block sizes and admissible P this covers even infinite nonnegative integrals. -/
theorem lintegral_body (hm : ∀ i, 0 < m i) (hP : Admissible P)
    {f : Radii k → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in body P m, f (radius x)) =
      ∫⁻ r in P, ENNReal.ofReal (density m r) * f r := by
  rw [← lintegral_map hf continuous_radius.measurable, map_radius_body hm hP,
    lintegral_withDensity_eq_lintegral_mul _ continuous_density.measurable.ennreal_ofReal hf]
  rfl

/-- The exact volume for positive block sizes and admissible P. -/
theorem volume_body (hm : ∀ i, 0 < m i) (hP : Admissible P) :
    volume (body P m) = ENNReal.ofReal (∫ r in P, density m r) := by
  have hnn : 0 ≤ᵐ[volume.restrict P] density m :=
    (ae_restrict_mem hP.compact.measurableSet).mono fun r hr => density_nonneg (hP.nonneg r hr)
  rw [ofReal_integral_eq_lintegral_ofReal
    (continuous_density.continuousOn.integrableOn_compact hP.compact) hnn]
  simpa using lintegral_body hm hP (measurable_const (a := (1 : ℝ≥0∞)))

/-- For positive block sizes, integrability on the body is weighted integrability on admissible P. -/
theorem integrableOn_body_iff (hm : ∀ i, 0 < m i) (hP : Admissible P)
    {f : Radii k → ℝ} (hf : Measurable f) :
    IntegrableOn (f ∘ radius) (body P m) ↔ IntegrableOn (fun r => density m r * f r) P := by
  unfold IntegrableOn
  rw [← integrable_map_measure hf.aestronglyMeasurable continuous_radius.measurable.aemeasurable,
    map_radius_body hm hP, integrable_withDensity_iff_integrable_smul'
      continuous_density.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr ((ae_restrict_mem hP.compact.measurableSet).mono fun r hr => ?_)
  simp only [ENNReal.toReal_ofReal (density_nonneg (m := m) (hP.nonneg r hr)), smul_eq_mul]

/-- Real measurable tests of the radii integrate against the density on admissible P. -/
theorem integral_body (hm : ∀ i, 0 < m i) (hP : Admissible P)
    {f : Radii k → ℝ} (hf : Measurable f) :
    (∫ x in body P m, f (radius x)) = ∫ r in P, density m r * f r := by
  rw [← integral_map continuous_radius.measurable.aemeasurable hf.aestronglyMeasurable,
    map_radius_body hm hP, integral_withDensity_eq_integral_toReal_smul
      continuous_density.measurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ =>
        ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((ae_restrict_mem hP.compact.measurableSet).mono fun r hr => ?_)
  simp only [ENNReal.toReal_ofReal (density_nonneg (m := m) (hP.nonneg r hr)), smul_eq_mul]

/-- Real volume equals the integral of the radial density for admissible P. -/
theorem volumeReal_body (hm : ∀ i, 0 < m i) (hP : Admissible P) :
    volume.real (body P m) = ∫ r in P, density m r := by
  simpa using integral_body hm hP (measurable_const (a := (1 : ℝ)))

/-- For admissible P the uniform expectation is the ratio of two radial integrals. -/
theorem integral_uniform (hm : ∀ i, 0 < m i) (hP : Admissible P)
    {f : Radii k → ℝ} (hf : Measurable f) :
    (∫ x, f (radius x) ∂uniform (body P m)) =
      (∫ r in P, density m r * f r) / (∫ r in P, density m r) := by
  rw [uniform, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    integral_body hm hP hf, ← measureReal_def, volumeReal_body hm hP, div_eq_inv_mul]

/-- An interior point of admissible P lifts to a point of the body with an open neighborhood. -/
theorem volume_body_pos (hm : ∀ i, 0 < m i) (hP : Admissible P) :
    0 < volume (body P m) := by
  obtain ⟨r, hr⟩ := hP.interior
  let x : Point m := fun a => r a.1
  have hx : radius x = r := by
    funext i
    have : Nonempty (Fin (m i)) := ⟨⟨0, hm i⟩⟩
    exact (pi_norm_const (ι := Fin (m i)) (r i)).trans
      (Real.norm_eq_abs _ |>.trans (abs_of_nonneg (hP.nonneg r (interior_subset hr) i)))
  refine Measure.measure_pos_of_mem_nhds volume (x := x) ?_
  exact continuous_radius.continuousAt.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp (hx.symm ▸ hr))

/-- For positive block sizes and admissible P the radial density has positive total mass. -/
theorem integral_density_pos (hm : ∀ i, 0 < m i) (hP : Admissible P) :
    0 < ∫ r in P, density m r := by
  have h := volume_body_pos hm hP
  rwa [volume_body hm hP, ENNReal.ofReal_pos] at h

/-- The unnormalized weight of Section 2 omits all factors independent of the radii. -/
def weight (m : Fin k → ℕ) (r : Radii k) : ℝ := ∏ i, r i ^ (m i - 1)

/-- The exact factor relating the geometric density to the Section 2 weight. -/
theorem density_eq (m : Fin k → ℕ) (r : Radii k) :
    density m r = (∏ i, (2 : ℝ) ^ m i * m i) * weight m r :=
  Finset.prod_mul_distrib

/-- Positive block sizes give a strictly positive constant factor. -/
private theorem factor_pos (hm : ∀ i, 0 < m i) :
    0 < ∏ i, (2 : ℝ) ^ m i * m i :=
  Finset.prod_pos fun i _ => mul_pos (by positivity) (Nat.cast_pos.mpr (hm i))

/-- The normalizing integral is positive for positive block sizes and admissible P. -/
theorem integral_weight_pos (hm : ∀ i, 0 < m i) (hP : Admissible P) :
    0 < ∫ r in P, weight m r := by
  have h := integral_density_pos hm hP
  simp_rw [density_eq, integral_const_mul] at h
  exact (mul_pos_iff_of_pos_left (factor_pos hm)).mp h

/-- The uniform radii have the normalized product of powers from Section 2 on admissible P. -/
theorem map_radius_uniform_weight (hm : ∀ i, 0 < m i) (hP : Admissible P) :
    (uniform (body P m)).map radius =
      (volume.restrict P).withDensity
        (fun r => ENNReal.ofReal (weight m r / (∫ s in P, weight m s))) := by
  rw [map_radius_uniform hm hP, volume_body hm hP,
    ← withDensity_smul _ continuous_density.measurable.ennreal_ofReal]
  congr 1
  funext r
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos (integral_density_pos hm hP)]
  simp_rw [density_eq, integral_const_mul, mul_div_mul_left _ _ (factor_pos hm).ne']

/-- For admissible P and positive block sizes the constant cancels from uniform expectations. -/
theorem integral_uniform_weight (hm : ∀ i, 0 < m i) (hP : Admissible P)
    {f : Radii k → ℝ} (hf : Measurable f) :
    (∫ x, f (radius x) ∂uniform (body P m)) =
      (∫ r in P, weight m r * f r) / (∫ r in P, weight m r) := by
  rw [integral_uniform hm hP hf]
  simp_rw [density_eq, mul_assoc, integral_const_mul, mul_div_mul_left _ _ (factor_pos hm).ne']

end BlockMax.RadialLaw
