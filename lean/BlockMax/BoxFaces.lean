-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

/-! # Signed faces of a single cube
Version 1.00. Recover Lebesgue measure from the radius, a signed index and a uniform point.

`volume_restrict_box_eq_map` gives the decomposition and `map_mrad` identifies its radial law.
Each signed maximum defines a closed sector. Slicing it along the selected coordinate gives
a smaller cube, whose volume scales as the radius to the power of the remaining dimension.
The sectors cover the box. Their masses sum to the box volume, so ties cost no extra mass.
-/

@[expose] public section
noncomputable section
namespace BlockMax.BoxFaces

open MeasureTheory Set Filter
open scoped ENNReal

variable {n : ℕ} {T : ℝ}

/-- The closed cube with centre zero and radius `T` in the sup norm. -/
def box (n : ℕ) (T : ℝ) : Set (Fin n → ℝ) := Icc (fun _ => -T) (fun _ => T)

/-- The sup norm of one block. -/
def mrad (x : Fin n → ℝ) : ℝ := ‖x‖

/-- Uniform probability on the unit cube in dimension `n`. -/
def cube (n : ℕ) : Measure (Fin n → ℝ) :=
  ((2 : ℝ≥0∞) ^ n)⁻¹ • volume.restrict (box n 1)

/-- Uniform signed indices in positive dimension. The sign `true` selects the upper face. -/
def labels (n : ℕ) : Measure (Fin n × Bool) :=
  (2 * (n : ℝ≥0∞))⁻¹ • Measure.count

/-- The radial measure of the box, with total mass `(2*T)^n` for positive `n,T`. -/
def radial (n : ℕ) (T : ℝ) : Measure ℝ :=
  (volume.restrict (Icc 0 T)).withDensity
    (fun r => ENNReal.ofReal ((n : ℝ) * 2 ^ n * r ^ (n - 1)))

/-- Set the selected coordinate to its signed endpoint and scale the others by `r`. -/
def face (D : Fin n × Bool) (r : ℝ) (z : Fin n → ℝ) (a : Fin n) : ℝ :=
  if a = D.1 then (if D.2 then r else -r) else r * z a

/-- Sampling map with argument order radius, signed index, unit cube point. -/
def faceMap (p : ℝ × (Fin n × Bool) × (Fin n → ℝ)) : Fin n → ℝ :=
  face p.2.1 p.1 p.2.2

/-- The face parametrization is jointly measurable in all three arguments. -/
@[fun_prop]
theorem measurable_faceMap : Measurable (faceMap (n := n)) := by
  apply measurable_pi_iff.mpr
  intro a
  unfold faceMap face
  refine Measurable.ite (measurableSet_eq_fun measurable_const (by fun_prop)) ?_ (by fun_prop)
  exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
    measurable_fst measurable_fst.neg

/-- The face map is measurable at a fixed signed index and radius. -/
@[fun_prop]
theorem measurable_face (D : Fin n × Bool) (r : ℝ) : Measurable (face D r) :=
  measurable_faceMap.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- The sup radius is measurable in every dimension. -/
@[fun_prop]
theorem measurable_mrad : Measurable (mrad (n := n)) := measurable_id.norm

/-- In nonnegative radius the cube is exactly the closed sup norm ball. -/
theorem mem_box_iff {x : Fin n → ℝ} (hT : 0 ≤ T) :
    x ∈ box n T ↔ mrad x ≤ T := by
  simp only [box, mem_Icc, Pi.le_def, mrad, pi_norm_le_iff_of_nonneg hT,
    Real.norm_eq_abs, abs_le, forall_and]

/-- A unit cube point gives exactly the specified nonnegative face radius. -/
theorem mrad_face (D : Fin n × Bool) {r : ℝ} (hr : 0 ≤ r)
    {z : Fin n → ℝ} (hz : z ∈ box n 1) : mrad (face D r z) = r := by
  have hD : |face D r z D.1| = r := by
    simp only [face, ite_true]
    split <;> simp [abs_of_nonneg hr]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro a
    rw [Real.norm_eq_abs]
    by_cases ha : a = D.1
    · exact ha ▸ hD.le
    rw [face, ite_eq_right ha, abs_mul, abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr (abs_le.mpr ⟨hz.1 a, hz.2 a⟩)
  · simpa only [mrad, Real.norm_eq_abs, hD] using norm_le_pi_norm (face D r z) D.1

/-- The box volume is the product of its side lengths. -/
theorem volume_box (n : ℕ) (T : ℝ) :
    volume (box n T) = ENNReal.ofReal (2 * T) ^ n := by
  rw [box, Real.volume_Icc_pi]
  simp [← two_mul]

/-- The unit cube law is a probability in every dimension. -/
instance cube_probability (n : ℕ) : IsProbabilityMeasure (cube n) := by
  constructor
  rw [cube, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, volume_box]
  norm_num
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

/-- The auxiliary cube point consists of independent uniform coordinates on `[-1,1]`. -/
theorem cube_eq_pi (n : ℕ) :
    cube n = Measure.pi (fun _ : Fin n =>
      (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)) := by
  have : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)) := by
    constructor
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)
  symm
  refine Measure.pi_eq fun s _ => ?_
  rw [cube, box, ← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi, smul_apply, smul_eq_mul,
    Measure.pi_pi]
  simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]

/-- There are two signs per index, so the labels have mass one for positive `n`. -/
instance labels_probability (n : ℕ) [NeZero n] : IsProbabilityMeasure (labels n) := by
  constructor
  rw [labels, smul_apply, smul_eq_mul, Measure.count_apply_finite _ finite_univ]
  simp
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [mul_comm (n : ℝ≥0∞), ENNReal.inv_mul_cancel (by positivity) (by finiteness)]

/-- The radial mass agrees with the box volume when `n > 0` and `T ≥ 0`. -/
theorem radial_univ (hn : 0 < n) (hT : 0 ≤ T) :
    radial n T univ = ENNReal.ofReal (2 * T) ^ n := by
  let f : ℝ → ℝ := fun r => (n : ℝ) * 2 ^ n * r ^ (n - 1)
  have hf : Continuous f := by unfold f; fun_prop
  have hnn : 0 ≤ᵐ[volume.restrict (Icc 0 T)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact mul_nonneg (by positivity) (pow_nonneg hr.1 _)
  rw [radial, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Icc hnn,
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * T)]
  congr 1
  unfold f
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT,
    integral_pow, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn,
    zero_pow hn.ne', sub_zero, mul_pow]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- The input cube is supported on `box n 1`. -/
theorem ae_mem_cube (n : ℕ) : ∀ᵐ z ∂cube n, z ∈ box n 1 :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

/-- The unit cube law assigns zero mass to its boundary. -/
theorem ae_cube_interior (n : ℕ) : ∀ᵐ z ∂cube n, ∀ a, |z a| < 1 := by
  let U : Set (Fin n → ℝ) := Set.pi univ fun _ => Ioo (-1) 1
  have he : U =ᵐ[volume] box n 1 :=
    Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ => volume)
      (f := fun _ => -1) (g := fun _ => 1)
  have hu : MeasurableSet U := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  rw [cube, Measure.restrict_congr_set he.symm]
  exact Measure.ae_smul_measure ((ae_restrict_mem hu).mono fun _ hz a =>
    abs_lt.mpr (hz a (mem_univ _))) _

/-- The radial law gives full mass to the positive radii at most `T`. -/
theorem ae_radial (n : ℕ) (T : ℝ) : ∀ᵐ r ∂radial n T, r ∈ Ioc 0 T := by
  unfold radial
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  exact ae_restrict_mem measurableSet_Ioc

/-- The sampled sup norm equals the input radius almost everywhere. -/
theorem ae_mrad_faceMap (n : ℕ) (T : ℝ) :
    ∀ᵐ p ∂(radial n T).prod ((labels n).prod (cube n)), mrad (faceMap p) = p.1 := by
  have hz : ∀ᵐ p ∂(labels n).prod (cube n), p.2 ∈ box n 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_mem_cube n)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_radial n T),
    Measure.quasiMeasurePreserving_snd.ae hz] with p hp hq
  exact mrad_face _ hp.1.le hq

/-- Almost surely only the sampled index reaches the radius, with the sampled sign. -/
theorem ae_signed_max (n : ℕ) (T : ℝ) :
    ∀ᵐ p ∂(radial n T).prod ((labels n).prod (cube n)),
      0 < p.1 ∧ faceMap p p.2.1.1 = (if p.2.1.2 then p.1 else -p.1) ∧
      ∀ a, a ≠ p.2.1.1 → |faceMap p a| < p.1 := by
  have hz : ∀ᵐ p ∂(labels n).prod (cube n), ∀ a, |p.2 a| < 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_cube_interior n)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_radial n T),
    Measure.quasiMeasurePreserving_snd.ae hz] with p hp hq
  refine ⟨hp.1, by simp [faceMap, face], fun a ha => ?_⟩
  rw [faceMap, face, ite_eq_right ha, abs_mul, abs_of_pos hp.1]
  exact mul_lt_of_lt_one_right hp.1 (hq a)

/-! ## Splitting off the distinguished coordinate -/

private def dropAt (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun j => x (i.succAbove j)

/-- Deleting any one coordinate of a uniform cube point gives a uniform smaller cube. -/
private theorem cube_dropAt (i : Fin (n + 1)) (s : Set (Fin n → ℝ)) :
    cube (n + 1) (dropAt i ⁻¹' s) = cube n s := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove _ _
  have heq : dropAt i ⁻¹' s ∩ box (n + 1) 1 =
      e ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ (s ∩ box n 1)) := by
    ext x
    change dropAt i x ∈ s ∧ x ∈ box (n + 1) 1 ↔
      x i ∈ Icc (-1 : ℝ) 1 ∧ dropAt i x ∈ s ∩ box n 1
    simp only [mem_inter_iff, box, mem_Icc, Pi.le_def, dropAt, i.forall_iff_succAbove]
    tauto
  rw [cube, cube, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.restrict_apply' (show MeasurableSet (box (n + 1) 1) from measurableSet_Icc),
    Measure.restrict_apply' (show MeasurableSet (box n 1) from measurableSet_Icc),
    heq, he.measure_preimage_emb e.measurableEmbedding, Measure.prod_prod, Real.volume_Icc,
    pow_succ, ENNReal.mul_inv (Or.inr (by finiteness)) (Or.inl (by finiteness)), mul_assoc]
  norm_num
  rw [ENNReal.inv_mul_cancel_left (by norm_num) (by finiteness)]

open scoped Pointwise in
/-- Dilation by a positive radius sends the unit cube to the radius-`r` cube. -/
private theorem scale_slice {r : ℝ} (hr : 0 < r) (s : Set (Fin n → ℝ)) :
    volume (s ∩ box n r) =
      ENNReal.ofReal (r ^ n) * volume ((fun z => r • z) ⁻¹' s ∩ box n 1) := by
  have heq : s ∩ box n r = r • ((fun z => r • z) ⁻¹' s ∩ box n 1) := by
    ext x
    rw [mem_smul_set]
    constructor
    · rintro ⟨hx, hx'⟩
      have he : r • (r⁻¹ • x) = x := smul_inv_smul₀ hr.ne' x
      refine ⟨r⁻¹ • x, ⟨show r • (r⁻¹ • x) ∈ s from he.symm ▸ hx, ?_⟩, he⟩
      rw [mem_box_iff zero_le_one, mrad, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hr, inv_mul_le_iff₀ hr, mul_one]
      exact (mem_box_iff hr.le).mp hx'
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      refine ⟨hz, (mem_box_iff hr.le).mpr ?_⟩
      rw [mrad, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le ((mem_box_iff zero_le_one).mp hz')
  rw [heq, Measure.addHaar_smul_of_nonneg volume hr.le, Module.finrank_pi, Fintype.card_fin]

private def signed (b : Bool) (r : ℝ) : ℝ := if b then r else -r

private def insertAt (D : Fin (n + 1) × Bool) (p : ℝ × (Fin n → ℝ)) : Fin (n + 1) → ℝ :=
  Fin.insertNth (α := fun _ => ℝ) D.1 (signed D.2 p.1) p.2

/-- Inserting a possibly reflected coordinate preserves product volume. -/
private theorem insertAt_preserving (D : Fin (n + 1) × Bool) :
    MeasurePreserving (insertAt D) (volume.prod volume) volume := by
  have hm : MeasurePreserving (signed D.2) volume volume := by
    cases D.2
    · exact Measure.measurePreserving_neg _
    · exact MeasurePreserving.id _
  exact (MeasurePreserving.symm _ (volume_preserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => ℝ) D.1)).comp (hm.prod (MeasurePreserving.id _))

/-- Inserting the signed endpoint after deletion is the face map. -/
private theorem insertAt_dropAt (D : Fin (n + 1) × Bool) (r : ℝ) (z : Fin (n + 1) → ℝ) :
    insertAt D (r, r • dropAt D.1 z) = face D r z := by
  funext i
  revert i
  rw [D.1.forall_iff_succAbove]
  constructor
  · simp [insertAt, face, signed]
  · intro j
    simp [insertAt, face, Fin.succAbove_ne, dropAt]

/-! ## Cover by the regions of signed maxima -/

/-- A closed sector includes ties for its maximizing coordinate. -/
private def sector (D : Fin (n + 1) × Bool) (T : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {x | signed D.2 (x D.1) ∈ Icc 0 T ∧ ‖dropAt D.1 x‖ ≤ signed D.2 (x D.1)}

private theorem measurableSet_sector (D : Fin (n + 1) × Bool) (T : ℝ) :
    MeasurableSet (sector D T) := by
  have hb : Measurable (signed D.2) := by
    cases D.2
    · exact measurable_id.neg
    · exact measurable_id
  have hs : Measurable (fun x : Fin (n + 1) → ℝ => signed D.2 (x D.1)) :=
    hb.comp (measurable_pi_apply _)
  have hd : Measurable (dropAt D.1) := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  exact (hs measurableSet_Icc).inter (measurableSet_le hd.norm hs)

/-- Every point has a maximizing index and a compatible sign. -/
private theorem box_subset_sectors (n : ℕ) (T : ℝ) :
    box (n + 1) T ⊆ ⋃ D : Fin (n + 1) × Bool, sector D T := by
  intro x hx
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun i => |x i|) Finset.univ_nonempty
  obtain ⟨b, hb⟩ : ∃ b, signed b (x i) = |x i| := by
    rcases le_total 0 (x i) with h | h
    · exact ⟨true, (abs_of_nonneg h).symm⟩
    · exact ⟨false, (abs_of_nonpos h).symm⟩
  refine mem_iUnion.mpr ⟨(i, b), ?_⟩
  change signed b (x i) ∈ Icc 0 T ∧ ‖dropAt i x‖ ≤ signed b (x i)
  rw [hb]
  refine ⟨⟨abs_nonneg _, abs_le.mpr ⟨hx.1 i, hx.2 i⟩⟩,
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => ?_⟩
  rw [Real.norm_eq_abs]
  exact hi (i.succAbove j) (Finset.mem_univ _)

private theorem insertAt_mem_sector (D : Fin (n + 1) × Bool) (T r : ℝ) (y : Fin n → ℝ) :
    insertAt D (r, y) ∈ sector D T ↔ r ∈ Icc 0 T ∧ y ∈ box n r := by
  have hd : dropAt D.1 (insertAt D (r, y)) = y := by
    funext j
    simp [dropAt, insertAt]
  have hs : signed D.2 (insertAt D (r, y) D.1) = r := by
    simp only [insertAt, Fin.insertNth_apply_same]
    cases D.2 <;> simp [signed]
  rw [sector, mem_ofPred_eq, hd, hs]
  exact and_congr_right fun hr => (mem_box_iff hr.1).symm

/-- Slicing a sector at a fixed radius leaves the smaller box of that radius. -/
private theorem sector_integral (D : Fin (n + 1) × Bool) (T : ℝ)
    {s : Set (Fin (n + 1) → ℝ)} (hs : MeasurableSet s) :
    volume (s ∩ sector D T) =
      ∫⁻ r in Icc 0 T, volume ((fun y => insertAt D (r, y)) ⁻¹' s ∩ box n r) := by
  have h := hs.inter (measurableSet_sector D T)
  have hm := insertAt_preserving D
  rw [← hm.measure_preimage h.nullMeasurableSet, Measure.prod_apply (hm.measurable h),
    ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro r
  by_cases hr : r ∈ Icc 0 T
  · rw [indicator_of_mem hr]
    congr 1
    ext y
    simp only [mem_preimage, mem_inter_iff, insertAt_mem_sector, hr, true_and]
  · rw [indicator_of_notMem hr]
    have hz : Prod.mk r ⁻¹' (insertAt D ⁻¹' (s ∩ sector D T)) = ∅ := by
      ext y
      simp [insertAt_mem_sector, hr]
    rw [hz, measure_empty]

/-- At each positive radius the remaining coordinates are uniform in the smaller box. -/
private theorem slice_eq (D : Fin (n + 1) × Bool) {r : ℝ} (hr : 0 < r)
    (s : Set (Fin (n + 1) → ℝ)) :
    volume ((fun y => insertAt D (r, y)) ⁻¹' s ∩ box n r) =
      2 ^ n * ENNReal.ofReal (r ^ n) * cube (n + 1) (face D r ⁻¹' s) := by
  have heq : face D r ⁻¹' s =
      dropAt D.1 ⁻¹' ((fun z => r • z) ⁻¹' ((fun y => insertAt D (r, y)) ⁻¹' s)) := by
    ext z
    simp only [mem_preimage, insertAt_dropAt]
  rw [scale_slice hr, heq, cube_dropAt, cube, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (show MeasurableSet (box n 1) from measurableSet_Icc),
    mul_comm (2 ^ n : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel_left (by positivity) (by finiteness)]

/-- The factor left after assigning each of the `2*(n+1)` labels its probability. -/
private theorem radial_weight (n : ℕ) (r : ℝ) :
    ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * 2 ^ (n + 1) * r ^ (n + 1 - 1)) *
      (2 * ((n + 1 : ℕ) : ℝ≥0∞))⁻¹ = 2 ^ n * ENNReal.ofReal (r ^ n) := by
  rw [Nat.add_sub_cancel, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, pow_succ]
  calc
    _ = 2 ^ n * ENNReal.ofReal (r ^ n) * (2 * ((n + 1 : ℕ) : ℝ≥0∞)) *
        (2 * ((n + 1 : ℕ) : ℝ≥0∞))⁻¹ := by ring
    _ = _ := ENNReal.mul_inv_cancel_right (by positivity) (by finiteness)

/-- On a measurable test set the sampling law is a sum of integrals over signed faces. -/
private theorem map_apply_sum (T : ℝ) {s : Set (Fin (n + 1) → ℝ)} (hs : MeasurableSet s) :
    ((radial (n + 1) T).prod ((labels (n + 1)).prod (cube (n + 1)))).map faceMap s =
      ∫⁻ r in Icc 0 T, ∑ D : Fin (n + 1) × Bool,
        2 ^ n * ENNReal.ofReal (r ^ n) * cube (n + 1) (face D r ⁻¹' s) := by
  have h := measurable_faceMap hs
  rw [Measure.map_apply measurable_faceMap hs, Measure.prod_apply h, radial,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (measurable_measure_prodMk_left h)]
  apply lintegral_congr
  intro r
  rw [Pi.mul_apply, Measure.prod_apply (measurable_prodMk_left h), labels,
    lintegral_smul_measure, smul_eq_mul, lintegral_count, tsum_fintype, ← mul_assoc, radial_weight,
    Finset.mul_sum]
  rfl

/-- The sampling measure counts each of the closed sectors once. -/
private theorem map_apply_sectors (T : ℝ) {s : Set (Fin (n + 1) → ℝ)} (hs : MeasurableSet s) :
    ((radial (n + 1) T).prod ((labels (n + 1)).prod (cube (n + 1)))).map faceMap s =
      ∑ D : Fin (n + 1) × Bool, volume (s ∩ sector D T) := by
  have hm (D : Fin (n + 1) × Bool) :
      Measurable (fun r => cube (n + 1) (face D r ⁻¹' s)) := by
    have hf : Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) => face D p.1 p.2) :=
      measurable_faceMap.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact measurable_measure_prodMk_left (ν := cube (n + 1)) (hf hs)
  rw [map_apply_sum T hs, lintegral_finsetSum]
  · refine Finset.sum_congr rfl fun D _ => ?_
    rw [sector_integral D T hs]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc, Measure.ae_ne _ 0] with r hr hr0
    exact (slice_eq D (lt_of_le_of_ne hr.1 hr0.symm) s).symm
  · intro D _
    exact Measurable.mul (by fun_prop) (hm D)

/-! ## The measure identity -/

/-- In positive dimension, sampling a signed face at the given radial density yields
Lebesgue measure restricted to the box of any nonnegative radius `T`. -/
theorem volume_restrict_box_eq_map (hn : 0 < n) (hT : 0 ≤ T) :
    volume.restrict (box n T) =
      ((radial n T).prod ((labels n).prod (cube n))).map faceMap := by
  obtain _ | n := n
  · exact (Nat.lt_irrefl _ hn).elim
  have : IsFiniteMeasure (volume.restrict (box (n + 1) T)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  -- The cover gives domination. Equal total mass then removes any overcount at ties.
  refine Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.mpr ?_) ?_
  · intro s hs
    rw [Measure.restrict_apply hs, map_apply_sectors T hs]
    refine le_trans (measure_mono ?_) (measure_iUnion_fintype_le volume
      (fun D : Fin (n + 1) × Bool => s ∩ sector D T))
    rw [← inter_iUnion]
    exact inter_subset_inter_right _ (box_subset_sectors n T)
  · rw [Measure.restrict_apply_univ, volume_box, Measure.map_apply measurable_faceMap
      MeasurableSet.univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod,
      radial_univ hn hT, measure_univ, mul_one]

/-- In positive dimension the radius pushforward on a box with `T ≥ 0` has law `radial n T`. -/
theorem map_mrad (hn : 0 < n) (hT : 0 ≤ T) :
    (volume.restrict (box n T)).map mrad = radial n T := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [volume_restrict_box_eq_map hn hT, Measure.map_map measurable_mrad measurable_faceMap]
  trans ((radial n T).prod ((labels n).prod (cube n))).map Prod.fst
  · exact Measure.map_congr (ae_mrad_faceMap n T)
  · rw [Measure.map_fst_prod, measure_univ, one_smul]

end BlockMax.BoxFaces
