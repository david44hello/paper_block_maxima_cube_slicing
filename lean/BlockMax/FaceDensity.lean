-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.PrefixLaw
public import BlockMax.PairSlice
public import BlockMax.PairLaw
import all BlockMax.PrefixLaw

/-! # Conditional midpoint densities on distinct signed faces

Version 1.00. Section 4. Keep both radii and both signed labels when sampling
the midpoint, so that the resulting product density can be used in joint tests.
-/

@[expose] public section
noncomputable section
namespace BlockMax.FaceDensity

open MeasureTheory Set Filter
open scoped ENNReal Classical
open PrefixLaw BlockFaces PairLaw
open UniformAverage (U)

variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)}

/-- The two maximizing indices differ in every block, irrespective of sign. -/
def distinct (A : Labels m) : Prop := ∀ i, (A.1 i).1 ≠ (A.2 i).1

/-- Uniform density on the closed interval of positive length `l` centered at `c`. -/
def shifted (c l x : ℝ) : ℝ :=
  (Icc (c - l / 2) (c + l / 2)).indicator (fun _ => l⁻¹) x

/-- Scalar midpoint density for two free inputs or one signed endpoint.
The doubly pinned case is set to zero and excluded by `distinct`. -/
def scalar (a b : Option Bool) (r s x : ℝ) : ℝ :=
  match a, b with
  | none, none => Scalar.f r s x
  | some e, none => shifted ((if e then r else -r) / 2) s x
  | none, some e => shifted ((if e then s else -s) / 2) r x
  | some _, some _ => 0

/-- Product of the scalar densities at fixed signed labels and radii. -/
def dens (A : Labels m) (r s : Radii k) (x : Point m) : ℝ :=
  ∏ t : Coord m, scalar (label A.1 t) (label A.2 t) (r t.1) (s t.1) (x t)

/-- Distinct maximizing indices leave at least one free input at each coordinate. -/
theorem free {A : Labels m} (hA : distinct A) (t : Coord m) :
    label A.1 t = none ∨ label A.2 t = none := by
  by_cases h : t.2 = (A.1 t.1).1
  · right
    simp [label, h, hA t.1]
  · left
    simp [label, h]

/-- The scalar factor is nonnegative at positive radii for every pair of labels. -/
theorem scalar_nonneg (a b : Option Bool) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x : ℝ) :
    0 ≤ scalar a b r s x := by
  cases a <;> cases b
  · exact Scalar.f_nonneg hr hs x
  · exact indicator_nonneg (fun _ _ => inv_nonneg.mpr hr.le) _
  · exact indicator_nonneg (fun _ _ => inv_nonneg.mpr hs.le) _
  · exact le_rfl

/-- For positive radii the joint density is everywhere nonnegative. -/
theorem dens_nonneg (A : Labels m) {r s : Radii k} (hr : ∀ i, 0 < r i)
    (hs : ∀ i, 0 < s i) (x : Point m) : 0 ≤ dens A r s x :=
  Finset.prod_nonneg fun t _ => scalar_nonneg _ _ (hr t.1) (hs t.1) _

/-- A shifted uniform is jointly measurable in its center, length and observation. -/
theorem measurable_shifted :
    Measurable fun p : ℝ × ℝ × ℝ => shifted p.1 p.2.1 p.2.2 := by
  have h : MeasurableSet {p : ℝ × ℝ × ℝ |
      p.2.2 ∈ Icc (p.1 - p.2.1 / 2) (p.1 + p.2.1 / 2)} :=
    (measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))
  simp only [shifted, indicator]
  exact Measurable.ite h (by fun_prop) measurable_const

/-- At fixed labels the scalar density is jointly measurable in radii and observation. -/
theorem measurable_scalar (a b : Option Bool) :
    Measurable fun p : ℝ × ℝ × ℝ => scalar a b p.1 p.2.1 p.2.2 := by
  cases a <;> cases b
  · simp only [scalar, Scalar.f, Scalar.ℓ, Scalar.R, Scalar.H]
    fun_prop
  · rename_i e
    exact measurable_shifted.comp (show Measurable (fun p : ℝ × ℝ × ℝ =>
      ((if e then p.2.1 else -p.2.1) / 2, p.1, p.2.2)) by cases e <;> simp <;> fun_prop)
  · rename_i e
    exact measurable_shifted.comp (show Measurable (fun p : ℝ × ℝ × ℝ =>
      ((if e then p.1 else -p.1) / 2, p.2.1, p.2.2)) by cases e <;> simp <;> fun_prop)
  · exact measurable_const

/-- Measurability for fixed labels, allowing all the radii and point to vary. -/
theorem measurable_dens_joint (A : Labels m) :
    Measurable fun p : Radii k × Radii k × Point m => dens A p.1 p.2.1 p.2.2 := by
  apply Finset.measurable_prod
  intro t _
  exact (measurable_scalar (label A.1 t) (label A.2 t)).comp
    (show Measurable (fun p : Radii k × Radii k × Point m =>
      (p.1 t.1, p.2.1 t.1, p.2.2 t)) by fun_prop)

/-- Joint measurability also holds when the signed indices vary. -/
theorem measurable_dens_all :
    Measurable fun p : Labels m × Radii k × Radii k × Point m =>
      dens p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  measurable_from_prod_countable_right measurable_dens_joint

/-- At any fixed parameters the joint density is measurable. -/
theorem measurable_dens (A : Labels m) (r s : Radii k) : Measurable (dens A r s) := by
  have h := (measurable_dens_joint A).comp
    (show Measurable (fun x : Point m => (r, s, x)) by fun_prop)
  simp only [Function.comp_def] at h
  exact h

private theorem map_affine (c : ℝ) {d : ℝ} (hd : 0 < d) :
    U.map (fun x => c + d * x) =
      (ENNReal.ofReal (2 * d))⁻¹ • volume.restrict (Icc (c - d) (c + d)) := by
  have hp : (fun x => c + d * x) ⁻¹' Icc (c - d) (c + d) = Icc (-1 : ℝ) 1 := by
    ext x
    simp only [mem_preimage, mem_Icc, sub_eq_add_neg, add_le_add_iff_left]
    simpa using and_congr (mul_le_mul_iff_right₀ hd (b := -1) (c := x))
      (mul_le_mul_iff_right₀ hd (b := x) (c := 1))
  have hv : (volume : Measure ℝ).map (fun x => c + d * x) =
      (ENNReal.ofReal d)⁻¹ • volume := by
    change (volume : Measure ℝ).map ((c + ·) ∘ (d * ·)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop),
      Real.map_volume_mul_left hd.ne', abs_of_pos (inv_pos.mpr hd),
      ENNReal.ofReal_inv_of_pos hd, Measure.map_smul _ (by fun_prop), map_add_left_eq_self]
  rw [UniformAverage.U, Measure.map_smul _ (by fun_prop), ← hp,
    ← Measure.restrict_map (by fun_prop) measurableSet_Icc, hv,
    Measure.restrict_smul, smul_smul, ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 * d),
    mul_inv, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos hd,
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- A positive free length gives the shifted uniform law after halving the noise. -/
theorem map_shifted (c : ℝ) {l : ℝ} (hl : 0 < l) :
    U.map (fun x => c + l / 2 * x) =
      volume.withDensity (fun x => ENNReal.ofReal (shifted c l x)) := by
  have he : (fun x => ENNReal.ofReal (shifted c l x)) =
      (Icc (c - l / 2) (c + l / 2)).indicator (fun _ => ENNReal.ofReal l⁻¹) := by
    ext x
    by_cases hx : x ∈ Icc (c - l / 2) (c + l / 2) <;> simp [shifted, hx]
  rw [map_affine c (half_pos hl), he, withDensity_indicator measurableSet_Icc,
    withDensity_const, ENNReal.ofReal_inv_of_pos hl, show 2 * (l / 2) = l by ring]

private theorem map_one_box {r : ℝ} (hr : 0 < r) :
    (uniform (Icc (fun _ : Unit => -r) (fun _ => r))).map (fun z => z ()) =
      U.map (r * ·) := by
  let e := MeasurableEquiv.piUnique (fun _ : Unit => ℝ)
  have he := volume_preserving_piUnique (fun _ : Unit => ℝ)
  have hp : Icc (fun _ : Unit => -r) (fun _ => r) = e ⁻¹' Icc (-r) r := by
    ext z
    simp only [mem_preimage, mem_Icc, Pi.le_def]
    exact ⟨fun h => ⟨h.1 (), h.2 ()⟩, fun h => ⟨fun _ => h.1, fun _ => h.2⟩⟩
  have hv : volume (e ⁻¹' Icc (-r) r) = ENNReal.ofReal (2 * r) := by
    rw [he.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
    congr 1
    ring
  change (uniform _).map e = _
  rw [uniform, hp, hv, Measure.map_smul _ e.measurable.aemeasurable,
    ← Measure.restrict_map e.measurable measurableSet_Icc,
    he.map_eq]
  simpa using (map_affine 0 hr).symm

/-- Positive radii give the scalar trapezoid law for two free coordinates. -/
theorem map_free {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (U.prod U).map (fun z => (r * z.1 + s * z.2) / 2) =
      volume.withDensity (fun x => ENNReal.ofReal (Scalar.f r s x)) := by
  let g := fun p : ℝ × ℝ => (p.1 + p.2) / 2
  have : SFinite (uniform (Icc (fun _ : Unit => -s) (fun _ => s))) := by
    unfold uniform
    infer_instance
  have hg : Measurable g := by unfold g; fun_prop
  change (U.prod U).map (g ∘ Prod.map (r * ·) (s * ·)) = _
  rw [← Measure.map_map hg (by fun_prop), ← Measure.map_prod_map U U (by fun_prop) (by fun_prop),
    ← map_one_box hr, ← map_one_box hs, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map hg (by fun_prop)]
  exact PairSlice.map_midpoint_coord (a := fun _ : Unit => r) (b := fun _ => s)
    (fun _ => hr) (fun _ => hs) ()

private theorem map_first (e : Bool) (r : ℝ) {s : ℝ} (hs : 0 < s) :
    (U.prod U).map (FaceChannel.input (some e) none r s) =
      volume.withDensity (fun x => ENNReal.ofReal (scalar (some e) none r s x)) := by
  let c := (if e then r else -r) / 2
  have he : FaceChannel.input (some e) none r s = (fun x => c + s / 2 * x) ∘ Prod.snd := by
    funext z
    cases e <;> simp [FaceChannel.input, FaceChannel.unit, c] <;> ring
  rw [he, ← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul]
  exact map_shifted c hs

private theorem map_second (e : Bool) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    (U.prod U).map (FaceChannel.input none (some e) r s) =
      volume.withDensity (fun x => ENNReal.ofReal (scalar none (some e) r s x)) := by
  let c := (if e then s else -s) / 2
  have he : FaceChannel.input none (some e) r s = (fun x => c + r / 2 * x) ∘ Prod.fst := by
    funext z
    cases e <;> simp [FaceChannel.input, FaceChannel.unit, c] <;> ring
  rw [he, ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul]
  exact map_shifted c hr

/-- At positive radii, if either input is free then the midpoint has density `scalar`. -/
theorem map_scalar {a b : Option Bool} (hab : a = none ∨ b = none) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    (U.prod U).map (FaceChannel.input a b r s) =
      volume.withDensity (fun x => ENNReal.ofReal (scalar a b r s x)) := by
  cases a <;> cases b
  · exact map_free hr hs
  · exact map_second _ hr s
  · exact map_first _ r hs
  · simp at hab

/-- The scalar density is integrable for positive radii, including the zero case. -/
theorem integrable_scalar (a b : Option Bool) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Integrable (scalar a b r s) := by
  have h (c l : ℝ) : Integrable (shifted c l) := by
    unfold shifted
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const measure_Icc_lt_top.ne)
  cases a <;> cases b
  · exact (Scalar.integrable_trapezoid hr hs).1
  · exact h _ _
  · exact h _ _
  · exact integrable_zero _ _ _

private theorem measurable_input (a b : Option Bool) (r s : ℝ) :
    Measurable (FaceChannel.input a b r s) := by
  have ha := (FaceChannel.smooth_unit a).continuous.measurable
  have hb := (FaceChannel.smooth_unit b).continuous.measurable
  unfold FaceChannel.input
  fun_prop

/-- The scalar law has mass one if both radii are positive and one input is free. -/
theorem scalar_probability {a b : Option Bool} (hab : a = none ∨ b = none)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (scalar a b r s x))) := by
  constructor
  rw [← map_scalar hab hr hs, Measure.map_apply (measurable_input a b r s) MeasurableSet.univ,
    preimage_univ, measure_univ]

/-- For positive radii and at least one free input, the real scalar integral is one. -/
theorem integral_scalar {a b : Option Bool} (hab : a = none ∨ b = none)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∫ x, scalar a b r s x = 1 := by
  have h := (scalar_probability hab hr hs).measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_scalar a b hr hs)
      (ae_of_all _ (scalar_nonneg a b hr hs))] at h
  exact (ENNReal.ofReal_eq_one.mp h)

/-- For positive radii the product is integrable over the full point space. -/
theorem integrable_dens (A : Labels m) {r s : Radii k} (hr : ∀ i, 0 < r i)
    (hs : ∀ i, 0 < s i) : Integrable (dens A r s) := by
  rw [volume_pi]
  exact Integrable.fintype_prod (fun t : Coord m =>
    integrable_scalar (label A.1 t) (label A.2 t) (hr t.1) (hs t.1))

/-- Distinct maximizing indices and positive radii give total real integral one. -/
theorem integral_dens {A : Labels m} (hA : distinct A) {r s : Radii k}
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) :
    ∫ x, dens A r s x = 1 := by
  unfold dens
  rw [volume_pi, integral_fintype_prod_eq_prod (E := fun _ : Coord m => ℝ)
    (fun t => scalar (label A.1 t) (label A.2 t) (r t.1) (s t.1))]
  exact Finset.prod_eq_one fun t _ => integral_scalar (free hA t) (hr t.1) (hs t.1)

/-- The positive-radii product on distinct labels has total extended integral one. -/
theorem lintegral_dens {A : Labels m} (hA : distinct A) {r s : Radii k}
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) :
    ∫⁻ x, ENNReal.ofReal (dens A r s x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_dens A hr hs)
    (ae_of_all _ (dens_nonneg A hr hs)), integral_dens hA hr hs, ENNReal.ofReal_one]

/-- For distinct labels and positive radii, the midpoint density factors as a
product measure, with a separate free or pinned law at every coordinate. -/
theorem withDensity_eq_pi {A : Labels m} (hA : distinct A) {r s : Radii k}
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) :
    (volume.withDensity fun x => ENNReal.ofReal (dens A r s x)) =
      Measure.pi (fun t : Coord m => volume.withDensity fun u =>
        ENNReal.ofReal (scalar (label A.1 t) (label A.2 t) (r t.1) (s t.1) u)) := by
  let f := fun t : Coord m => scalar (label A.1 t) (label A.2 t) (r t.1) (s t.1)
  have hp : ∀ t, IsProbabilityMeasure (volume.withDensity fun u => ENNReal.ofReal (f t u)) :=
    fun t => scalar_probability (free hA t) (hr t.1) (hs t.1)
  change (volume.withDensity fun x : Point m => ENNReal.ofReal (∏ t, f t (x t))) =
    Measure.pi (fun t => volume.withDensity fun u => ENNReal.ofReal (f t u))
  refine (Measure.pi_eq fun S hS => ?_).symm
  have hi : ∀ t, Integrable (f t) (volume.restrict (S t)) :=
    fun t => (integrable_scalar _ _ (hr t.1) (hs t.1)).restrict
  have hn : ∀ t u, 0 ≤ f t u := fun t => scalar_nonneg _ _ (hr t.1) (hs t.1)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), volume_pi, Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
      (ae_of_all _ fun x => Finset.prod_nonneg fun t _ => hn t (x t)),
    integral_fintype_prod_eq_prod (E := fun _ : Coord m => ℝ) f,
    ENNReal.ofReal_prod_of_nonneg (fun t _ => integral_nonneg (hn t))]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [withDensity_apply _ (hS t), ofReal_integral_eq_lintegral_ofReal (hi t)
    (ae_of_all _ (hn t))]

private theorem mid_apply (A : Labels m) (r s : Radii k) (z : Point m × Point m)
    (t : Coord m) :
    mid (sample (r, A.1, z.1), sample (s, A.2, z.2)) t =
      FaceChannel.input (label A.1 t) (label A.2 t) (r t.1) (s t.1) (z.1 t, z.2 t) := by
  simp only [mid, Pi.smul_apply, Pi.add_apply, smul_eq_mul, PrefixLaw.sample_apply,
    FaceChannel.input, div_eq_inv_mul]

/-- For distinct maximizing indices and positive radii, independent face samples
push forward under the midpoint map to the explicit product density. -/
theorem map_mid {A : Labels m} (hA : distinct A) {r s : Radii k}
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) :
    ((noise m).prod (noise m)).map
        (fun z => mid (sample (r, A.1, z.1), sample (s, A.2, z.2))) =
      volume.withDensity (fun x => ENNReal.ofReal (dens A r s x)) := by
  let f := fun t : Coord m => FaceChannel.input (label A.1 t) (label A.2 t) (r t.1) (s t.1)
  let ν := fun t : Coord m => volume.withDensity fun u =>
    ENNReal.ofReal (scalar (label A.1 t) (label A.2 t) (r t.1) (s t.1) u)
  have hp : ∀ t, IsProbabilityMeasure (ν t) :=
    fun t => scalar_probability (free hA t) (hr t.1) (hs t.1)
  have hf : ∀ t, MeasurePreserving (f t) (U.prod U) (ν t) :=
    fun t => ⟨measurable_input _ _ _ _, map_scalar (free hA t) (hr t.1) (hs t.1)⟩
  have hz := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Coord m)
    (fun _ => U) (fun _ => U)).symm
  have H := (measurePreserving_pi _ _ hf).comp hz
  rw [withDensity_eq_pi hA hr hs]
  exact (congrArg (Measure.map · ((noise m).prod (noise m)))
    (funext fun z => funext (mid_apply A r s z))).trans H.map_eq

/-- Evaluate a nonnegative measurable midpoint test at given positive radii
and distinct maximizing indices. -/
theorem lintegral_mid {A : Labels m} (hA : distinct A) {r s : Radii k}
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) {g : Point m → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g (mid (sample (r, A.1, z.1), sample (s, A.2, z.2)))
      ∂(noise m).prod (noise m)) =
    ∫⁻ x, ENNReal.ofReal (dens A r s x) * g x ∂volume := by
  have ht : Measurable (fun z : Point m × Point m =>
      mid (sample (r, A.1, z.1), sample (s, A.2, z.2))) := by unfold mid; fun_prop
  rw [← lintegral_map hg ht, map_mid hA hr hs,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_dens A r s).ennreal_ofReal hg]
  rfl

/-- A positive block size makes a zero radius null, since it forces one
specified coordinate to vanish. No regularity of the body is needed here. -/
theorem radii_pos_ae (P : Set (Radii k)) (hm : ∀ i, 0 < m i) :
    ∀ᵐ r ∂radiiLaw P m, ∀ i, 0 < r i := by
  refine ae_all_iff.mpr fun i => ?_
  unfold radiiLaw
  rw [ae_map_iff continuous_radius.measurable.aemeasurable
    (measurableSet_lt measurable_const (measurable_pi_apply i))]
  let a : Fin (m i) := ⟨0, hm i⟩
  have hne : ∀ᵐ x ∂uniform (body P m), x ⟨i, a⟩ ≠ 0 := by
    apply Measure.ae_smul_measure
    apply ae_restrict_of_ae
    rw [volume_pi]
    exact Measure.ae_eval_ne _ (⟨i, a⟩ : Coord m) 0
  filter_upwards [hne] with x hx
  exact (norm_pos_iff.mpr hx).trans_le (norm_le_pi_norm (fun j : Fin (m i) => x ⟨i, j⟩) a)

private theorem order_inputs {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) (ν : Measure Y) (ρ : Measure Z)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun p : (Y × Y) × X × X × Z × Z =>
      ((p.2.1, p.1.1, p.2.2.2.1), (p.2.2.1, p.1.2, p.2.2.2.2)))
      ((ν.prod ν).prod (μ.prod (μ.prod (ρ.prod ρ))))
      ((μ.prod (ν.prod ρ)).prod (μ.prod (ν.prod ρ))) := by
  have h₁ := (MeasurePreserving.id (ν.prod ν)).prod
    (measurePreserving_prodAssoc μ μ (ρ.prod ρ)).symm
  have h₂ := PrefixLaw.exchange (ν.prod ν) (μ.prod μ) (ρ.prod ρ)
  have h₃ := (MeasurePreserving.id (μ.prod μ)).prod (PrefixLaw.regroup ν ν ρ ρ)
  exact (PrefixLaw.regroup μ μ (ν.prod ρ) (ν.prod ρ)).comp (h₃.comp (h₂.comp h₁))

private abbrev Inputs (m : Fin k → ℕ) :=
  Labels m × Radii k × Radii k × Point m × Point m

private abbrev inputsLaw (P : Set (Radii k)) (m : Fin k → ℕ) :=
  (labelsLaw m).prod ((radiiLaw P m).prod ((radiiLaw P m).prod ((noise m).prod (noise m))))

private def draw (p : Inputs m) : Point m × Point m :=
  (sample (p.2.1, p.1.1, p.2.2.2.1), sample (p.2.2.1, p.1.2, p.2.2.2.2))

/-- The pair sampler has the body law and recovers both given radii almost surely. -/
private theorem draw_spec (hP : Admissible P) (hm : ∀ i, 0 < m i) :
    MeasurePreserving draw (inputsLaw P m) (pairs (body P m)) ∧
      ∀ᵐ p ∂inputsLaw P m, radius (draw p).1 = p.2.1 ∧ radius (draw p).2 = p.2.2.1 := by
  let := radii_probability hP hm
  let := tags_probability hm
  let := noise_probability m
  have hp := order_inputs (radiiLaw P m) (tags m) (noise m)
  have hs : MeasurePreserving sample ((radiiLaw P m).prod ((tags m).prod (noise m)))
      (uniform (body P m)) :=
    ⟨measurable_sample, (uniform_body_eq_map hP hm).symm⟩
  refine ⟨(hs.prod hs).comp hp, ?_⟩
  have hr := ae_radius_sample (uniform (body P m))
  exact hp.quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst.ae hr).and (Measure.quasiMeasurePreserving_snd.ae hr))

private theorem iterate_inputs (hP : Admissible P) (hm : ∀ i, 0 < m i)
    {G : Inputs m → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p, G p ∂inputsLaw P m) =
    ∫⁻ A, ∫⁻ r, ∫⁻ s, ∫⁻ z, G (A, r, s, z) ∂(noise m).prod (noise m)
      ∂radiiLaw P m ∂radiiLaw P m ∂labelsLaw m := by
  let := radii_probability hP hm
  let := noise_probability m
  rw [lintegral_prod _ hG.aemeasurable]
  refine lintegral_congr fun A => ?_
  have hA := hG.comp (measurable_prodMk_left (x := A))
  simp only [Function.comp_def] at hA
  rw [lintegral_prod _ hA.aemeasurable]
  refine lintegral_congr fun r => ?_
  exact lintegral_prod _ (hA.comp (measurable_prodMk_left (x := r))).aemeasurable

/-- On an admissible body with positive block sizes, integrate a measurable test
of both radii and the midpoint by first drawing the two signed labels. -/
theorem lintegral_samples (hP : Admissible P) (hm : ∀ i, 0 < m i)
    {F : Radii k × Radii k × Point m → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ A, ∫⁻ r, ∫⁻ s, ∫⁻ z, F (r, s, mid (sample (r, A.1, z.1), sample (s, A.2, z.2)))
      ∂(noise m).prod (noise m) ∂radiiLaw P m ∂radiiLaw P m ∂labelsLaw m) =
    ∫⁻ z, F (radius z.1, radius z.2, mid z) ∂pairs (body P m) := by
  obtain ⟨hp, hr⟩ := draw_spec hP hm
  have hmid : Measurable (mid (ι := Coord m)) := by unfold mid; fun_prop
  have hrad := (continuous_radius (m := m)).measurable
  have hg : Measurable (fun z : Point m × Point m => F (radius z.1, radius z.2, mid z)) :=
    hF.comp ((hrad.comp measurable_fst).prodMk ((hrad.comp measurable_snd).prodMk hmid))
  have hG : Measurable (fun p : Inputs m => F (p.2.1, p.2.2.1, mid (draw p))) :=
    hF.comp (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
      (hmid.comp hp.measurable)))
  rw [← hp.map_eq, lintegral_map hg hp.measurable]
  refine (iterate_inputs hP hm hG).symm.trans (lintegral_congr_ae ?_)
  filter_upwards [hr] with p h
  simp only [h.1, h.2]

/-- For an admissible body with positive block sizes, restricting the face mixture
to distinct maximizing indices gives a lower bound for any measurable nonnegative
test of the two radii and their midpoint. The restricted label law is unnormalized. -/
theorem lintegral_distinct_le (hP : Admissible P) (hm : ∀ i, 0 < m i)
    {F : Radii k × Radii k × Point m → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ A in {A : Labels m | distinct A}, ∫⁻ r, ∫⁻ s, ∫⁻ x,
      ENNReal.ofReal (dens A r s x) * F (r, s, x) ∂volume
      ∂radiiLaw P m ∂radiiLaw P m ∂labelsLaw m) ≤
    ∫⁻ z, F (radius z.1, radius z.2, mid z) ∂pairs (body P m) := by
  rw [← lintegral_samples hP hm hF]
  have hd : MeasurableSet {A : Labels m | distinct A} := Set.to_countable _ |>.measurableSet
  refine le_trans ?_ (setLIntegral_le_lintegral {A : Labels m | distinct A} _)
  refine le_of_eq (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem hd] with A hA
  refine lintegral_congr_ae ?_
  filter_upwards [radii_pos_ae P hm] with r hr
  refine lintegral_congr_ae ?_
  filter_upwards [radii_pos_ae P hm] with s hs
  exact (lintegral_mid (show distinct A from hA) hr hs
    (hF.comp (show Measurable (fun x : Point m => (r, s, x)) by fun_prop))).symm

private theorem label_avoid {n : ℕ} (hn : 0 < n) (a : Fin n) :
    (BoxFaces.labels n).real {d | a ≠ d.1} = 1 - 1 / (n : ℝ) := by
  let : NeZero n := ⟨hn.ne'⟩
  have he : {d : Fin n × Bool | a ≠ d.1} = ({(a, true), (a, false)} : Set _)ᶜ := by
    ext ⟨b, e⟩
    cases e <;> simp [ne_eq, eq_comm]
  rw [he, probReal_compl_eq_one_sub (Set.to_countable _).measurableSet, measureReal_def,
    BoxFaces.labels, smul_apply, smul_eq_mul, Measure.count_apply_finite _ (Set.toFinite _),
    Set.Finite.toFinset_insert, Set.Finite.toFinset_singleton,
    Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  simp

/-- Given any first tag vector and positive sizes, the second avoids its
maximizing indices independently in each block. -/
theorem tags_real_distinct (hm : ∀ i, 0 < m i) (D : Tags m) :
    (tags m).real {E | distinct (D, E)} = ∏ i, (1 - 1 / (m i : ℝ)) := by
  let : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
  have he : {E : Tags m | distinct (D, E)} =
      univ.pi (fun i => {d : Fin (m i) × Bool | (D i).1 ≠ d.1}) := by
    ext E
    simp only [mem_ofPred_eq, distinct, mem_univ_pi]
  rw [he, measureReal_def, tags, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => label_avoid (hm i) (D i).1

/-- With positive, possibly unequal block sizes the total mass of distinct labels
is the product of the individual avoidance probabilities. -/
theorem labelsLaw_real_distinct (hm : ∀ i, 0 < m i) :
    (labelsLaw m).real {A : Labels m | distinct A} = ∏ i, (1 - 1 / (m i : ℝ)) := by
  let := tags_probability hm
  rw [labelsLaw, PrefixLaw.measureReal_sections (Set.to_countable _).measurableSet]
  calc
    _ = ∫ _D, ∏ i, (1 - 1 / (m i : ℝ)) ∂tags m :=
      integral_congr_ae (ae_of_all _ (tags_real_distinct hm))
    _ = _ := by simp

end BlockMax.FaceDensity
