-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.BoxFaces
public import BlockMax.Body

/-! # Signed faces of a block body
Version 1.00. Disintegrate the uniform law by the block radii as in Section 5.
The signed indices and the auxiliary cube coordinates are independent of the radii.
-/

@[expose] public section
noncomputable section
namespace BlockMax.BlockFaces

open MeasureTheory Set Filter
open scoped ENNReal

variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)}

/-- One signed maximizing index for each block. -/
abbrev Tags (m : Fin k → ℕ) := ∀ i, Fin (m i) × Bool

/-- Independent uniform signed indices for blocks of positive size. -/
def tags (m : Fin k → ℕ) := Measure.pi (fun i => BoxFaces.labels (m i))

/-- Independent coordinates uniform on `[-1,1]`. -/
def noise (m : Fin k → ℕ) :=
  Measure.pi (fun _ : Coord m => (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1))

/-- At each radius pin the tagged coordinate to its signed endpoint and scale the others. -/
def sample (p : Radii k × Tags m × Point m) : Point m :=
  fun t => BoxFaces.face (p.2.1 t.1) (p.1 t.1) (fun j => p.2.2 ⟨t.1,j⟩) t.2

/-- Joint measurability holds for every choice of block sizes. -/
@[fun_prop]
theorem measurable_sample : Measurable (sample (m := m)) := by
  apply measurable_pi_iff.mpr
  rintro ⟨i, j⟩
  let f : Radii k × Tags m × Point m → ℝ × (Fin (m i) × Bool) × (Fin (m i) → ℝ) :=
    fun p => (p.1 i, p.2.1 i, fun a => p.2.2 ⟨i, a⟩)
  have hf : Measurable f := by unfold f; fun_prop
  exact (measurable_pi_apply j).comp (BoxFaces.measurable_faceMap.comp hf)

/-- Positive block sizes give total tag mass one. -/
theorem tags_probability (hm : ∀ i, 0 < m i) : IsProbabilityMeasure (tags m) := by
  let : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
  unfold tags
  infer_instance

private theorem unit_probability :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)) := by
  constructor
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)

/-- The auxiliary law has mass one for arbitrary block sizes. -/
theorem noise_probability (m : Fin k → ℕ) : IsProbabilityMeasure (noise m) := by
  let := unit_probability
  unfold noise
  infer_instance

/-- Flattening the blocks preserves the product of a sigma-finite scalar measure. -/
private theorem uncurry_preserving (m : Fin k → ℕ) (ν : Measure ℝ) [SigmaFinite ν] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun i : Fin k => fun _ : Fin (m i) => ℝ)).symm
      (Measure.pi fun i => Measure.pi fun _ : Fin (m i) => ν)
      (Measure.pi fun _ : Coord m => ν) := by
  refine ⟨(MeasurableEquiv.piCurry _).symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
  rw [MeasurableEquiv.map_apply]
  have he : (MeasurableEquiv.piCurry (fun i : Fin k => fun _ : Fin (m i) => ℝ)).symm ⁻¹'
      (univ.pi s) = univ.pi (fun i => univ.pi fun j => s ⟨i,j⟩) := by
    ext x
    simp only [mem_preimage, mem_univ_pi, Sigma.forall]
    rfl
  rw [he, Measure.pi_pi, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => Measure.pi_pi _ _

/-- Group the scalar noise by blocks to obtain the one-block cube laws. -/
private theorem noise_preserving (m : Fin k → ℕ) :
    MeasurePreserving (MeasurableEquiv.piCurry (fun i : Fin k => fun _ : Fin (m i) => ℝ))
      (noise m) (Measure.pi fun i => BoxFaces.cube (m i)) := by
  let := unit_probability
  simp_rw [BoxFaces.cube_eq_pi]
  exact (uncurry_preserving m ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1))).symm

/-- Pair independent families coordinatewise, allowing both types to depend on the index. -/
private theorem pair_preserving {α β : Fin k → Type}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (α i)) (ν : ∀ i, Measure (β i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (fun p : (∀ i, α i) × (∀ i, β i) => fun i => (p.1 i, p.2 i))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi fun i => (μ i).prod (ν i)) := by
  refine ⟨by fun_prop, (Measure.pi_eq_generateFrom (fun _ => generateFrom_prod)
    (fun _ => isPiSystem_prod)
    (fun i => (μ i).toFiniteSpanningSetsIn.prod (ν i).toFiniteSpanningSetsIn) ?_).symm⟩
  intro s hs
  have hrect (i : Fin k) : ∃ u v, MeasurableSet u ∧ MeasurableSet v ∧ s i = u ×ˢ v := by
    obtain ⟨u, hu, v, hv, huv⟩ := hs i
    exact ⟨u, v, hu, hv, huv.symm⟩
  choose u v hu hv huv using hrect
  rw [funext huv, Measure.map_apply (by fun_prop) (.univ_pi fun i => (hu i).prod (hv i))]
  have he : (fun p : (∀ i, α i) × (∀ i, β i) => fun i => (p.1 i, p.2 i)) ⁻¹'
      (univ.pi fun i => u i ×ˢ v i) = univ.pi u ×ˢ univ.pi v := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod, forall_and]
  rw [he, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  simp only [Measure.prod_prod, Finset.prod_mul_distrib]

/-- Nonnegative input radii are recovered almost surely under any such radial law. -/
theorem ae_radius_sample_of_nonneg {ρ : Measure (Radii k)} (m : Fin k → ℕ)
    (hρ : ∀ᵐ r ∂ρ, 0 ≤ r) :
    ∀ᵐ p ∂ρ.prod ((tags m).prod (noise m)), radius (sample p) = p.1 := by
  have hz : ∀ᵐ z ∂noise m, ∀ i, (fun j => z ⟨i,j⟩) ∈ BoxFaces.box (m i) 1 := by
    refine ae_all_iff.mpr fun i => ?_
    have hi := (measurePreserving_eval (fun i => BoxFaces.cube (m i)) i).comp
      (noise_preserving m)
    exact hi.quasiMeasurePreserving.ae (BoxFaces.ae_mem_cube (m i))
  have haux := Measure.quasiMeasurePreserving_snd (μ := tags m) |>.ae hz
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hρ,
    Measure.quasiMeasurePreserving_snd.ae haux] with p hp hq
  funext i
  exact BoxFaces.mrad_face (p.2.1 i) (hp i) (hq i)

/-- For any point law `μ`, the sampler recovers the radii drawn from `μ.map radius`. -/
theorem ae_radius_sample (μ : Measure (Point m)) :
    ∀ᵐ p ∂(μ.map radius).prod ((tags m).prod (noise m)), radius (sample p) = p.1 := by
  apply ae_radius_sample_of_nonneg
  rw [ae_map_iff continuous_radius.measurable.aemeasurable measurableSet_Ici]
  exact ae_of_all _ radius_nonneg

/-- For positive block sizes and `T ≥ 0`, sampling from the box radii recovers box volume. -/
private theorem box_preserving (hm : ∀ i, 0 < m i) {T : ℝ} (hT : 0 ≤ T) :
    let ν : Measure (Point m) := volume.restrict (Icc (fun _ => -T) (fun _ => T))
    MeasurePreserving sample ((ν.map radius).prod ((tags m).prod (noise m))) ν := by
  intro ν
  let : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
  let : ∀ i, IsFiniteMeasure (BoxFaces.radial (m i) T) := fun i =>
    ⟨by rw [BoxFaces.radial_univ (hm i) hT]; finiteness⟩
  let := tags_probability hm
  let := noise_probability m
  have haux := (pair_preserving (fun i => BoxFaces.labels (m i))
    (fun i => BoxFaces.cube (m i))).comp
    ((MeasurePreserving.id (tags m)).prod (noise_preserving m))
  have hinput := (pair_preserving (fun i => BoxFaces.radial (m i) T)
    (fun i => (BoxFaces.labels (m i)).prod (BoxFaces.cube (m i)))).comp
    ((MeasurePreserving.id (Measure.pi fun i => BoxFaces.radial (m i) T)).prod haux)
  have hfaces := measurePreserving_pi
    (fun i => (BoxFaces.radial (m i) T).prod
      ((BoxFaces.labels (m i)).prod (BoxFaces.cube (m i))))
    (fun i => volume.restrict (BoxFaces.box (m i) T)) (f := fun _ => BoxFaces.faceMap)
    (fun i => ⟨BoxFaces.measurable_faceMap,
      (BoxFaces.volume_restrict_box_eq_map (hm i) hT).symm⟩)
  have hout : MeasurePreserving
      (MeasurableEquiv.piCurry (fun i : Fin k => fun _ : Fin (m i) => ℝ)).symm
      (Measure.pi fun i => volume.restrict (BoxFaces.box (m i) T))
      (volume.restrict (Icc (fun _ => -T) (fun _ => T))) := by
    simp_rw [BoxFaces.box, ← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
    exact uncurry_preserving m (volume.restrict (Icc (-T) T))
  let ρ := Measure.pi fun i => BoxFaces.radial (m i) T
  have hbox : MeasurePreserving sample (ρ.prod ((tags m).prod (noise m))) ν :=
    hout.comp (hfaces.comp hinput)
  -- Identify the product of the one-block radial laws with the actual pushforward.
  have hρ : ∀ᵐ r ∂ρ, 0 ≤ r := by
    change ∀ᵐ r ∂ρ, ∀ i, 0 ≤ r i
    refine ae_all_iff.mpr fun i => ?_
    have hi := Measure.quasiMeasurePreserving_eval (fun i => BoxFaces.radial (m i) T) i
    exact hi.ae ((BoxFaces.ae_radial (m i) T).mono fun _ hr => hr.1.le)
  have hmap : ν.map radius = ρ := by
    rw [← hbox.map_eq, Measure.map_map continuous_radius.measurable measurable_sample]
    exact (Measure.map_congr (ae_radius_sample_of_nonneg m hρ)).trans measurePreserving_fst.map_eq
  rw [hmap]
  exact hbox

/-- A measurable constraint on the radii leaves the tag and noise factors unchanged. -/
private theorem restrict_body_preserving (hP : MeasurableSet P)
    {ν : Measure (Point m)} [SFinite ν] [IsProbabilityMeasure (tags m)]
    (hν : MeasurePreserving sample ((ν.map radius).prod ((tags m).prod (noise m))) ν) :
    MeasurePreserving sample
      (((ν.restrict (body P m)).map radius).prod ((tags m).prod (noise m)))
      (ν.restrict (body P m)) := by
  let := noise_probability m
  have hpre : sample ⁻¹' body P m =ᵐ[(ν.map radius).prod ((tags m).prod (noise m))]
      P ×ˢ univ := by
    rw [prod_univ]
    filter_upwards [ae_radius_sample ν] with p hp
    change radius (sample p) ∈ P ↔ p.1 ∈ P
    rw [hp]
  have hr := hν.restrict_preimage (show MeasurableSet (body P m) from
    continuous_radius.measurable hP)
  rw [Measure.restrict_congr_set hpre, ← Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_map continuous_radius.measurable hP] at hr
  exact hr

/-- On an admissible body with positive block sizes, the normalized volume equals the law
obtained by drawing its radii and then sampling independent signed faces in each block. -/
theorem uniform_body_eq_map (hP : Admissible P) (hm : ∀ i, 0 < m i) :
    let μ : Measure (Point m) := uniform (body P m)
    μ = ((μ.map radius).prod ((tags m).prod (noise m))).map sample := by
  obtain ⟨C, hC⟩ := (hP.body_compact m).exists_bound_of_continuousOn continuous_id.continuousOn
  let T := max C 0
  let B : Set (Point m) := Icc (fun _ => -T) (fun _ => T)
  have hsub : body P m ⊆ B := by
    intro x hx
    have h (t : Coord m) : |x t| ≤ T :=
      (Real.norm_eq_abs _).symm.le.trans
        ((norm_le_pi_norm x t).trans ((hC x hx).trans (le_max_left _ _)))
    exact ⟨fun t => (abs_le.mp (h t)).1, fun t => (abs_le.mp (h t)).2⟩
  let := tags_probability hm
  let := noise_probability m
  have hb := box_preserving hm (show 0 ≤ T from le_max_right _ _)
  have hr := restrict_body_preserving (ν := volume.restrict B) hP.compact.measurableSet hb
  rw [Measure.restrict_restrict_of_subset hsub] at hr
  dsimp only [uniform]
  rw [Measure.map_smul _ continuous_radius.measurable.aemeasurable, Measure.prod_smul_left]
  exact (hr.smul_measure _).map_eq.symm

end BlockMax.BlockFaces
