-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.PrefixDefs
public import BlockMax.FaceChannel
public import BlockMax.FiniteFisher
public import BlockMax.ChannelSlope
public import BlockMax.Channel
public import BlockMax.Width

/-! # Prediction from a prefix of the symbol experiment
Version 1.00. Section 5, conditioning on the two radius vectors and signed face labels.
-/

@[expose] public section
noncomputable section
namespace BlockMax.PrefixLaw

open MeasureTheory Set Filter
open scoped Classical
open Symbols BlockFaces

variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)}

/-- The actual observed prefix, with the alphabet bounds built in. -/
def encode (P : Set (Radii k)) (t : Coord m) (x : Trial m) : Code t :=
  fun u => ⟨symbol P u.val x, Nat.lt_succ_of_le (Channel.symbol_le_scales P u.val x)⟩

private def extend (t : Coord m) (z : Code t) (u : Coord m) : ℕ :=
  if h : precedes u t then (z ⟨u, h⟩).val else 0

private lemma extend_val (t : Coord m) (z : Code t) (u : Seen t) :
    extend t z u.val = (z u).val := by
  unfold extend
  rw [dite_eq_left (show precedes u.val t from u.property)]

/-- Every past-measurable predictor factors pointwise through the finite prefix. -/
theorem factor_past (t : Coord m) (V : Trial m → ℝ) (hV : Measurable[past P t] V) :
    ∃ f : Code t → ℝ, ∀ x, V x = f (encode P t x) := by
  unfold past at hV
  obtain ⟨g, _, hg⟩ := hV.exists_eq_measurable_comp
  refine ⟨fun z => g (extend t z), fun x => ?_⟩
  rw [hg, Function.comp_apply]
  apply congrArg g
  funext u
  by_cases h : precedes u t <;> simp [history, extend, encode, h]

/-- Prefix encoding is jointly measurable in the two samples and channel draws. -/
theorem measurable_encode (P : Set (Radii k)) (t : Coord m) : Measurable (encode P t) := by
  refine measurable_pi_iff.mpr fun u => measurable_to_countable' fun j => ?_
  have he : (fun x => encode P t x u) ⁻¹' {j} = symbol P u.val ⁻¹' {j.val} := by
    ext x
    exact Fin.ext_iff
  rw [he]
  exact Channel.measurable_symbol P u.val (measurableSet_singleton _)

private abbrev draws (m : Fin k → ℕ) : Measure (Point m) :=
  volume.restrict (Icc (0 : Point m) 1)

/-- With fixed samples, a prefix atom has the product of its channel probabilities. -/
theorem measureReal_encode (P : Set (Radii k)) (t : Coord m) (a : Point m × Point m)
    (z : Code t) :
    (volume.restrict (Icc (0 : Point m) 1)).real {v | encode P t (a, v) = z} =
      ∏ u : Seen t, symbolMass (m u.val.1) (z u).val
        ((a.1 u.val + a.2 u.val) / (2 * meanWidth P m u.val.1)) := by
  let e : Seen t ↪ Coord m := Function.Embedding.subtype _
  have he : {v | encode P t (a, v) = z} =
      {v | ∀ u ∈ Finset.univ.map e, symbol P u (a, v) = extend t z u} := by
    ext v
    simp only [mem_ofPred_eq, Finset.forall_mem_map, Finset.mem_univ, forall_true_left]
    constructor
    · intro h u
      simpa only [e, Function.Embedding.subtype_apply, extend_val, encode] using
        congrArg Fin.val (congrFun h u)
    · intro h
      funext u
      apply Fin.ext
      simpa only [e, Function.Embedding.subtype_apply, extend_val, encode] using h u
  rw [he, Channel.measureReal_symbol_finset, Finset.prod_map]
  refine Finset.prod_congr rfl fun u _ => ?_
  simp only [e, Function.Embedding.subtype_apply, extend_val]

private lemma integral_pullback {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {g : X → Y} (hg : MeasurePreserving g μ ν)
    {F : Y → ℝ} (hF : AEStronglyMeasurable F ν) :
    (∫ x, F (g x) ∂μ) = ∫ y, F y ∂ν := by
  rw [← hg.map_eq] at hF ⊢
  exact (integral_map hg.measurable.aemeasurable hF).symm

private lemma measureReal_sections {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A : Set (X × Y)} (hA : MeasurableSet A) :
    (μ.prod ν).real A = ∫ x, ν.real (Prod.mk x ⁻¹' A) ∂μ := by
  have hi : Integrable (A.indicator (1 : X × Y → ℝ)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hA
  rw [← integral_indicator_one hA, integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact integral_indicator_one (hA.preimage (measurable_const.prodMk measurable_id))

open UniformAverage (U)

/-- Pair the two independent cube coordinates and keep just the prefix. -/
private lemma paired_noise (t : Coord m) :
    MeasurePreserving (fun w : Point m × Point m => fun u : Seen t => (w.1 u.val, w.2 u.val))
      ((noise m).prod (noise m)) (Measure.pi fun _ : Seen t => U.prod U) := by
  have h₁ := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Coord m)
    (fun _ => U) (fun _ => U)).symm
  have h₂ := measurePreserving_piEquivPiSubtypeProd (fun _ : Coord m => U.prod U)
    (fun u => precedes u t)
  exact measurePreserving_fst.comp (h₂.comp h₁)

/-- A signed face coordinate is the radius times its free or pinned unit input. -/
private lemma sample_apply (D : Tags m) (r : Radii k) (w : Point m) (u : Coord m) :
    sample (r, D, w) u = r u.1 * FaceChannel.unit (label D u) (w u) := by
  by_cases h : u.2 = (D u.1).1
  · cases b : (D u.1).2 <;> simp [sample, BoxFaces.face, label, h, b, FaceChannel.unit]
  · simp [sample, BoxFaces.face, label, h, FaceChannel.unit]

private def samples (D : Labels m) (r s : Radii k) (w : Point m × Point m) :=
  (sample (r, D.1, w.1), sample (s, D.2, w.2))

private lemma input_eq (P : Set (Radii k)) (D : Labels m) (r s : Radii k)
    (w : Point m × Point m) (u : Coord m) :
    ((samples D r s w).1 u + (samples D r s w).2 u) / (2 * meanWidth P m u.1) =
      FaceChannel.input (label D.1 u) (label D.2 u)
        (r u.1 / meanWidth P m u.1) (s u.1 / meanWidth P m u.1) (w.1 u, w.2 u) := by
  simp only [samples, sample_apply, FaceChannel.input, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Averaging the fixed-sample channel probabilities over both faces gives the joint pmf. -/
private lemma integral_pattern (P : Set (Radii k)) (t : Coord m) (D : Labels m)
    (r s : Radii k) (z : Code t) :
    (∫ w, (draws m).real {v | encode P t (samples D r s w, v) = z}
      ∂(noise m).prod (noise m)) = FiniteFisher.joint (pmf P t D r s) z := by
  let g (u : Seen t) (x : ℝ × ℝ) := symbolMass (m u.val.1) (z u).val
    (FaceChannel.input (label D.1 u.val) (label D.2 u.val)
      (r u.val.1 / meanWidth P m u.val.1) (s u.val.1 / meanWidth P m u.val.1) x)
  have hg (u : Seen t) : Measurable (g u) := by
    apply (Channel.continuous_symbolMass _ _).measurable.comp
    unfold FaceChannel.input
    exact ((measurable_const.mul
      ((FaceChannel.smooth_unit _).continuous.measurable.comp measurable_fst)).add
      (measurable_const.mul
        ((FaceChannel.smooth_unit _).continuous.measurable.comp measurable_snd))).div_const _
  have hprod : Measurable (fun x : Seen t → ℝ × ℝ => ∏ u, g u (x u)) :=
    Finset.measurable_fun_prod _ fun u _ => (hg u).comp (measurable_pi_apply u)
  simp_rw [draws, measureReal_encode, input_eq]
  exact (integral_pullback (paired_noise t) hprod.aestronglyMeasurable).trans
    (integral_fintype_prod_eq_prod (E := fun _ : Seen t => ℝ × ℝ) (μ := fun _ => U.prod U) g)

private abbrev auxLaw (m : Fin k → ℕ) :=
  ((noise m).prod (noise m)).prod (draws m)

private def trial (D : Labels m) (r s : Radii k) (w : Trial m) : Trial m :=
  (samples D r s w.1, w.2)

/-- For fixed radii and labels, average any prefix test over face and channel noise. -/
private theorem integral_given (P : Set (Radii k)) (t : Coord m) (D : Labels m)
    (r s : Radii k) (F : Code t → ℝ) :
    (∫ w, F (encode P t (trial D r s w)) ∂auxLaw m) =
      FiniteFisher.mean (pmf P t D r s) F := by
  let := noise_probability m
  let := Channel.cube_probability m
  let G (w : Trial m) := encode P t (trial D r s w)
  have hG : Measurable G := by
    apply (measurable_encode P t).comp
    unfold trial samples
    fun_prop
  have hi : Integrable F ((auxLaw m).map G) := .of_finite
  change (∫ w, F (G w) ∂auxLaw m) = _
  rw [← integral_map hG.aemeasurable hi.aestronglyMeasurable, integral_fintype hi]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [smul_eq_mul, map_measureReal_apply hG (measurableSet_singleton z)]
  exact congrArg (· * F z) ((measureReal_sections (μ := (noise m).prod (noise m))
    (ν := draws m) (hG (measurableSet_singleton z))).trans (integral_pattern P t D r s z))

section Reordering

variable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace D]
  (μ : Measure A) (ν : Measure B) (ρ : Measure C) (σ : Measure D)
  [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite σ]

private lemma exchange :
    MeasurePreserving (fun p : A × B × C => (p.2.1, p.1, p.2.2))
      (μ.prod (ν.prod ρ)) (ν.prod (μ.prod ρ)) := by
  have hs := (Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod (.id ρ)
  exact (measurePreserving_prodAssoc ν μ ρ).comp
    (hs.comp (measurePreserving_prodAssoc μ ν ρ).symm)

private lemma regroup :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μ.prod ν).prod (ρ.prod σ)) ((μ.prod ρ).prod (ν.prod σ)) := by
  have hs := (MeasurePreserving.id μ).prod (exchange ν ρ σ)
  exact (measurePreserving_prodAssoc μ ρ (ν.prod σ)).symm.comp
    (hs.comp (measurePreserving_prodAssoc μ ν (ρ.prod σ)))

/-- Group two independent triples by sample, leaving the last draw untouched. -/
private lemma pair_inputs :
    MeasurePreserving (fun p : A × (B × B) × A × (C × C) × D =>
      (((p.1, p.2.1.1, p.2.2.2.1.1), (p.2.2.1, p.2.1.2, p.2.2.2.1.2)), p.2.2.2.2))
      (μ.prod ((ν.prod ν).prod (μ.prod ((ρ.prod ρ).prod σ))))
      (((μ.prod (ν.prod ρ)).prod (μ.prod (ν.prod ρ))).prod σ) := by
  have h₁ := (MeasurePreserving.id μ).prod (exchange (ν.prod ν) μ ((ρ.prod ρ).prod σ))
  have h₂ := (measurePreserving_prodAssoc μ μ ((ν.prod ν).prod ((ρ.prod ρ).prod σ))).symm
  have h₃ := (MeasurePreserving.id (μ.prod μ)).prod
    (measurePreserving_prodAssoc (ν.prod ν) (ρ.prod ρ) σ).symm
  have h₄ := (measurePreserving_prodAssoc (μ.prod μ) ((ν.prod ν).prod (ρ.prod ρ)) σ).symm
  have h₅ := (regroup μ μ (ν.prod ρ) (ν.prod ρ)).comp
    ((MeasurePreserving.id (μ.prod μ)).prod (regroup ν ν ρ ρ))
  exact (h₅.prod (.id σ)).comp (h₄.comp (h₃.comp (h₂.comp h₁)))

end Reordering

private abbrev Experiment (m : Fin k → ℕ) := Radii k × Labels m × Radii k × Trial m

private abbrev law (P : Set (Radii k)) (m : Fin k → ℕ) : Measure (Experiment m) :=
  (radiiLaw P m).prod ((labelsLaw m).prod ((radiiLaw P m).prod (auxLaw m)))

private def run (p : Experiment m) : Trial m := trial p.2.1 p.1 p.2.2.1 p.2.2.2

/-- Admissibility gives a probability law for the radii when all block sizes are positive. -/
theorem radii_probability (hP : Admissible P) (hm : ∀ i, 0 < m i) :
    IsProbabilityMeasure (radiiLaw P m) := by
  let := hP.uniform_probability hm
  unfold radiiLaw
  infer_instance

/-- Positive block sizes give a probability law for both label vectors. -/
theorem labels_probability (hm : ∀ i, 0 < m i) : IsProbabilityMeasure (labelsLaw m) := by
  let := tags_probability hm
  unfold labelsLaw
  infer_instance

/-- On an admissible body with positive block sizes, the sampler gives the trial law
and recovers both drawn radius vectors almost surely. -/
private theorem sampler (hP : Admissible P) (hm : ∀ i, 0 < m i) :
    MeasurePreserving run (law P m) (base P m) ∧
      ∀ᵐ p ∂law P m, radius (run p).1.1 = p.1 ∧ radius (run p).1.2 = p.2.2.1 := by
  let := radii_probability hP hm
  let := tags_probability hm
  let := noise_probability m
  let := Channel.cube_probability m
  have hp := pair_inputs (radiiLaw P m) (tags m) (noise m) (draws m)
  have hs : MeasurePreserving sample ((radiiLaw P m).prod ((tags m).prod (noise m)))
      (uniform (body P m)) :=
    ⟨measurable_sample, (uniform_body_eq_map hP hm).symm⟩
  refine ⟨((hs.prod hs).prod (.id (draws m))).comp hp, ?_⟩
  have hr := ae_radius_sample (uniform (body P m))
  exact hp.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae
    ((Measure.quasiMeasurePreserving_fst.ae hr).and (Measure.quasiMeasurePreserving_snd.ae hr)))

/-- For positive block sizes on an admissible body the squared error of a bounded
past-measurable predictor is integrable under the actual trial law. -/
theorem integrable_error (hP : Admissible P) (hm : ∀ i, 0 < m i) (t : Coord m)
    (V : Trial m → ℝ) (hV : Measurable[past P t] V) (hB : ∃ B, ∀ x, |V x| ≤ B) :
    Integrable (fun x => (sumSignal P t.1 x - V x)^2) (base P m) := by
  let μ := uniform (body P m)
  let := hP.uniform_probability hm
  let := Channel.cube_probability m
  let := Channel.base_probability hP hm
  have hp : MeasurePreserving Prod.fst (base P m) (μ.prod μ) := measurePreserving_fst
  have h₁ : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd (μ.prod μ) μ := measurePreserving_snd
  have hw : MemLp (fun x => permitted P t.1 x / meanWidth P m t.1) 2 μ := by
    simpa only [div_eq_mul_inv] using
      (hP.permitted_memLp hm t.1).mul_const (meanWidth P m t.1)⁻¹
  have hs : MemLp (sumSignal P t.1) 2 (base P m) :=
    ((hw.comp_measurePreserving (h₁.comp hp)).add
      (hw.comp_measurePreserving (h₂.comp hp))).sub (memLp_const (2 : ℝ))
  obtain ⟨B, hB⟩ := hB
  have hv : MemLp V 2 (base P m) :=
    MemLp.of_bound (hV.mono (Channel.past_le P t) le_rfl).aestronglyMeasurable B
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hB x)
  exact (hs.sub hv).integrable_sq

/-- Apply Fubini to the integrable sampled error, keeping the labels between the radii. -/
private theorem iterated (hP : Admissible P) (hm : ∀ i, 0 < m i)
    {F : Experiment m → ℝ} (hF : Integrable F (law P m)) :
    (∫ p, F p ∂law P m) =
      ∫ r, ∫ D, ∫ s, ∫ w, F (r, D, s, w) ∂auxLaw m
        ∂radiiLaw P m ∂labelsLaw m ∂radiiLaw P m := by
  let := radii_probability hP hm
  let := labels_probability hm
  let := noise_probability m
  let := Channel.cube_probability m
  rw [integral_prod _ hF]
  apply integral_congr_ae
  filter_upwards [hF.prod_right_ae] with r hr
  rw [integral_prod _ hr]
  apply integral_congr_ae
  filter_upwards [hr.prod_right_ae] with D hD
  exact integral_prod _ hD

/-- On an admissible body with positive block sizes, every bounded past-measurable
predictor has exactly the mean squared loss of a finite prefix test, averaged over
the two radius vectors and their independent signed labels. -/
theorem disintegrate (hP : Admissible P) (hm : ∀ i, 0 < m i) (t : Coord m)
    (V : Trial m → ℝ) (hV : Measurable[past P t] V) (hB : ∃ B, ∀ x, |V x| ≤ B) :
    ∃ f : Code t → ℝ, (∫ x, (sumSignal P t.1 x - V x)^2 ∂base P m) =
      ∫ r, ∫ D, ∫ s, loss P t f D r s ∂radiiLaw P m ∂labelsLaw m ∂radiiLaw P m := by
  obtain ⟨f, hf⟩ := factor_past t V hV
  refine ⟨f, ?_⟩
  obtain ⟨hrun, hr⟩ := sampler hP hm
  have hi := integrable_error hP hm t V hV hB
  let F (p : Experiment m) := (f (encode P t (run p)) - signal P m t.1 p.1 p.2.2.1)^2
  have he : (fun p => (sumSignal P t.1 (run p) - V (run p))^2) =ᵐ[law P m] F := by
    filter_upwards [hr] with p hp
    simp only [F, sumSignal, first, secondWidth, permitted, signal, hf, hp.1, hp.2]
    exact sub_sq_comm _ _
  have hF : Integrable F (law P m) := (hrun.integrable_comp_of_integrable hi).congr he
  rw [← integral_pullback hrun hi.aestronglyMeasurable, integral_congr_ae he, iterated hP hm hF]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  refine integral_congr_ae (ae_of_all _ fun D => ?_)
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  exact integral_given P t D r s (fun z => (f z - signal P m t.1 r s)^2)

end BlockMax.PrefixLaw
