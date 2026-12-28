-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Reference
public import BlockMax.ConditionalCube

/-! # The enclosing box law for the information budget
Version 1.00. Restriction, block independence and the conditional probability of a hit.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace BlockMax.RefLaw

open Reference Exponential RealBatch

variable {k : ℕ} {m : Fin k → ℕ} {a : Radii k} {P : Set (Radii k)}

/-- Positive side lengths give an admissible box, including in dimension zero. -/
private theorem box_admissible (ha : ∀ i, 0 < a i) : Admissible (box a) := by
  refine ⟨isCompact_Icc, convex_Icc _ _, ?_, fun _ hr => hr.1,
    fun _ hr _ hs hsr => ⟨hs, hsr.trans hr.2⟩⟩
  refine ⟨fun i => a i / 2, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact pi_Icc_mem_nhds' (fun i => half_pos (ha i)) (fun i => half_lt_self (ha i))

/-- For admissible radii in a positive box and positive block sizes, the box law
is a probability. Its restriction to a hit is the body law scaled by the volume ratio. -/
theorem ref_restrict_hit (hP : Admissible P) (hm : ∀ j, 0 < m j)
    (ha : ∀ j, 0 < a j) (hsub : P ⊆ box a) :
    IsProbabilityMeasure (ref a m) ∧
    (ref a m).real (hit P m) = volume.real (body P m) / volume.real (body (box a) m) ∧
    0 < (ref a m).real (hit P m) ∧
    (ref a m).restrict (hit P m) = ref a m (hit P m) • law P m := by
  have hB := box_admissible ha
  have hs : body P m ⊆ body (box a) m := preimage_mono hsub
  have hK := (hP.body_closed m).measurableSet
  have hq : ref a m (hit P m) =
      (volume (body (box a) m))⁻¹ * volume (body P m) := by
    change law (box a) m (Prod.fst ⁻¹' body P m) = _
    rw [← Measure.map_apply measurable_fst hK, (fst_preserving (box a) m).map_eq,
      uniform, smul_apply, Measure.restrict_apply hK, inter_eq_self_of_subset_left hs]
    rfl
  have hr : (ref a m).real (hit P m) =
      volume.real (body P m) / volume.real (body (box a) m) := by
    rw [measureReal_def, hq, ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm, div_eq_mul_inv]
    rfl
  refine ⟨law_probability hB hm, hr, hr.symm ▸ ?_, ?_⟩
  · exact div_pos (ENNReal.toReal_pos (hP.volume_pos hm).ne' (hP.body_compact m).measure_lt_top.ne)
      (ENNReal.toReal_pos (hB.volume_pos hm).ne' (hB.body_compact m).measure_lt_top.ne)
  · rw [hq, hit, ← prod_univ]
    let _ := hB.uniform_probability hm
    change ((uniform (body (box a) m)).prod (units (Slot m))).restrict
      (body P m ×ˢ univ) = (_ : ℝ≥0∞) • ((uniform (body P m)).prod (units (Slot m)))
    rw [← Measure.prod_restrict, Measure.restrict_univ, uniform, Measure.restrict_smul,
      Measure.restrict_restrict hK, inter_eq_self_of_subset_left hs, uniform,
      Measure.prod_smul_left, Measure.prod_smul_left, smul_smul, mul_assoc,
      ENNReal.mul_inv_cancel (hP.volume_pos hm).ne' (hP.body_compact m).measure_lt_top.ne,
      mul_one]

open ConditionalCube (Block Rest splitBlock cube assemble)

/-- With positive box radii and block sizes the raw block has uniform cube law,
independently of the other raw coordinates. -/
private theorem raw_split (ha : ∀ j, 0 < a j) (hm : ∀ j, 0 < m j) (i : Fin k) :
    let μ := uniform (body (box a) m)
    let U := fun x : Point m => (splitBlock m i x).1
    μ.map U = uniform (cube (m i) (a i)) ∧ IndepFun U (ConditionalCube.rest i) μ := by
  intro μ U
  let V := ConditionalCube.rest (m := m) i
  let ρ := uniform (cube (m i) (a i))
  have hU : Measurable U := (splitBlock m i).measurable.fst
  have hV : Measurable V := ConditionalCube.measurable_rest m i
  have hB := box_admissible ha
  let _ : IsProbabilityMeasure μ := hB.uniform_probability hm
  have hrect (s : Set (Block m i)) (t : Set (Rest m i))
      (hs : MeasurableSet s) (ht : MeasurableSet t) :
      μ (U ⁻¹' s ∩ V ⁻¹' t) = ρ s * μ (V ⁻¹' t) := by
    have hst := (hU hs).inter (hV ht)
    rw [← lintegral_indicator_one hst, ConditionalCube.lintegral_cube hB i
      (measurable_one.indicator hst), ← setLIntegral_const, ← lintegral_indicator (hV ht)]
    apply lintegral_congr_ae
    filter_upwards [hB.ae_body m] with x hx
    have hb : permitted (box a) i x = a i := CubeGap.width_Icc hx i
    rw [hb]
    by_cases hx' : V x ∈ t
    · rw [indicator_of_mem (show x ∈ V ⁻¹' t from hx')]
      change _ = ρ s
      rw [← lintegral_indicator_one hs]
      apply lintegral_congr
      intro u
      by_cases hu : u ∈ s <;>
        simp [U, V, hu, show ConditionalCube.rest i x ∈ t from hx']
    · rw [indicator_of_notMem (show x ∉ V ⁻¹' t from hx')]
      simp [indicator, V, show ConditionalCube.rest i x ∉ t from hx']
  have hfirst (s : Set (Block m i)) (hs : MeasurableSet s) : μ (U ⁻¹' s) = ρ s := by
    simpa using hrect s univ hs MeasurableSet.univ
  constructor
  · ext s hs
    rw [Measure.map_apply hU hs, hfirst s hs]
  · refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht => ?_
    rw [hfirst s hs]
    exact hrect s t hs ht

/-- Independent pairs on two probability spaces stay independent when paired
coordinatewise on the product space. -/
private theorem indep_prod_map {X Y A B C D : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → A} {g : X → B} {u : Y → C} {v : Y → D}
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u) (hv : Measurable v)
    (hfg : IndepFun f g μ) (huv : IndepFun u v ν) :
    IndepFun (Prod.map f u) (Prod.map g v) (μ.prod ν) := by
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht => ?_
  have hs' := (hf.prodMap hu) hs
  have ht' := (hg.prodMap hv) ht
  let F (a : A) := ν (u ⁻¹' (Prod.mk a ⁻¹' s))
  let G (b : B) := ν (v ⁻¹' (Prod.mk b ⁻¹' t))
  have hF : Measurable F :=
    measurable_measure_prodMk_left (ν := ν) (hs.preimage (measurable_id.prodMap hu))
  have hG : Measurable G :=
    measurable_measure_prodMk_left (ν := ν) (ht.preimage (measurable_id.prodMap hv))
  rw [Measure.prod_apply (hs'.inter ht'), Measure.prod_apply hs', Measure.prod_apply ht']
  refine Eq.trans ?_ (lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (hF.comp hf) (hG.comp hg) (hfg.comp hF hG))
  exact lintegral_congr fun x => huv.measure_inter_preimage_eq_mul _ _
    (hs.preimage measurable_prodMk_left) (ht.preimage measurable_prodMk_left)

/-- Raw coordinates and unit noises outside block `i`. -/
private def outside (m : Fin k → ℕ) (i : Fin k) :
    Experiment m → Rest m i × ({t : Slot m // t.1 ≠ i} → ℝ) :=
  Prod.map (ConditionalCube.rest i) (readCoords Subtype.val)

/-- The complement projection is measurable for the full experiment. -/
private theorem measurable_outside (m : Fin k → ℕ) (i : Fin k) :
    Measurable (outside m i) :=
  (ConditionalCube.measurable_rest m i).prodMap (measurable_readCoords _)

/-- The outside data generate exactly the information of the other blocks. -/
private theorem rest_eq (m : Fin k → ℕ) (i : Fin k) :
    rest m i = MeasurableSpace.comap (outside m i) inferInstance := by
  apply le_antisymm
  · refine iSup_le fun j => iSup_le fun hj => ?_
    have hout : Measurable[MeasurableSpace.comap (outside m i) inferInstance] (outside m i) :=
      Measurable.of_comap_le le_rfl
    refine Measurable.comap_le (f := data (m := m) j) ?_
    let _ : MeasurableSpace (Experiment m) := MeasurableSpace.comap (outside m i) inferInstance
    unfold data
    refine Measurable.prodMk (Measurable.of_eval fun p => ?_) (Measurable.of_eval fun p => ?_)
    · exact (measurable_pi_apply (⟨⟨j, p⟩, hj⟩ : {c : Coord m // c.1 ≠ i})).comp hout.fst
    · exact (measurable_pi_apply (⟨⟨j, p⟩, hj⟩ : {t : Slot m // t.1 ≠ i})).comp hout.snd
  · have hd (j : Fin k) (hj : j ≠ i) : Measurable[rest m i] (data (m := m) j) :=
      Measurable.of_comap_le (le_iSup_of_le j (le_iSup_of_le hj le_rfl))
    apply Measurable.comap_le
    let _ : MeasurableSpace (Experiment m) := rest m i
    unfold outside Prod.map
    refine Measurable.prodMk (Measurable.of_eval fun c => ?_) (Measurable.of_eval fun t => ?_)
    · exact (measurable_pi_apply c.val.2).comp (hd c.val.1 c.property).fst
    · exact (measurable_pi_apply t.val.2).comp (hd t.val.1 t.property).snd

/-- For a positive box and positive block sizes, each block of raw coordinates
and unit noises is independent of the full data in all other blocks. -/
theorem indep_block_rest (ha : ∀ j, 0 < a j) (hm : ∀ j, 0 < m j) (i : Fin k) :
    Indep (block m i) (rest m i) (ref a m) := by
  rw [rest_eq]
  let e : Fin (batches m) × Fin (size (m i)) → Slot m := fun p => ⟨i, p⟩
  let d : {t : Slot m // t.1 ≠ i} → Slot m := Subtype.val
  have hd : Disjoint (range e) (range d) := by
    apply disjoint_left.mpr
    rintro _ ⟨p, rfl⟩ ⟨t, ht⟩
    exact t.property (congrArg Sigma.fst ht)
  let _ := (box_admissible ha).uniform_probability hm
  exact indep_prod_map (μ := uniform (body (box a) m)) (ν := units (Slot m))
    (splitBlock m i).measurable.fst (ConditionalCube.measurable_rest m i)
    (measurable_readCoords e) (measurable_readCoords d)
    (raw_split ha hm i).2 (indep_readCoords hd)

/-- A smaller concentric cube in a positive cube has probability given by
the ratio of radii raised to the dimension. The smaller radius may vanish. -/
private theorem cube_ratio (d : ℕ) {b r : ℝ} (hr : 0 < r) (hb : 0 ≤ b) (hbr : b ≤ r) :
    (uniform (cube d r)).real (cube d b) = (b / r) ^ d := by
  have hv (s : ℝ) (hs : 0 ≤ s) : volume.real (cube d s) = (2 * s) ^ d := by
    rw [measureReal_def, cube, CubeGap.volume_symm, ENNReal.toReal_prod]
    simp [ENNReal.toReal_ofReal hs]
  have hle : (fun _ : Fin d => b) ≤ fun _ => r := fun _ => hbr
  have hs : cube d b ⊆ cube d r := Icc_subset_Icc (neg_le_neg hle) hle
  rw [measureReal_def, uniform, smul_apply, smul_eq_mul,
    Measure.restrict_apply (show MeasurableSet (cube d b) from measurableSet_Icc),
    inter_eq_self_of_subset_left hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    mul_comm, ← div_eq_mul_inv]
  change volume.real (cube d b) / volume.real (cube d r) = _
  rw [hv b hb, hv r hr.le, ← div_pow, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- For positive box radii and block sizes, conditioning on the outside data
integrates a hit over a fresh uniform block, for every admissible body. -/
private theorem cond_hit_fiber (hP : Admissible P) (hm : ∀ j, 0 < m j)
    (ha : ∀ j, 0 < a j) (i : Fin k) :
    (ref a m)⟦hit P m | rest m i⟧ =ᵐ[ref a m] fun x =>
      (uniform (cube (m i) (a i))).real
        (ConditionalCube.fiber (body P m) i (ConditionalCube.rest i x.1)) := by
  let _ : IsProbabilityMeasure (ref a m) := law_probability (box_admissible ha) hm
  let U (x : Experiment m) := (splitBlock m i x.1).1
  let Z := outside m i
  have hU : Measurable U := (splitBlock m i).measurable.fst.comp measurable_fst
  have hZ : Measurable Z := measurable_outside m i
  have hmap : (ref a m).map U = uniform (cube (m i) (a i)) := by
    change (law (box a) m).map ((fun x => (splitBlock m i x).1) ∘ Prod.fst) = _
    rw [← Measure.map_map (splitBlock m i).measurable.fst measurable_fst,
      (fst_preserving (box a) m).map_eq, (raw_split ha hm i).1]
  have hi : IndepFun Z U (ref a m) := by
    have h := (indep_block_rest ha hm i).symm
    rw [rest_eq] at h
    have hd : IndepFun Z (data i) (ref a m) := h
    exact hd.comp measurable_id measurable_fst
  have hd := (indepFun_iff_condDistrib_ae_eq_const hZ.aemeasurable hU.aemeasurable).mp hi
  rw [hmap] at hd
  let D : Set ((Rest m i × ({t : Slot m // t.1 ≠ i} → ℝ)) × Block m i) :=
    (fun z => assemble i z.2 z.1.1) ⁻¹' body P m
  have hK := (hP.body_closed m).measurableSet
  have hD : MeasurableSet D := hK.preimage ((splitBlock m i).symm.measurable.comp
    (measurable_snd.prodMk measurable_fst.fst))
  let F := D.indicator (fun _ => (1 : ℝ))
  have hF : StronglyMeasurable F := stronglyMeasurable_const.indicator hD
  have he : (fun x => F (Z x, U x)) = (hit P m).indicator (fun _ => (1 : ℝ)) := by
    classical
    funext x
    change (if assemble i (splitBlock m i x.1).1 (ConditionalCube.rest i x.1) ∈ body P m
      then (1 : ℝ) else 0) = (if x.1 ∈ body P m then 1 else 0)
    rw [ConditionalCube.assemble_rest]
  have hint : Integrable (fun x => F (Z x, U x)) (ref a m) := by
    rw [he]
    exact (integrable_const _).indicator (hK.preimage measurable_fst)
  have hc := condExp_prod_ae_eq_integral_condDistrib hZ hU.aemeasurable hF hint
  rw [he] at hc
  rw [rest_eq]
  refine hc.trans ?_
  filter_upwards [ae_of_ae_map hZ.aemeasurable hd] with x hx
  rw [hx, Kernel.const_apply]
  exact integral_indicator_one (ConditionalCube.measurableSet_fiber hK i
    (ConditionalCube.rest i x.1))

/-- For admissible radii enclosed by a positive box and positive block sizes,
the conditional hit probability given all other blocks equals the permitted
cube's volume fraction almost surely under the body law. -/
theorem cond_hit_eq (hP : Admissible P) (hm : ∀ j, 0 < m j)
    (ha : ∀ j, 0 < a j) (hsub : P ⊆ box a) (i : Fin k) :
    (ref a m)⟦hit P m | rest m i⟧ =ᵐ[law P m] fun x =>
      (permitted P i x.1 / a i) ^ m i := by
  obtain ⟨_, _, hpos, hr⟩ := ref_restrict_hit hP hm ha hsub
  have hne : ref a m (hit P m) ≠ 0 := by
    intro hz
    simp [measureReal_def, hz] at hpos
  have hac : ae (law P m) ≤ ae (ref a m) := by
    rw [← Measure.ae_ennreal_smul_measure_eq hne (law P m), ← hr]
    exact ae_restrict_le
  have hmem := (fst_preserving P m).quasiMeasurePreserving.ae (hP.ae_body m)
  filter_upwards [hac (cond_hit_fiber hP hm ha i), hmem] with x hx hxmem
  rw [hx, ConditionalCube.fiber_rest_eq_cube hP i hxmem]
  apply cube_ratio _ (ha i) ((radius_nonneg _ i).trans (hP.le_width hxmem i))
  simpa [permitted] using (hsub (hP.width_mem hxmem i)).2 i

end BlockMax.RefLaw
