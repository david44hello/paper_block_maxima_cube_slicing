-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.MidReference
public import BlockMax.ConditionalCube

/-! # A product reference law for midpoint observations
Version 1.00. The hit event restores the two uniform samples and leaves the auxiliary law unchanged.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace BlockMax.MidBoxLaw

open MidReference PairLaw Symbols

variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)} {R : ℝ}

/-- For positive radius the box has the product of its side lengths as volume. -/
theorem volume_real_envelope (m : Fin k → ℕ) (hR : 0 < R) :
    volume.real (envelope m R) = (2 * R) ^ Fintype.card (Coord m) := by
  change volume.real (Icc (-(fun _ : Coord m => R)) (fun _ => R)) = _
  rw [CubeGap.volume_real_symm (fun _ => hR), Finset.prod_const, Finset.card_univ]

/-- A positive radius gives a probability law on the enclosing box. -/
private theorem envelope_probability (m : Fin k → ℕ) (hR : 0 < R) :
    IsProbabilityMeasure (uniform (envelope m R)) := by
  have hp : 0 < volume.real (envelope m R) := by rw [volume_real_envelope m hR]; positivity
  exact MidpointLaw.uniform_probability (ENNReal.toReal_pos_iff.mp hp).1
    (ENNReal.toReal_pos_iff.mp hp).2

/-- Lebesgue measure of the unit cube is one in every finite dimension. -/
theorem aux_probability (m : Fin k → ℕ) : IsProbabilityMeasure (aux m) := by
  constructor
  simp [aux, Real.volume_Icc_pi]

/-- At positive radius the transformed pair has total mass one. -/
private theorem pair_probability (m : Fin k → ℕ) (hR : 0 < R) :
    IsProbabilityMeasure ((pairs (envelope m R)).map PairLaw.join) := by
  let _ := envelope_probability m hR
  exact (Measure.isProbabilityMeasure_map_iff meas_join.aemeasurable).mpr
    (by unfold pairs; infer_instance)

/-- The joint reference law is a probability for each positive radius. -/
theorem ref_probability (m : Fin k → ℕ) (hR : 0 < R) : IsProbabilityMeasure (ref m R) := by
  let _ := aux_probability m
  let _ := pair_probability m hR
  unfold ref
  infer_instance

/-- An allowed radius bounds both preimages of a pair in the body. -/
private theorem preimage_subset (hr : allowed P R) :
    PairLaw.join ⁻¹' (body P m ×ˢ body P m) ⊆ envelope m R ×ˢ envelope m R := by
  have bound {x : Point m} (hx : x ∈ body P m) (t : Coord m) :
      -R ≤ x t ∧ x t ≤ R := by
    refine abs_le.mp ?_
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (fun a => x ⟨t.1, a⟩) t.2).trans (hr (radius x) hx t.1)
  rintro ⟨s,t⟩ ⟨hs,ht⟩
  have both (i : Coord m) : (-R ≤ s i ∧ s i ≤ R) ∧ (-R ≤ t i ∧ t i ≤ R) := by
    have hp := bound (x := s + t) hs i
    have hn := bound (x := s - t) ht i
    simp only [Pi.add_apply, Pi.sub_apply] at hp hn
    constructor <;> constructor <;> linarith
  exact ⟨⟨fun i => (both i).1.1, fun i => (both i).1.2⟩,
    ⟨fun i => (both i).2.1, fun i => (both i).2.2⟩⟩

/-- The midpoint change of variables scales ambient product volume by the inverse Jacobian. -/
private theorem map_join_volume (ι : Type) [Fintype ι] :
    (volume.prod volume).map (PairLaw.join (ι := ι)) =
      (ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι))⁻¹ • volume.prod volume := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf meas_join, lintegral_smul_measure,
    MidpointLaw.lintegral_midpoint_change hf, smul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]
  exact lintegral_prod (fun p => f (PairLaw.join p)) (hf.comp meas_join).aemeasurable

/-- Two independent uniform samples have one normalization factor for each copy. -/
private theorem pairs_eq (K : Set (Point m)) :
    pairs K = (volume K)⁻¹ ^ 2 • (volume.prod volume).restrict (K ×ˢ K) := by
  rw [pairs, uniform, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_restrict, smul_smul, sq]

/-- For an admissible body with positive block sizes in the allowed box, restriction
of the transformed pair gives a constant multiple of its uniform product law. -/
private theorem restrict_pair (hP : Admissible P) (hm : ∀ i, 0 < m i) (hr : allowed P R) :
    ((pairs (envelope m R)).map PairLaw.join).restrict (body P m ×ˢ body P m) =
      ((volume (envelope m R))⁻¹ ^ 2 *
        (ENNReal.ofReal ((2 : ℝ) ^ Fintype.card (Coord m)))⁻¹ *
        (volume (body P m)) ^ 2) • pairs (body P m) := by
  have hK := (hP.body_closed m).measurableSet
  have hKK := hK.prod hK
  rw [pairs_eq, Measure.map_smul _ meas_join.aemeasurable, Measure.restrict_smul,
    Measure.restrict_map meas_join hKK, Measure.restrict_restrict (meas_join hKK),
    inter_eq_self_of_subset_left (preimage_subset hr), ← Measure.restrict_map meas_join hKK,
    map_join_volume, Measure.restrict_smul, smul_smul, pairs_eq, smul_smul,
    mul_assoc _ ((volume (body P m)) ^ 2), ← mul_pow,
    ENNReal.mul_inv_cancel (hP.volume_pos hm).ne' (hP.body_compact m).measure_lt_top.ne,
    one_pow, mul_one]

/-- With admissible radii, positive block sizes and an allowed positive box,
conditioning on a hit gives the body law. The hit mass includes the midpoint Jacobian. -/
theorem ref_restrict_hit (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (hR : 0 < R) (hr : allowed P R) :
    Budget.Conditioning (ref m R) (base P m) (hit P m) ∧
    (ref m R).real (hit P m) = (volume.real (body P m)) ^ 2 /
      (2 ^ Fintype.card (Coord m) * (2 * R) ^ (2 * Fintype.card (Coord m))) := by
  let _ := aux_probability m
  let _ := pair_probability m hR
  let _ := hP.uniform_probability hm
  have hb : IsProbabilityMeasure (base P m) := by
    change IsProbabilityMeasure ((pairs (body P m)).prod (aux m))
    unfold pairs
    infer_instance
  let c := (volume (envelope m R))⁻¹ ^ 2 *
    (ENNReal.ofReal ((2 : ℝ) ^ Fintype.card (Coord m)))⁻¹ * (volume (body P m)) ^ 2
  have he : hit P m = (body P m ×ˢ body P m) ×ˢ univ := by
    ext x
    simp [hit]
  have hd : (ref m R).restrict (hit P m) = c • base P m := by
    rw [he, ref, ← Measure.prod_restrict, Measure.restrict_univ, restrict_pair hP hm hr,
      Measure.prod_smul_left]
    rfl
  have hc : ref m R (hit P m) = c := by
    rw [← Measure.restrict_apply_univ, hd, smul_apply, measure_univ, smul_eq_mul, mul_one]
  have hmass : (ref m R).real (hit P m) = (volume.real (body P m)) ^ 2 /
      (2 ^ Fintype.card (Coord m) * (2 * R) ^ (2 * Fintype.card (Coord m))) := by
    rw [measureReal_def, hc]
    simp only [c, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 ^ Fintype.card (Coord m)),
      ← measureReal_def, volume_real_envelope m hR]
    rw [mul_comm 2 (Fintype.card (Coord m)), pow_mul, div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  have hK := (hP.body_closed m).measurableSet
  refine ⟨⟨hK.prod hK |>.preimage measurable_fst, ?_, hc.symm ▸ hd⟩, hmass⟩
  apply (ENNReal.toReal_pos_iff.mp _).1
  rw [← measureReal_def, hmass]
  have := MidpointLaw.volumeReal_pos (hP.body_compact m) (hP.volume_pos hm)
  positivity

/-- A positive interval gives independent coordinates under the uniform law of its power. -/
private theorem indep_cube {ι : Type} [Fintype ι] {a b : ℝ} (hab : a < b) :
    iIndepFun (fun i : ι => (Function.eval i : (ι → ℝ) → ℝ))
      (uniform (Icc (fun _ => a) (fun _ => b))) := by
  let ρ : Measure ℝ := (volume (Icc a b))⁻¹ • volume.restrict (Icc a b)
  have hρ : IsProbabilityMeasure ρ := by
    constructor
    unfold ρ
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      Real.volume_Icc, ENNReal.inv_mul_cancel (by have := sub_pos.mpr hab; positivity)
        ENNReal.ofReal_ne_top]
  have he : uniform (Icc (fun _ : ι => a) (fun _ => b)) = Measure.pi (fun _ => ρ) := by
    symm
    refine Measure.pi_eq fun s _ => ?_
    rw [uniform, ← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi, smul_apply, smul_eq_mul,
      Measure.pi_pi, Measure.pi_pi]
    simp only [ρ, smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      ENNReal.inv_pow]
  rw [he]
  exact iIndepFun_pi (μ := fun _ : ι => ρ) (X := fun _ => id) (fun _ => aemeasurable_id)

/-- Independent families on two probability spaces remain independent when
paired coordinatewise on the product. -/
private theorem indep_product {ι X Y A B : Type} [Fintype ι] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ι → X → A} {g : ι → Y → B}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hi : iIndepFun f μ) (hj : iIndepFun g ν) :
    iIndepFun (fun i => Prod.map (f i) (g i)) (μ.prod ν) := by
  refine (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((hf i).prodMap (hg i)).aemeasurable)).mpr ?_
  let e := MeasurableEquiv.arrowProdEquivProdArrow A B ι
  have hF : Measurable (fun x i => f i x) := Measurable.of_eval hf
  have hG : Measurable (fun y i => g i y) := Measurable.of_eval hg
  change (μ.prod ν).map (e.symm ∘ Prod.map (fun x i => f i x) (fun y i => g i y)) = _
  rw [← Measure.map_map e.symm.measurable (hF.prodMap hG), ← Measure.map_prod_map μ ν hF hG,
    hi.map_fun_eq_pi_map (fun i => (hf i).aemeasurable),
    hj.map_fun_eq_pi_map (fun i => (hg i).aemeasurable)]
  simp_rw [← Measure.map_prod_map μ ν (hf _) (hg _)]
  exact (measurePreserving_arrowProdEquivProdArrow A B ι
    (fun i => μ.map (f i)) (fun i => ν.map (g i))).symm e |>.map_eq

/-- For a positive radius all coordinate triples of the reference experiment are independent. -/
theorem indep_data (m : Fin k → ℕ) (hR : 0 < R) :
    iIndepFun (data (m := m)) (ref m R) := by
  let μ := uniform (envelope m R)
  let _ : IsProbabilityMeasure μ := envelope_probability m hR
  let _ := aux_probability m
  let d (i : Coord m) : Point m → ℝ := Function.eval i
  have hd (i : Coord m) : Measurable (d i) := measurable_pi_apply i
  have hμ : iIndepFun d μ := indep_cube (neg_lt_self hR)
  have hu : iIndepFun d (aux m) := by
    have he : aux m = uniform (Icc (fun _ : Coord m => (0 : ℝ)) (fun _ => 1)) := by
      simp [aux, uniform, Real.volume_Icc_pi]
      rfl
    rw [he]
    exact indep_cube zero_lt_one
  have hp := indep_product hd hd hμ hμ
  have hraw := indep_product (fun i => (hd i).prodMap (hd i)) hd hp hu
  let J : Trial m → Trial m := Prod.map PairLaw.join id
  have hJ : Measurable J := meas_join.prodMap measurable_id
  have he : ref m R = ((μ.prod μ).prod (aux m)).map J := by
    rw [show J = Prod.map PairLaw.join id from rfl,
      ← Measure.map_prod_map _ _ meas_join measurable_id, Measure.map_id]
    rfl
  have hcomp : iIndepFun (fun i => data i ∘ J) ((μ.prod μ).prod (aux m)) :=
    hraw.comp (fun _ z => ((z.1.1 + z.1.2, z.1.1 - z.1.2), z.2)) (by intros; fun_prop)
  have hdata (i : Coord m) : Measurable (data i) := by unfold data; fun_prop
  let _ := ref_probability m hR
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hdata i).aemeasurable)).mpr ?_
  rw [he, Measure.map_map (Measurable.of_eval hdata) hJ]
  simp_rw [Measure.map_map (hdata _) hJ]
  exact hcomp.map_fun_eq_pi_map (fun i => ((hdata i).comp hJ).aemeasurable)

/-- For a positive radius each triple is independent of all remaining triples jointly. -/
theorem indep_block_rest (hR : 0 < R) (t : Coord m) :
    Indep (block t) (rest t) (ref m R) := by
  have hle (i : Coord m) : block i ≤ (inferInstance : MeasurableSpace (Trial m)) :=
    Measurable.comap_le (f := data i) (by unfold data; fun_prop)
  have hi : iIndep (block (m := m)) (ref m R) := indep_data m hR
  have hd : Disjoint ({t} : Set (Coord m)) {i | i ≠ t} := by simp
  have h := indep_iSup_of_disjoint hle hi hd
  rw [iSup_singleton] at h
  exact h

/-- If a product draw reveals its first component through a measurable observation,
Fubini gives the conditional probability of a measurable event by integrating the second. -/
private theorem cond_draw {X Y Ω : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Ω] {ν : Measure X} {ρ : Measure Y} {μ : Measure Ω}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    {draw : X × Y → Ω} {obs : Ω → X} {A : Set Ω}
    (hd : MeasurePreserving draw (ν.prod ρ) μ) (ho : Measurable obs)
    (hobs : ∀ p, obs (draw p) = p.1) (hA : MeasurableSet A) :
    μ⟦A | MeasurableSpace.comap obs inferInstance⟧ =ᵐ[μ]
      fun w => ρ.real (Prod.mk (obs w) ⁻¹' (draw ⁻¹' A)) := by
  let F (x : X) := ρ.real (Prod.mk x ⁻¹' (draw ⁻¹' A))
  have hF : Measurable F :=
    (measurable_measure_prodMk_left (ν := ρ) (hd.measurable hA)).ennreal_toReal
  have hg : Integrable (F ∘ obs) μ := by
    refine (integrable_const (1 : ℝ)).mono' (hF.comp ho).aestronglyMeasurable ?_
    exact ae_of_all _ fun _ => by
      dsimp only [Function.comp_apply, F]
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have hf : Integrable (A.indicator (fun _ => (1 : ℝ))) μ := (integrable_const _).indicator hA
  refine (ae_eq_condExp_of_forall_setIntegral_eq ho.comap_le hf
    (fun _ _ _ => hg.integrableOn) ?_
    (hF.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable.aestronglyMeasurable).symm
  rintro _ ⟨s, hs, rfl⟩ _
  have he : draw ⁻¹' (obs ⁻¹' s) = s ×ˢ univ := by
    ext p
    simp [hobs]
  have hint (f : Ω → ℝ) (hi : Integrable f μ) :
      (∫ w in obs ⁻¹' s, f w ∂μ) = ∫ x in s, ∫ y, f (draw (x,y)) ∂ρ ∂ν := by
    have hm : AEStronglyMeasurable f ((ν.prod ρ).map draw) := hd.map_eq.symm ▸ hi.1
    rw [← hd.map_eq, setIntegral_map (ho hs) hm hd.measurable.aemeasurable, he]
    exact (setIntegral_prod (f ∘ draw) (s := s) (t := univ)
      (hd.integrable_comp_of_integrable hi).integrableOn).trans (by simp)
  rw [hint _ hg, hint _ hf]
  apply setIntegral_congr_fun hs
  intro x _
  simp only [Function.comp_apply, hobs, integral_const, probReal_univ, one_smul]
  have hsec : MeasurableSet (Prod.mk x ⁻¹' (draw ⁻¹' A)) :=
    measurable_prodMk_left (hd.measurable hA)
  unfold F
  rw [← integral_indicator_one hsec]
  rfl

/-- The observation retains the entire midpoint and all auxiliary coordinates. -/
private def observed (x : Trial m) : Point m × Point m := (mid x.1, x.2)

/-- The complete observations generate the same sigma algebra as the single vector pair. -/
private theorem complete_eq (m : Fin k → ℕ) :
    complete m = MeasurableSpace.comap (observed (m := m)) inferInstance := by
  apply le_antisymm
  · have ho : Measurable[MeasurableSpace.comap (observed (m := m)) inferInstance]
        (observed (m := m)) := Measurable.of_comap_le le_rfl
    refine iSup_le fun i => Measurable.comap_le (f := MidReference.read i) ?_
    exact ((measurable_pi_apply i).comp ho.fst).prodMk ((measurable_pi_apply i).comp ho.snd)
  · have hr (i : Coord m) : Measurable[complete m] (MidReference.read i) :=
      Measurable.of_comap_le (le_iSup (seen (m := m)) i)
    apply Measurable.comap_le
    let _ : MeasurableSpace (Trial m) := complete m
    exact (Measurable.of_eval fun i => (hr i).fst).prodMk
      (Measurable.of_eval fun i => (hr i).snd)

/-- Reassemble a trial from the observed pair and an independent half-difference. -/
private def draw (p : (Point m × Point m) × Point m) : Trial m :=
  (PairLaw.join (p.1.1, p.2), p.1.2)

/-- At positive radius the independent draw in observation order has the reference law. -/
private theorem draw_preserving (m : Fin k → ℕ) (hR : 0 < R) :
    let μ := uniform (envelope m R)
    MeasurePreserving draw ((μ.prod (aux m)).prod μ) (ref m R) := by
  intro μ
  let _ : IsProbabilityMeasure μ := envelope_probability m hR
  let _ := aux_probability m
  have hs : MeasurePreserving Prod.swap ((aux m).prod μ) (μ.prod (aux m)) :=
    Measure.measurePreserving_swap
  have hr := ((measurePreserving_prodAssoc μ μ (aux m)).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod hs).comp (measurePreserving_prodAssoc μ (aux m) μ))
  have hj : MeasurePreserving PairLaw.join (μ.prod μ) ((μ.prod μ).map PairLaw.join) :=
    ⟨meas_join, rfl⟩
  exact (hj.prod (MeasurePreserving.id (aux m))).comp hr

/-- For admissible radii in an allowed positive box, the complete observation
leaves the half-difference uniform under the reference law. -/
theorem cond_hit_complete_ref (m : Fin k → ℕ) (hP : Admissible P)
    (hR : 0 < R) (hr : allowed P R) :
    (ref m R)⟦hit P m | complete m⟧ =ᵐ[ref m R] fun x =>
      volume.real (slice (body P m) (mid x.1)) / (2 * R) ^ Fintype.card (Coord m) := by
  let _ := envelope_probability m hR
  let _ := aux_probability m
  let _ := ref_probability m hR
  have hK := (hP.body_closed m).measurableSet
  have hA : MeasurableSet (hit P m) := (hK.prod hK).preimage measurable_fst
  have ho : Measurable (observed (m := m)) :=
    (meas_split.fst.comp measurable_fst).prodMk measurable_snd
  have hobs (p : (Point m × Point m) × Point m) : observed (draw p) = p.1 := by
    have he := congrArg Prod.fst (split_join (p.1.1, p.2))
    exact Prod.ext he rfl
  rw [complete_eq]
  refine (cond_draw (draw_preserving m hR) ho hobs hA).trans (ae_of_all _ fun x => ?_)
  change (uniform (envelope m R)).real (slice (body P m) (mid x.1)) = _
  have hs : slice (body P m) (mid x.1) ⊆ envelope m R :=
    fun t ht => (preimage_subset hr (a := (mid x.1, t)) ht).2
  rw [← volume_real_envelope m hR, uniform, measureReal_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply (MidpointLaw.measurableSet_slice hK _),
    inter_eq_self_of_subset_left hs, ENNReal.toReal_mul, ENNReal.toReal_inv]
  exact (div_eq_inv_mul _ _).symm

/-- With admissible radii, positive block sizes and an allowed positive box, the
complete conditional hit probability is the slice fraction almost surely under the body law. -/
theorem cond_hit_complete (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (hR : 0 < R) (hr : allowed P R) :
    (ref m R)⟦hit P m | complete m⟧ =ᵐ[base P m] fun x =>
      volume.real (slice (body P m) (mid x.1)) / (2 * R) ^ Fintype.card (Coord m) :=
  (cond_hit_complete_ref m hP hR hr).filter_mono (ref_restrict_hit hP hm hR hr).1.ac.ae_le

end BlockMax.MidBoxLaw
