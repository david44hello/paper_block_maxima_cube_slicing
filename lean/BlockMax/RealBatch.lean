-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Exponential
public import BlockMax.Independent
public import BlockMax.Retain

@[expose] public section
noncomputable section
namespace BlockMax.RealBatch

open MeasureTheory ProbabilityTheory Filter Exponential

/-! # Retention for the finite exponential experiment

Version 1.00. The completed observations generate the filtration. Revealing all
radii in addition leaves the next batch of unit noises independent with its product law.

* `completed_succ` identifies the information added by one batch.
* `current_kernel` and `remaining_kernel` give the conditional exponential laws.
* `retain_all_prefixes` uses admissibility, positive dimensions and `ProjectedBL`.
-/

section Product

variable {X Y B C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace B] [MeasurableSpace C]

/-- Adjoining an independent first coordinate preserves independence of two
measurable statistics of the second coordinate. -/
theorem indepFun_prod_left (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Measure Y} [IsProbabilityMeasure ν] {f : Y → B} {g : Y → C}
    (hf : Measurable f) (hg : Measurable g) (hi : IndepFun f g ν) :
    IndepFun (Prod.map (id : X → X) f) (g ∘ Prod.snd) (μ.prod ν) := by
  have hfst : Measurable (Prod.map (id : X → X) f) := measurable_id.prodMap hf
  refine (indepFun_iff_map_prod_eq_prod_map_map hfst.aemeasurable
    (hg.comp measurable_snd).aemeasurable).mpr ?_
  have hsnd : (μ.prod ν).map (g ∘ Prod.snd) = ν.map g := by
    rw [← Measure.map_map hg measurable_snd, measurePreserving_snd.map_eq]
  rw [hsnd, ← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id]
  apply MeasurableEquiv.prodAssoc.measurableEmbedding.map_injective
  rw [Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.measurable
    (hfst.prodMk (hg.comp measurable_snd)), ← hi.map_prod_eq_prod_map_map
      hf.aemeasurable hg.aemeasurable]
  have he := Measure.map_prod_map μ ν measurable_id (hf.prodMk hg)
  rw [Measure.map_id] at he
  exact he.symm

end Product

section Kernel

variable {Ω B : Type*} {R : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  [mB : MeasurableSpace B] [MeasurableSpace.CountablyGenerated B]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A measurable vector independent of the conditioning information has
its entire marginal law in almost every conditional kernel. -/
theorem kernel_map_of_indep {Z : Ω → B} (hR : R ≤ mΩ) (hZ : Measurable Z)
    (hi : Indep R (mB.comap Z) μ) :
    ∀ᵐ ω ∂μ, (condExpKernel μ R ω).map Z = μ.map Z := by
  have hid : @Measurable Ω Ω mΩ R id := measurable_id'' hR
  have hpair : @IndepFun Ω Ω B mΩ R mB id Z μ := by
    change Indep (R.comap id) (mB.comap Z) μ
    rwa [MeasurableSpace.comap_id]
  have he := hpair.map_prod_eq_prod_map_map
    (@Measurable.aemeasurable Ω Ω mΩ R id μ hid) hZ.aemeasurable
  have hk : (condExpKernel μ R).map Z =ᵐ[μ.trim hR] @Kernel.const Ω B R mB (μ.map Z) := by
    apply Kernel.ae_eq_of_compProd_eq
    have hdiag : @Measurable Ω (Ω × Ω) mΩ (R.prod mΩ) Function.diag :=
      hid.prodMk measurable_id
    rw [Measure.compProd_map hZ, compProd_trim_condExpKernel,
      Measure.compProd_const, Measure.map_map ((@measurable_id Ω R).prodMap hZ)
        hdiag, trim_eq_map hR]
    exact he
  filter_upwards [ae_eq_of_ae_eq_trim hk] with ω hω
  simpa only [Kernel.map_apply _ hZ, Kernel.const_apply] using hω

end Kernel

variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

/-- Half the block dimension, as in the observation schedule. -/
abbrev lengths (m : Fin k → ℕ) (i : Fin k) := size (m i)

/-- All observation indices for a single complete batch. -/
abbrev Batch (m : Fin k → ℕ) := Coord (lengths m)

/-- Insert the batch number into an observation index. -/
def slot (j : Fin (batches m)) (u : Batch m) : Slot m := ⟨u.1, j, u.2⟩

lemma slot_injective (j : Fin (batches m)) : Function.Injective (slot j) := by
  let drop (t : Slot m) : Batch m := ⟨t.1, t.2.2⟩
  exact Function.LeftInverse.injective (g := drop) fun _ ↦ rfl

/-- Information from the vector of all radii, without any noise coordinates. -/
@[instance_reducible] def radiiInfo (m : Fin k → ℕ) : MeasurableSpace (Experiment m) :=
  MeasurableSpace.comap (fun x ↦ radius x.1) inferInstance

theorem radiiInfo_le (m : Fin k → ℕ) :
    radiiInfo m ≤ (inferInstance : MeasurableSpace (Experiment m)) :=
  (continuous_radius.measurable.comp measurable_fst).comap_le

/-- Rate of every observation from block `i`, in mean-width units. -/
def rate (P : Set (Radii k)) (i : Fin k) (x : Experiment m) : ℝ :=
  radius x.1 i / meanWidth P m i

lemma measurable_rate (P : Set (Radii k)) (i : Fin k) :
    Measurable[radiiInfo m] (rate P i) :=
  ((measurable_pi_apply i).comp
    (show Measurable[radiiInfo m] (fun x : Experiment m ↦ radius x.1) from
      Measurable.of_comap_le le_rfl)).div_const _

lemma measurable_scaled (hP : Admissible P) (i : Fin k) :
    Measurable[radiiInfo m] (scaled P i) := by
  have hw : Measurable (width P i) := by
    rw [Independent.width_eq_sectionWidth hP]
    exact (Independent.compactDownSet hP).measurable_width i
  exact (hw.comp (show Measurable[radiiInfo m] (fun x : Experiment m ↦ radius x.1) from
    Measurable.of_comap_le le_rfl)).div_const _

lemma measurable_obs (P : Set (Radii k)) (t : Slot m) : Measurable (obs P t) :=
  ((measurable_pi_apply t).comp measurable_snd).div
    ((measurable_rate P t.1).mono (radiiInfo_le m) le_rfl)

/-- Information generated by observations in the specified set of slots. -/
@[instance_reducible] def observed (P : Set (Radii k)) (s : Set (Slot m)) :
    MeasurableSpace (Experiment m) :=
  ⨆ t ∈ s, MeasurableSpace.comap (obs P t) inferInstance

lemma observed_le (P : Set (Radii k)) (s : Set (Slot m)) :
    observed P s ≤ (inferInstance : MeasurableSpace (Experiment m)) :=
  iSup_le fun t ↦ iSup_le fun _ ↦ (measurable_obs P t).comap_le

lemma observed_mono (P : Set (Radii k)) {s t : Set (Slot m)} (h : s ⊆ t) :
    observed P s ≤ observed P t :=
  iSup_le fun u ↦ iSup_le fun hu ↦ le_iSup_of_le u (le_iSup_of_le (h hu) le_rfl)

/-- Zeroing the unobserved coordinates generates exactly the past observations. -/
theorem past_eq_observed (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (j a : ℕ) :
    past P m i j a = observed P {t : Slot m | before i j a t} := by
  apply le_antisymm
  · apply Measurable.comap_le
    refine @Measurable.of_eval _ _ _ (observed P {t : Slot m | before i j a t}) _ _ ?_
    intro t
    unfold prefixValues
    split
    · rename_i ht
      exact Measurable.of_comap_le (le_iSup_of_le t (le_iSup_of_le ht le_rfl))
    · exact measurable_const
  · have h : Measurable[past P m i j a] (prefixValues (m := m) P i j a) :=
      Measurable.of_comap_le le_rfl
    refine iSup_le fun t ↦ iSup_le fun ht ↦ ?_
    have he : obs P t = Function.eval t ∘ prefixValues P i j a := by
      funext x
      exact (ite_eq_left (show before i j a t from ht)).symm
    rw [he]
    exact ((measurable_pi_apply t).comp h).comap_le

/-- At time `j` the filtration contains precisely the observations in batches
with zero-based index strictly less than `j`. -/
def completed (P : Set (Radii k)) (m : Fin k → ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Experiment m)) where
  seq j := observed P {t : Slot m | t.2.1.val < j}
  mono' := fun _ _ hab ↦ observed_mono P fun _ ht ↦ Nat.lt_of_lt_of_le ht hab
  le' _ := observed_le P _

/-- No observation is available before the first batch. -/
theorem completed_zero (P : Set (Radii k)) (m : Fin k → ℕ) : completed P m 0 = ⊥ := by
  simp [completed, observed]

/-- The prefix includes every earlier batch. -/
theorem completed_le_past (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (j a : ℕ) :
    completed P m j ≤ past P m i j a := by
  rw [past_eq_observed]
  exact observed_mono P fun _ ht ↦ Or.inl ht

/-- Every observation preceding a slot of batch `j` is known by the end of that batch. -/
theorem past_le_completed (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (j a : ℕ) :
    past P m i j a ≤ completed P m (j + 1) := by
  rw [past_eq_observed]
  refine observed_mono P fun t ht ↦ ?_
  change before i j a t at ht
  exact ht.elim (fun h ↦ Nat.lt_succ_of_lt h) fun h ↦ Nat.lt_succ_of_le h.1.le

/-- Projection to the point of the body recovers the original uniform law. -/
theorem fst_preserving (P : Set (Radii k)) (m : Fin k → ℕ) :
    MeasurePreserving Prod.fst (law P m) (uniform (body P m)) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  exact measurePreserving_fst

/-- Admissibility and positive block dimensions give positive rates almost surely. -/
theorem rates_pos (hP : Admissible P) (hm : ∀ i, 0 < m i) :
    ∀ᵐ x ∂law P m, ∀ i, 0 < rate P i x := by
  refine ae_all_iff.mpr fun i ↦ ?_
  filter_upwards [(fst_preserving P m).quasiMeasurePreserving.ae
    (Independent.ae_radius_pos hP (hm i))] with x hx
  exact div_pos hx (hP.meanWidth_pos hm i)

/-- Admissibility and positive dimensions give square integrability of the scaled width. -/
theorem scaled_memLp (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    MemLp (scaled P i) 2 (law P m) := by
  unfold scaled
  simpa only [div_eq_mul_inv, Function.comp_def] using
    ((hP.permitted_memLp hm i).comp_measurePreserving (fst_preserving P m)).mul_const
      (meanWidth P m i)⁻¹

section Coordinates

variable {T I J : Type}

/-- Unit-rate product noise on a finite index set. -/
def units (T : Type) [Fintype T] : Measure (T → ℝ) :=
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  Measure.pi fun _ ↦ expMeasure 1

instance (T : Type) [Fintype T] : IsProbabilityMeasure (units T) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  unfold units
  infer_instance

/-- Read the coordinates specified by an index map. -/
def readCoords (e : I → T) (z : T → ℝ) : I → ℝ := fun i ↦ z (e i)

lemma measurable_readCoords (e : I → T) : Measurable (readCoords e) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (e i)

lemma indep_units (T : Type) [Fintype T] :
    iIndepFun (fun t : T ↦ (Function.eval t : (T → ℝ) → ℝ)) (units T) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  exact iIndepFun_pi (μ := fun _ : T ↦ expMeasure 1) (X := fun _ ↦ id)
    (fun _ ↦ aemeasurable_id)

lemma units_eval [Fintype T] (t : T) : (units T).map (Function.eval t) = expMeasure 1 := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  exact (measurePreserving_eval (fun _ : T ↦ expMeasure 1) t).map_eq

/-- An injective choice of noise coordinates has the unit product law. -/
theorem units_map_readCoords [Fintype T] [Fintype I] {e : I → T} (he : Function.Injective e) :
    (units T).map (readCoords e) = units I := by
  have h := ((indep_units T).precomp he).map_fun_eq_pi_map
    (fun i ↦ (measurable_pi_apply (e i)).aemeasurable)
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  simp_rw [units_eval] at h
  exact h

lemma readCoords_le (e : I → T) :
    MeasurableSpace.comap (readCoords e) inferInstance ≤
      ⨆ t ∈ Set.range e, MeasurableSpace.comap (Function.eval t : (T → ℝ) → ℝ)
        inferInstance := by
  apply Measurable.comap_le
  refine @Measurable.of_eval _ _ _ (⨆ t ∈ Set.range e,
    MeasurableSpace.comap (Function.eval t : (T → ℝ) → ℝ) inferInstance) _ _ ?_
  intro i
  exact Measurable.of_comap_le (le_iSup_of_le (e i)
    (le_iSup_of_le (Set.mem_range_self i) le_rfl))

/-- Two disjoint coordinate selections from the product noise are independent. -/
theorem indep_readCoords [Fintype T] {e : I → T} {d : J → T}
    (hd : Disjoint (Set.range e) (Set.range d)) :
    IndepFun (readCoords e) (readCoords d) (units T) := by
  have hi : iIndep (fun t : T ↦ MeasurableSpace.comap
      (Function.eval t : (T → ℝ) → ℝ) inferInstance) (units T) := indep_units T
  exact indep_of_indep_of_le (indep_iSup_of_disjoint
    (fun t ↦ (measurable_pi_apply t).comap_le) hi hd) (readCoords_le e) (readCoords_le d)

end Coordinates

section Unseen

variable {I : Type}

/-- A record of the body point and the raw noises used for the slots in `s`. -/
def record (s : Set (Slot m)) : Experiment m → Point m × (s → ℝ) :=
  Prod.map id (readCoords (Subtype.val : s → Slot m))

/-- Selected unit noises from the second factor of the experiment. -/
def fresh (e : I → Slot m) : Experiment m → I → ℝ :=
  readCoords e ∘ Prod.snd

lemma measurable_fresh (e : I → Slot m) : Measurable (fresh e) :=
  (measurable_readCoords _).comp measurable_snd

/-- Noises from slots outside `s` are independent of the point together with
the noises in `s`, for an admissible body with positive block dimensions. -/
theorem record_indep_fresh (hP : Admissible P) (hm : ∀ i, 0 < m i)
    {s : Set (Slot m)} {e : I → Slot m} (hs : ∀ u, e u ∉ s) :
    IndepFun (record s) (fresh e) (law P m) := by
  let _ := hP.uniform_probability hm
  have hd : Disjoint (Set.range (Subtype.val : s → Slot m)) (Set.range e) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨t, rfl⟩ ⟨u, hu⟩
    exact hs u (hu.symm ▸ t.property)
  exact indepFun_prod_left (ν := units (Slot m)) (uniform (body P m)) (measurable_readCoords _)
    (measurable_readCoords _) (indep_readCoords hd)

/-- The point and the noises in `s` determine all radii and observations in `s`. -/
theorem observed_sup_le_record (P : Set (Radii k)) (s : Set (Slot m)) :
    observed P s ⊔ radiiInfo m ≤ MeasurableSpace.comap (record s) inferInstance := by
  have hr : Measurable[MeasurableSpace.comap (record s) inferInstance] (record s) :=
    Measurable.of_comap_le le_rfl
  have ha : radiiInfo m ≤ MeasurableSpace.comap (record s) inferInstance :=
    (continuous_radius.measurable.comp (measurable_fst.comp hr)).comap_le
  refine sup_le (iSup_le fun t ↦ iSup_le fun ht ↦ ?_) ha
  have hz := (measurable_pi_apply (⟨t, ht⟩ : s)).comp (measurable_snd.comp hr)
  exact (hz.div ((measurable_rate P t.1).mono ha le_rfl)).comap_le

/-- Given admissibility and positive dimensions, distinct unused noises retain
their unit product law conditional on all radii and observations in `s`. -/
theorem fresh_kernel_map [Fintype I] (hP : Admissible P) (hm : ∀ i, 0 < m i)
    {s : Set (Slot m)} {e : I → Slot m} (he : Function.Injective e) (hs : ∀ u, e u ∉ s) :
    letI := law_probability hP hm
    ∀ᵐ x ∂law P m,
      (condExpKernel (law P m) (observed P s ⊔ radiiInfo m) x).map (fresh e) = units I := by
  let _ := law_probability hP hm
  let _ := hP.uniform_probability hm
  have hl : (law P m).map (fresh e) = units I := by
    change ((uniform (body P m)).prod (units (Slot m))).map (readCoords e ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_readCoords _) measurable_snd,
      measurePreserving_snd.map_eq, units_map_readCoords he]
  rw [← hl]
  exact kernel_map_of_indep (sup_le (observed_le P s) (radiiInfo_le m))
    (measurable_fresh e) (indep_of_indep_of_le_left (record_indep_fresh hP hm hs)
      (observed_sup_le_record P s))

end Unseen

/-- A vector with the unit product law has independent unit exponential coordinates. -/
theorem indep_and_law_of_units {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → I → ℝ}
    (hZ : Measurable Z) (h : μ.map Z = units I) :
    iIndepFun (fun i ω ↦ Z ω i) μ ∧
      ∀ i, HasLaw (fun ω ↦ Z ω i) (expMeasure 1) μ := by
  have hm (i : I) : Measurable (fun ω ↦ Z ω i) := (measurable_pi_apply i).comp hZ
  have hl (i : I) : μ.map (fun ω ↦ Z ω i) = expMeasure 1 := by
    change μ.map (Function.eval i ∘ Z) = _
    rw [← Measure.map_map (measurable_pi_apply i) hZ, h, units_eval]
  refine ⟨(iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hm i).aemeasurable)).mpr ?_,
    fun i ↦ ⟨(hm i).aemeasurable, hl i⟩⟩
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  simp_rw [hl]
  exact h

/-- Dividing a unit exponential by a fixed positive rate gives the rate law. -/
theorem exponential_div {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hZ : HasLaw Z (expMeasure 1) μ) :
    HasLaw (fun ω ↦ Z ω / r) (expMeasure r) μ := by
  let _ := isProbabilityMeasure_expMeasure hr
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have hd : AEMeasurable (fun ω ↦ Z ω / r) μ := hZ.aemeasurable.div_const _
  refine ⟨hd, Measure.ext_of_Iic _ _ fun x ↦ ?_⟩
  have hs : (fun ω ↦ Z ω / r) ⁻¹' Set.Iic x = Z ⁻¹' Set.Iic (r * x) := by
    ext ω
    simp [div_le_iff₀ hr, mul_comm r]
  rw [Measure.map_apply_of_aemeasurable hd measurableSet_Iic, hs,
    ← Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Iic, hZ.map_eq,
    ← ofReal_cdf, ← ofReal_cdf, cdf_expMeasure_eq zero_lt_one, cdf_expMeasure_eq hr]
  simp only [one_mul, mul_nonneg_iff_of_pos_left hr]

/-- Under admissibility and positive dimensions, conditioning on all radii and
the observations in `s` leaves distinct unused observations independent, each
with its own exponential rate. -/
theorem unseen_kernel {I : Type} [Fintype I] (hP : Admissible P) (hm : ∀ i, 0 < m i)
    {s : Set (Slot m)} {e : I → Slot m} (he : Function.Injective e) (hs : ∀ u, e u ∉ s) :
    letI := law_probability hP hm
    ∀ᵐ x ∂law P m,
      (∀ u, HasLaw (obs P (e u)) (expMeasure (rate P (e u).1 x))
        (condExpKernel (law P m) (observed P s ⊔ radiiInfo m) x)) ∧
      iIndepFun (fun u ↦ obs P (e u))
        (condExpKernel (law P m) (observed P s ⊔ radiiInfo m) x) := by
  let _ := law_probability hP hm
  have hR := sup_le (observed_le P s) (radiiInfo_le m)
  have hk := ae_all_iff.mpr fun i ↦ Retain.known_in_kernel (μ := law P m)
    hR ((measurable_rate P i).mono le_sup_right le_rfl)
  filter_upwards [rates_pos hP hm, fresh_kernel_map hP hm he hs, hk] with x hp hx hr
  obtain ⟨hind, hlaw⟩ := indep_and_law_of_units (measurable_fresh e) hx
  have hu (u : I) : obs P (e u) =ᵐ[condExpKernel (law P m) (observed P s ⊔ radiiInfo m) x]
      fun y ↦ fresh e y u / rate P (e u).1 x :=
    (hr (e u).1).mono fun y hy ↦ congrArg (fresh e y u / ·) hy
  refine ⟨fun u ↦ (exponential_div (hp (e u).1) (hlaw u)).congr (hu u), ?_⟩
  exact (iIndepFun_congr hu).mpr
    (hind.comp (fun u z ↦ z / rate P (e u).1 x) (fun _ ↦ measurable_id.div_const _))

/-- Given the actual prefix and all radii, the remaining observations have
independent exponential laws for admissible `P` with positive dimensions. -/
theorem remaining_kernel (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (i : Fin k) (j a : ℕ) :
    letI := law_probability hP hm
    ∀ᵐ x ∂law P m,
      (∀ t : Slot m, ¬ before i j a t → HasLaw (obs P t) (expMeasure (rate P t.1 x))
        (condExpKernel (law P m) (past P m i j a ⊔ radiiInfo m) x)) ∧
      iIndepFun (fun t : {t : Slot m // ¬ before i j a t} ↦ obs P t.val)
        (condExpKernel (law P m) (past P m i j a ⊔ radiiInfo m) x) := by
  classical
  rw [past_eq_observed]
  have h := unseen_kernel hP hm (s := {t : Slot m | before i j a t})
    (e := (Subtype.val : {t : Slot m // ¬ before i j a t} → Slot m))
    Subtype.val_injective (fun t ↦ t.property)
  exact h.mono fun _ hx ↦ ⟨fun t ht ↦ hx.1 ⟨t, ht⟩, hx.2⟩

/-- The observations in batch `j`. The value outside the finite schedule is
irrelevant to the retention theorem, which only uses earlier batches. -/
def current (P : Set (Radii k)) (j : ℕ) (u : Batch m) (x : Experiment m) : ℝ :=
  if hj : j < batches m then obs P (slot ⟨j, hj⟩ u) x else 0

lemma current_eq_obs (P : Set (Radii k)) {j : ℕ} (hj : j < batches m) (u : Batch m) :
    current P j u = obs P (slot ⟨j, hj⟩ u) := by
  funext x
  simp [current, hj]

lemma measurable_current (P : Set (Radii k)) {j : ℕ} (hj : j < batches m) (u : Batch m) :
    Measurable (current P j u) := by
  rw [current_eq_obs P hj]
  exact measurable_obs P _

/-- The vector revealed at the next step of the filtration. -/
def batchValues (P : Set (Radii k)) (j : ℕ) (x : Experiment m) (u : Batch m) : ℝ :=
  current P j u x

/-- Within the finite schedule, completing a batch reveals exactly its
observation vector in addition to the previous completed batches. -/
theorem completed_succ (P : Set (Radii k)) {j : ℕ} (hj : j < batches m) :
    completed P m (j + 1) = completed P m j ⊔
      MeasurableSpace.comap (batchValues (m := m) P j) inferInstance := by
  apply le_antisymm
  · have hb : Measurable[MeasurableSpace.comap (batchValues (m := m) P j) inferInstance]
        (batchValues (m := m) P j) := Measurable.of_comap_le le_rfl
    refine iSup_le fun t ↦ iSup_le fun ht ↦ ?_
    rcases t with ⟨i, b, a⟩
    change b.val < j + 1 at ht
    rcases (Nat.le_of_lt_succ ht).lt_or_eq with h | h
    · exact le_sup_of_le_left (le_iSup_of_le (⟨i, b, a⟩ : Slot m)
        (le_iSup_of_le h le_rfl))
    · have he : b = ⟨j, hj⟩ := Fin.ext h
      subst b
      apply le_sup_of_le_right
      change MeasurableSpace.comap (obs P (slot ⟨j, hj⟩ (⟨i, a⟩ : Batch m))) _ ≤ _
      rw [← current_eq_obs P hj]
      exact ((measurable_pi_apply (⟨i, a⟩ : Batch m)).comp hb).comap_le
  · refine sup_le ((completed P m).mono (Nat.le_succ j)) ?_
    apply Measurable.comap_le
    refine @Measurable.of_eval _ _ _ (completed P m (j + 1)) _ _ ?_
    intro u
    unfold batchValues
    rw [current_eq_obs P hj]
    exact Measurable.of_comap_le (le_iSup_of_le (slot ⟨j, hj⟩ u)
      (le_iSup_of_le (Nat.lt_succ_self j) le_rfl))

/-- For admissible `P` with positive dimensions, conditional on all radii and
completed observations, the current observations are independent exponentials
with the scaled radii as rates. -/
theorem current_kernel (hP : Admissible P) (hm : ∀ i, 0 < m i)
    {j : ℕ} (hj : j < batches m) :
    letI := law_probability hP hm
    ∀ᵐ x ∂law P m,
      (∀ u : Batch m, HasLaw (current P j u) (expMeasure (rate P u.1 x))
        (condExpKernel (law P m) (completed P m j ⊔ radiiInfo m) x)) ∧
      iIndepFun (current P j (m := m))
        (condExpKernel (law P m) (completed P m j ⊔ radiiInfo m) x) := by
  let _ := law_probability hP hm
  have he : current (m := m) P j = fun u ↦ obs P (slot ⟨j, hj⟩ u) :=
    funext (current_eq_obs P hj)
  rw [he]
  exact unseen_kernel hP hm (s := {t : Slot m | t.2.1.val < j})
    (slot_injective ⟨j, hj⟩) (fun _ ↦ lt_irrefl j)

/-- Brascamp–Lieb only for the projected posterior test at the start of batch
`j`. The derivative varies each rate by a relative factor in the conditional law. -/
def ProjectedBL (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) (j : ℕ) : Prop :=
  let μ := law P m
  letI : IsProbabilityMeasure μ := law_probability hP hm
  let G := completed P m
  let f := μ[scaled P i | G (j + 1)]
  Var[μ[f | G j ⊔ radiiInfo m]; μ | G j] ≤ᵐ[μ]
    μ[Retain.energy m (lengths m) j
      (Retain.tiltDerivative (G j ⊔ radiiInfo m) μ (lengths m)
        (fun u x ↦ rate P u.1 x * current P j u x) f) | G j]

/-- Retention after `n` complete batches for an admissible body with positive
block dimensions, assuming projected-test BL only at the preceding steps. -/
theorem retain_completed (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k)
    {n : ℕ} (hn : n ≤ batches m) (hBL : ∀ j < n, ProjectedBL hP hm i j) :
    variance (scaled P i) (law P m) / (1 + (n : ℝ)) ≤
      ∫ x, (Var[scaled P i; law P m | completed P m n]) x ∂law P m := by
  let _ := law_probability hP hm
  let _ : Nonempty (Fin k) := ⟨i⟩
  exact Retain.retain_exponential (completed P m) n (completed_zero P m)
    (radiiInfo_le m) (scaled_memLp hP hm i) (measurable_scaled hP i).aestronglyMeasurable
    hm (l := lengths m) (fun _ ↦ rfl) (r := rate P) (measurable_rate P)
    (rates_pos hP hm) (U := current P)
    (fun _ hj ↦ measurable_current P (hj.trans_le hn))
    (fun _ hj ↦ (current_kernel hP hm (hj.trans_le hn)).mono fun _ h ↦ h.1)
    (fun _ hj ↦ (current_kernel hP hm (hj.trans_le hn)).mono fun _ h ↦ h.2) hBL

/-- In an admissible body with positive block dimensions, projected-test BL
through batch `j` suffices for retention at any prefix of that batch. -/
theorem retain_prefix (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k)
    {j : ℕ} (hj : j < batches m) (a : ℕ) (hBL : ∀ t ≤ j, ProjectedBL hP hm i t) :
    variance (scaled P i) (law P m) / (2 + (j : ℝ)) ≤
      ∫ x, (Var[scaled P i; law P m | past P m i j a]) x ∂law P m := by
  let _ := law_probability hP hm
  exact Retain.within_batch (past_le_completed P m i j a) ((completed P m).le _)
    (scaled_memLp hP hm i) j (retain_completed hP hm i hj fun t ht ↦
      hBL t (Nat.le_of_lt_succ ht))

/-- Under admissibility and positive block dimensions, projected-test BL for
the batches used by block `i` gives retention at every selected observation. -/
theorem retain_all_prefixes (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k)
    (hBL : ∀ j < count (m i), ProjectedBL hP hm i j) :
    ∀ j < count (m i), ∀ a < size (m i),
      variance (scaled P i) (law P m) / (2 + (j : ℝ)) ≤
        ∫ x, (Var[scaled P i; law P m | past P m i j a]) x ∂law P m := by
  intro j hj a _
  have hi : count (m i) ≤ batches m := Finset.le_sup (f := fun r ↦ count (m r))
    (Finset.mem_univ i)
  exact retain_prefix hP hm i (hj.trans_le hi) a fun t ht ↦ hBL t (ht.trans_lt hj)

end BlockMax.RealBatch
