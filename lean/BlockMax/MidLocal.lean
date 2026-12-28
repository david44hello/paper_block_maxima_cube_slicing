-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.MidReference
public import BlockMax.PairSlice
public import BlockMax.HalfLength

@[expose] public section
noncomputable section

namespace BlockMax.MidLocal

open MeasureTheory ProbabilityTheory Filter Set PairLaw Symbols MidReference
open scoped ENNReal

/-! # Local conditional probabilities in midpoint coordinates

Version 1.00. Resampling independent uniform coordinates gives both local hit
probabilities under the reference measure, evaluated on the actual body pair.

The conditional expectations first take the form of averages of the hit
indicator for arbitrary outside data. After transfer to the body law, the
current endpoints witness feasibility, so `mem_replace` applies to both.
-/

variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)} {R : ℝ}

/-- The scalar uniform measure for one hidden midpoint or half-difference. -/
private def unif (R : ℝ) : Measure ℝ :=
  (volume (Icc (-R) R))⁻¹ • volume.restrict (Icc (-R) R)

private lemma unif_prob (hR : 0 < R) : IsProbabilityMeasure (unif R) := by
  have hpos : 0 < volume (Icc (-R) R) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  constructor
  rw [unif, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, ENNReal.inv_mul_cancel hpos.ne' isCompact_Icc.measure_lt_top.ne]

/-- A positive envelope has independent scalar uniforms as its coordinate laws. -/
private lemma envelope_pi (m : Fin k → ℕ) (hR : 0 < R) :
    uniform (envelope m R) = Measure.pi (fun _ : Coord m => unif R) := by
  let := unif_prob hR
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [uniform, envelope, ← pi_univ_Icc, volume_pi, Measure.pi_pi, Measure.restrict_pi_pi,
    smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [unif, smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    ENNReal.inv_pow]

/-- Replacing a coordinate by an independent copy preserves a finite product law. -/
private lemma update_pi {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2)
      ((Measure.pi (fun _ : ι => ν)).prod ν) (Measure.pi (fun _ : ι => ν)) := by
  let f (p : (ι → ℝ) × ℝ) := Function.update p.1 i p.2
  have hf : Measurable f := by
    refine Measurable.of_eval fun j => ?_
    by_cases hj : j = i
    · subst j
      simpa [f] using (measurable_snd : Measurable (Prod.snd (α := ι → ℝ) (β := ℝ)))
    · simpa [f, hj, Function.comp_def] using (measurable_pi_apply j).comp
        (measurable_fst : Measurable (Prod.fst (α := ι → ℝ) (β := ℝ)))
  refine ⟨hf, (Measure.pi_eq fun s hs => ?_).symm⟩
  have he : f ⁻¹' univ.pi s = (univ.pi (Function.update s i univ)) ×ˢ s i := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod, f]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · simp [hj]
      · simpa [hj] using h j
    · rintro ⟨h, hi⟩ j
      by_cases hj : j = i
      · simpa [hj] using hi
      · simpa [hj] using h j
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs), he, Measure.prod_prod, Measure.pi_pi,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← Finset.prod_erase_mul Finset.univ
      (fun j => ν (s j)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, mul_one]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

section Products

variable {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure X} {ν : Measure Z}
  [SFinite μ] [SFinite ν]

/-- Extend an independent refresh on the first factor by leaving the second fixed. -/
private lemma refresh_left {f : X × Z → X} (hf : MeasurePreserving f (μ.prod ν) μ)
    (ρ : Measure Y) [SFinite ρ] :
    MeasurePreserving (fun p : (X × Y) × Z => (f (p.1.1, p.2), p.1.2))
      ((μ.prod ρ).prod ν) (μ.prod ρ) := by
  have h₁ := measurePreserving_prodAssoc μ ρ ν
  have h₂ := (MeasurePreserving.id μ).prod
    (Measure.measurePreserving_swap (μ := ρ) (ν := ν))
  have h₃ := MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ν ρ)
  exact (hf.prod (.id ρ)).comp (h₃.comp (h₂.comp h₁))

/-- Extend an independent refresh on the second factor by leaving the first fixed. -/
private lemma refresh_right {f : X × Z → X} (hf : MeasurePreserving f (μ.prod ν) μ)
    (ρ : Measure Y) [SFinite ρ] :
    MeasurePreserving (fun p : (Y × X) × Z => (p.1.1, f (p.1.2, p.2)))
      ((ρ.prod μ).prod ν) (ρ.prod μ) :=
  ((MeasurePreserving.id ρ).prod hf).comp (measurePreserving_prodAssoc ρ μ ν)

/-- Independent successive refreshes can be sampled together. -/
private lemma refresh_both {f : X × Z → X} (hf : MeasurePreserving f (μ.prod ν) μ)
    {η : Measure W} [SFinite η] {g : X × W → X} (hg : MeasurePreserving g (μ.prod η) μ) :
    MeasurePreserving (fun p : X × Z × W => g (f (p.1, p.2.1), p.2.2))
      (μ.prod (ν.prod η)) μ :=
  hg.comp ((hf.prod (.id η)).comp (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ν η)))

end Products

/-- Replace the chosen midpoint and half-difference, keeping the noise fixed. -/
private def put (c : Coord m) (x : Trial m) (s t : ℝ) : Trial m :=
  ((Function.update x.1.1 c (s+t), Function.update x.1.2 c (s-t)), x.2)

/-- Replacing both raw coordinates before joining gives the same endpoints as `put`. -/
private lemma put_join (c : Coord m) (x : Trial m) (s t : ℝ) :
    (PairLaw.join (Function.update (mid x.1) c s, Function.update (dif x.1) c t), x.2) =
    put c x s t := by
  have h := PairLaw.join_split x.1
  ext j
  · by_cases hj : j = c
    · simp [PairLaw.join, put, hj]
    · simpa [PairLaw.join, PairLaw.split, put, hj] using congrArg (fun p => p.1 j) h
  · by_cases hj : j = c
    · simp [PairLaw.join, put, hj]
    · simpa [PairLaw.join, PairLaw.split, put, hj] using congrArg (fun p => p.2 j) h
  · rfl

private lemma aux_finite (m : Fin k → ℕ) : IsFiniteMeasure (aux m) := by
  constructor
  rw [aux, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact isCompact_Icc.measure_lt_top

/-- Transport a refresh from the independent raw variables to the reference trial. -/
private lemma refresh_ref {Z : Type} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν]
    {f : Pair (Coord m) × Z → Pair (Coord m)} (hR : 0 < R)
    (hf : MeasurePreserving f ((pairs (envelope m R)).prod ν) (pairs (envelope m R))) :
    MeasurePreserving (fun p : Trial m × Z =>
      (PairLaw.join (f (PairLaw.split p.1.1, p.2)), p.1.2))
      ((ref m R).prod ν) (ref m R) := by
  let := unif_prob hR
  let := aux_finite m
  let hfin : IsProbabilityMeasure (pairs (envelope m R)) := by
    rw [pairs, envelope_pi m hR]
    infer_instance
  have hj : MeasurePreserving PairLaw.join (pairs (envelope m R))
      ((pairs (envelope m R)).map PairLaw.join) := ⟨meas_join, rfl⟩
  have hs : MeasurePreserving PairLaw.split ((pairs (envelope m R)).map PairLaw.join)
      (pairs (envelope m R)) := by
    refine ⟨meas_split, ?_⟩
    rw [Measure.map_map meas_split meas_join,
      show PairLaw.split ∘ PairLaw.join (ι := Coord m) = id from funext split_join,
      Measure.map_id]
  exact (hj.prod (.id (aux m))).comp
    ((refresh_left hf (aux m)).comp ((hs.prod (.id (aux m))).prod (.id ν)))

/-- A fresh midpoint and half-difference preserve the reference law for positive `R`. -/
private lemma put_ref (hR : 0 < R) (c : Coord m) :
    MeasurePreserving (fun p : Trial m × ℝ × ℝ => put c p.1 p.2.1 p.2.2)
      ((ref m R).prod ((unif R).prod (unif R))) (ref m R) := by
  let := unif_prob hR
  have hu := update_pi c (unif R)
  let μ := Measure.pi (fun _ : Coord m => unif R)
  have hv := refresh_both (refresh_left hu μ) (refresh_right hu μ)
  unfold μ at hv
  rw [← envelope_pi m hR] at hv
  have hw := refresh_ref hR (m := m) hv
  simp only [PairLaw.split, put_join] at hw
  exact hw

/-- A fresh half-difference alone preserves the reference law for positive `R`. -/
private lemma put_seen_ref (hR : 0 < R) (c : Coord m) :
    MeasurePreserving (fun p : Trial m × ℝ => put c p.1 (mid p.1.1 c) p.2)
      ((ref m R).prod (unif R)) (ref m R) := by
  let := unif_prob hR
  have hv := refresh_right (update_pi c (unif R)) (Measure.pi (fun _ : Coord m => unif R))
  rw [← envelope_pi m hR] at hv
  have hw := refresh_ref hR (m := m) hv
  have he (x : Trial m) (t : ℝ) :
      (PairLaw.join (mid x.1, Function.update (dif x.1) c t), x.2) =
        put c x (mid x.1 c) t := by
    simpa only [Function.update_eq_self] using put_join c x (mid x.1 c) t
  simp only [PairLaw.split, he] at hw
  exact hw

section Conditioning

variable {Ω Z : Type}

/-- Events unchanged by every possible value of the fresh sample. -/
@[instance_reducible] private def stable (f : Ω × Z → Ω) : MeasurableSpace Ω where
  MeasurableSet' S := ∀ x z, f (x, z) ∈ S ↔ x ∈ S
  measurableSet_empty := fun _ _ => Iff.rfl
  measurableSet_compl := fun _ h x z => not_congr (h x z)
  measurableSet_iUnion := by
    intro s hs x z
    simp only [mem_iUnion, hs _ x z]

variable {F : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
  {Q : Measure Ω} [IsProbabilityMeasure Q] {ν : Measure Z} [IsProbabilityMeasure ν]

/-- For a law-preserving refresh fixing the observed events, integrate the
refreshed hit indicator if it depends only on observations and the fresh sample. -/
private lemma cond_refresh {A : Set Ω} {f : Ω × Z → Ω}
    (hA : MeasurableSet A) (hF : F ≤ mΩ) (hfix : F ≤ stable f)
    (hf : MeasurePreserving f (Q.prod ν) Q)
    (hm : MeasurableSet[F.prod mZ] (f ⁻¹' A)) :
    Q⟦A | F⟧ =ᵐ[Q] fun x => ∫ z, A.indicator (fun _ => (1 : ℝ)) (f (x,z)) ∂ν := by
  let g := A.indicator (fun _ => (1 : ℝ))
  have hg : Integrable g Q := (integrable_const _).indicator hA
  have hi := hf.integrable_comp_of_integrable hg
  have hgm : StronglyMeasurable[F.prod mZ] (g ∘ f) := by
    have he : g ∘ f = (f ⁻¹' A).indicator (fun _ => (1 : ℝ)) := by
      funext p
      by_cases hp : f p ∈ A <;> simp [g, hp]
    rw [he]
    exact stronglyMeasurable_const.indicator hm
  have hgm' : StronglyMeasurable[F] (fun x => ∫ z, g (f (x,z)) ∂ν) := by
    let _ : MeasurableSpace Ω := F
    exact hgm.integral_prod_right'
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hF hg
    (fun _ _ _ => hi.integral_prod_left.integrableOn) ?_
    hgm'.aestronglyMeasurable
  intro S hS _
  have hs := hF _ hS
  have hsi := hg.indicator hs
  have hmap : AEStronglyMeasurable (S.indicator g) ((Q.prod ν).map f) := by
    rw [hf.map_eq]
    exact hsi.aestronglyMeasurable
  have he := integral_map hf.aemeasurable hmap
  rw [hf.map_eq] at he
  rw [← integral_indicator hs, ← integral_indicator hs]
  refine Eq.trans ?_ (he.trans (integral_prod _ (hf.integrable_comp_of_integrable hsi))).symm
  apply integral_congr_ae
  filter_upwards with x
  have hmem : ∀ z, f (x,z) ∈ S ↔ x ∈ S := hfix _ hS x
  by_cases hx : x ∈ S
  · simp only [indicator_of_mem hx, indicator_of_mem ((hmem _).mpr hx), g]
  · simp only [indicator_of_notMem hx, indicator_of_notMem (mt (hmem _).mp hx), integral_zero]

end Conditioning

private lemma rest_le (c : Coord m) : rest c ≤ (inferInstance : MeasurableSpace (Trial m)) := by
  refine iSup_le fun j => iSup_le fun _ => Measurable.comap_le (f := data j) ?_
  unfold data
  fun_prop

private lemma seen_le (c : Coord m) : seen c ≤ (inferInstance : MeasurableSpace (Trial m)) := by
  apply Measurable.comap_le
  exact (((measurable_pi_apply c).comp meas_split.fst).comp measurable_fst).prodMk
    ((measurable_pi_apply c).comp measurable_snd)

/-- The refresh preserves every event observed outside the chosen coordinate. -/
private lemma stable_rest {Z : Type} (c : Coord m) (s t : Trial m × Z → ℝ) :
    rest c ≤ stable (fun p => put c p.1 (s p) (t p)) := by
  refine iSup_le fun j => iSup_le fun hj => ?_
  rintro _ ⟨S, _, rfl⟩ x z
  simp [data, put, hj]

/-- Keeping the midpoint fixed also preserves the scalar reading and noise. -/
private lemma stable_seen (c : Coord m) :
    seen c ≤ stable (fun p : Trial m × ℝ => put c p.1 (mid p.1.1 c) p.2) := by
  rintro _ ⟨S, _, rfl⟩ x z
  have he : read c (put c x (mid x.1 c) z) = read c x := by
    ext <;> simp [MidReference.read, put, mid]
    ring
  exact show read c (put c x (mid x.1 c) z) ∈ S ↔ read c x ∈ S by rw [he]

/-- With the outside data known, measurable choices of the two scalar values
make the refreshed hit measurable, even for infeasible outside data. -/
private lemma measurable_hit_put {Z : Type} [mZ : MeasurableSpace Z]
    {F : MeasurableSpace (Trial m)} (hP : Admissible P) (c : Coord m) (hF : rest c ≤ F)
    {s t : Trial m × Z → ℝ} (hs : Measurable[F.prod mZ] s) (ht : Measurable[F.prod mZ] t) :
    MeasurableSet[F.prod mZ] ((fun p => put c p.1 (s p) (t p)) ⁻¹' hit P m) := by
  let _ : MeasurableSpace (Trial m) := F
  have hd (j : Coord m) (hj : j ≠ c) : Measurable (data j) :=
    Measurable.of_comap_le (le_trans (show block j ≤ rest c from
      le_iSup_of_le j (le_iSup_of_le hj le_rfl)) hF)
  have hK := (hP.body_closed m).measurableSet
  refine (hK.preimage (f := fun p : Trial m × Z => Function.update p.1.1.1 c (s p + t p))
    (Measurable.of_eval fun j => ?_)).inter
    (hK.preimage (f := fun p : Trial m × Z => Function.update p.1.1.2 c (s p - t p))
    (Measurable.of_eval fun j => ?_))
  · by_cases hj : j = c
    · simp only [hj, Function.update_self]
      exact hs.add ht
    · simpa [hj, data, Function.comp_def] using (hd j hj).fst.fst.comp
        (measurable_fst : Measurable (Prod.fst (α := Trial m) (β := Z)))
  · by_cases hj : j = c
    · simp only [hj, Function.update_self]
      exact hs.sub ht
    · simpa [hj, data, Function.comp_def] using (hd j hj).fst.snd.comp
        (measurable_fst : Measurable (Prod.fst (α := Trial m) (β := Z)))

/-- A uniform scalar average over the positive reference interval. -/
private lemma integral_unif (hR : 0 < R) (g : ℝ → ℝ) :
    (∫ z, g z ∂unif R) = (∫ z in Icc (-R) R, g z) / (2 * R) := by
  rw [unif, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real,
    Real.volume_real_Icc, max_eq_left (by linarith : 0 ≤ R - -R), smul_eq_mul,
    show R - -R = 2 * R by ring, div_eq_mul_inv, mul_comm]

/-- When both widths fit inside the reference interval, the whole
half-difference slice fits too, so its probability is its half-length over `R`. -/
private lemma slice_unif (hR : 0 < R) {b b' : ℝ} (hb : b ≤ R) (hb' : b' ≤ R) (s : ℝ) :
    (∫ t, {z : ℝ | |s + z| ≤ b ∧ |s - z| ≤ b'}.indicator (fun _ => (1 : ℝ)) t ∂unif R) =
      Scalar.ℓ b b' s / R := by
  let S := {z : ℝ | |s + z| ≤ b ∧ |s - z| ≤ b'}
  have hS : MeasurableSet S := by
    rw [show S = _ from PairSlice.slice_eq_Icc b b' s]
    exact measurableSet_Icc
  have hsub : S ⊆ Icc (-R) R := by
    rintro t ⟨h₁, h₂⟩
    obtain ⟨hl, hu⟩ := abs_le.mp h₁
    obtain ⟨hk, hv⟩ := abs_le.mp h₂
    constructor <;> linarith
  rw [integral_unif hR, integral_indicator_const (1 : ℝ) hS, smul_eq_mul, mul_one,
    measureReal_def, Measure.restrict_apply hS,
    inter_eq_self_of_subset_left hsub, ← PairSlice.half_length, measureReal_def]
  ring

/-- A feasible pair permits the full two endpoint intervals on this coordinate. -/
private lemma hit_iff (hP : Admissible P) (c : Coord m) {x : Trial m} (hx : x ∈ hit P m)
    (s t : ℝ) :
    put c x s t ∈ hit P m ↔ |s + t| ≤ permitted P c.1 x.1.1 ∧
      |s - t| ≤ permitted P c.1 x.1.2 :=
  and_congr (mem_replace hP hx.1 c _) (mem_replace hP hx.2 c _)

private lemma width_bound (hP : Admissible P) (hr : allowed P R)
    {x : Point m} (hx : x ∈ body P m) (i : Fin k) : permitted P i x ≤ R := by
  simpa only [permitted, Function.update_self] using hr _ (hP.width_mem hx i) i

/-- On a body pair, integrating the hidden half-difference gives the normalized slice. -/
private lemma integral_put (hP : Admissible P) (hR : 0 < R) (hr : allowed P R)
    (c : Coord m) {x : Trial m} (hx : x ∈ hit P m) (s : ℝ) :
    (∫ t, (hit P m).indicator (fun _ => (1 : ℝ)) (put c x s t) ∂unif R) =
      Scalar.ℓ (permitted P c.1 x.1.1) (permitted P c.1 x.1.2) s / R := by
  rw [← slice_unif hR (width_bound hP hr hx.1 c.1) (width_bound hP hr hx.2 c.1)]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : put c x s t ∈ hit P m
  · rw [indicator_of_mem ht, indicator_of_mem ((hit_iff hP c hx s t).mp ht)]
  · rw [indicator_of_notMem ht, indicator_of_notMem (mt (hit_iff hP c hx s t).mpr ht)]

/-- For positive enclosed widths, the remaining scalar average is given
by the full trapezoid area divided by twice the squared reference radius. -/
private lemma integral_slice (hR : 0 < R) {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b')
    (h₁ : b ≤ R) (h₂ : b' ≤ R) :
    (∫ s, Scalar.ℓ b b' s / R ∂unif R) = b * b' / (2 * R^2) := by
  have hs : ∫ s in Icc (-R) R, Scalar.ℓ b b' s = ∫ s, Scalar.ℓ b b' s := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s h
    have hle : R ≤ |s| := le_of_not_gt fun hlt => h (abs_le.mp hlt.le)
    exact posPart_eq_zero.mpr (sub_nonpos.mpr (le_trans
      (by unfold Scalar.R; linarith : Scalar.R b b' ≤ R) (hle.trans (le_max_left _ _))))
  rw [integral_unif hR, integral_div, hs, Scalar.integral_ℓ hb hb']
  ring

private lemma ae_hit (h : Budget.Conditioning (ref m R) (base P m) (hit P m)) :
    ∀ᵐ x ∂base P m, x ∈ hit P m := by
  rw [← Measure.ae_ennreal_smul_measure_eq h.pos.ne' (base P m), ← h.restrict]
  exact ae_restrict_mem h.measurable

private lemma ae_widths (hP : Admissible P) (hm : ∀ i, 0 < m i) (c : Coord m) :
    ∀ᵐ x ∂base P m, 0 < permitted P c.1 x.1.1 ∧ 0 < permitted P c.1 x.1.2 := by
  let := aux_finite m
  let := hP.uniform_probability hm
  have hp := Independent.ae_permitted_pos (m := m) hP (hm c.1)
  have hpair : ∀ᵐ p ∂(uniform (body P m)).prod (uniform (body P m)),
      0 < permitted P c.1 p.1 ∧ 0 < permitted P c.1 p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hp).and (Measure.quasiMeasurePreserving_snd.ae hp)
  exact (Measure.quasiMeasurePreserving_fst (ν := aux m)).ae hpair

variable [IsProbabilityMeasure (ref m R)]

/-- Assume admissibility `hP`, a positive enclosing radius `hR`, `hr`, and the
conditioning identity `h`. Given the outside data and scalar reading, the
reference hit probability equals the slice fraction almost surely under `base`. -/
theorem cond_hit_rest_seen (hP : Admissible P) (hR : 0 < R) (hr : allowed P R)
    (h : Budget.Conditioning (ref m R) (base P m) (hit P m)) (c : Coord m) :
    (ref m R)⟦hit P m | rest c ⊔ seen c⟧ =ᵐ[base P m] fun x =>
      Scalar.ℓ (permitted P c.1 x.1.1) (permitted P c.1 x.1.2) (mid x.1 c) / R := by
  let := unif_prob hR
  have hfix := sup_le (stable_rest c (fun p : Trial m × ℝ => mid p.1.1 c) Prod.snd)
    (stable_seen c)
  have hm : Measurable[rest c ⊔ seen c] (MidReference.read c) :=
    Measurable.of_comap_le le_sup_right
  have hc := cond_refresh h.measurable (sup_le (rest_le c) (seen_le c)) hfix
    (put_seen_ref hR c) (measurable_hit_put hP c le_sup_left
      (s := fun p : Trial m × ℝ => mid p.1.1 c) (t := Prod.snd)
      (by
        let _ : MeasurableSpace (Trial m) := rest c ⊔ seen c
        exact hm.fst.comp measurable_fst)
      (by
        let _ : MeasurableSpace (Trial m) := rest c ⊔ seen c
        exact measurable_snd))
  filter_upwards [hc.filter_mono h.ac.ae_le, ae_hit h] with x hx hxA
  exact hx.trans (integral_put hP hR hr c hxA _)

/-- Assume admissibility `hP`, positive block sizes `hm`, a positive enclosing
radius `hR`, `hr`, and the conditioning identity `h`. Given the outside data,
the reference hit probability equals the product of the permitted widths
divided by `2 * R^2` almost surely under `base`. -/
theorem cond_hit_rest (hP : Admissible P) (hm : ∀ i, 0 < m i) (hR : 0 < R)
    (hr : allowed P R) (h : Budget.Conditioning (ref m R) (base P m) (hit P m))
    (c : Coord m) :
    (ref m R)⟦hit P m | rest c⟧ =ᵐ[base P m] fun x =>
      permitted P c.1 x.1.1 * permitted P c.1 x.1.2 / (2 * R^2) := by
  let := unif_prob hR
  have hfix := stable_rest c (fun p : Trial m × ℝ × ℝ => p.2.1) (fun p => p.2.2)
  have hc := cond_refresh h.measurable (rest_le c) hfix (put_ref hR c)
    (measurable_hit_put hP c le_rfl (s := fun p : Trial m × ℝ × ℝ => p.2.1)
      (t := fun p => p.2.2)
      (by
        let _ : MeasurableSpace (Trial m) := rest c
        exact measurable_snd.fst)
      (by
        let _ : MeasurableSpace (Trial m) := rest c
        exact measurable_snd.snd))
  have ha : Integrable ((hit P m).indicator (fun _ => (1 : ℝ))) (ref m R) :=
    (integrable_const _).indicator h.measurable
  have hint := ((put_ref hR c).integrable_comp_of_integrable ha).prod_right_ae
  filter_upwards [hc.filter_mono h.ac.ae_le, ae_hit h, ae_widths hP hm c,
    hint.filter_mono h.ac.ae_le] with x hx hxA hb hi
  refine hx.trans ?_
  simp only [Function.comp_apply] at hi
  rw [integral_prod _ hi, ← integral_slice hR hb.1 hb.2
    (width_bound hP hr hxA.1 c.1) (width_bound hP hr hxA.2 c.1)]
  exact integral_congr_ae (ae_of_all _ fun s => integral_put hP hR hr c hxA s)

end BlockMax.MidLocal
