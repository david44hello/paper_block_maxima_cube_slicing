-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Definitions
public import BlockMax.Level

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace BlockMax
variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

lemma continuous_radius : Continuous (radius (m := m)) := by
  exact continuous_pi fun i => (continuous_pi fun j => continuous_apply (⟨i,j⟩ : Coord m)).norm

lemma radius_nonneg (x : Point m) : 0 ≤ radius x := fun _ => norm_nonneg _

lemma radius_lift (hm : ∀ i, 0 < m i) {r : Radii k} (hr : 0 ≤ r) :
    radius (m := m) (fun p => r p.1) = r := by
  ext i
  let : Nonempty (Fin (m i)) := ⟨⟨0, hm i⟩⟩
  change ‖fun _ : Fin (m i) => r i‖ = r i
  rw [pi_norm_const, Real.norm_of_nonneg (hr i)]

lemma Admissible.body_closed (hP : Admissible P) (m : Fin k → ℕ) :
    IsClosed (body P m) := hP.compact.isClosed.preimage continuous_radius

lemma Admissible.body_compact (hP : Admissible P) (m : Fin k → ℕ) :
    IsCompact (body P m) := by
  obtain ⟨C, hC⟩ := hP.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  apply (isCompact_closedBall (0 : Point m) C).of_isClosed_subset (hP.body_closed m)
  intro x hx
  have h : ‖radius x‖ ≤ C := hC _ hx
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).2 ?_
  rintro ⟨i,j⟩
  have hi : radius x i ≤ C := by
    rw [← Real.norm_of_nonneg (show 0 ≤ radius x i from radius_nonneg x i)]
    exact (norm_le_pi_norm (radius x) i).trans h
  exact (norm_le_pi_norm (fun a : Fin (m i) => x ⟨i,a⟩) j).trans hi

lemma Admissible.body_convex (hP : Admissible P) (m : Fin k → ℕ) :
    Convex ℝ (body P m) := by
  intro x hx y hy a b ha hb hab
  apply hP.down _ (hP.convex hx hy ha hb hab) _ (radius_nonneg _)
  intro i
  let u := fun j : Fin (m i) => x ⟨i,j⟩
  let w := fun j : Fin (m i) => y ⟨i,j⟩
  change ‖a • u + b • w‖ ≤ a * ‖u‖ + b * ‖w‖
  simpa only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
    norm_add_le (a • u) (b • w)

lemma Admissible.body_interior (hP : Admissible P) (hm : ∀ i, 0 < m i) :
    (_root_.interior (body P m)).Nonempty := by
  obtain ⟨r, hr⟩ := hP.interior
  refine ⟨fun p => r p.1, mem_interior_iff_mem_nhds.mpr ?_⟩
  apply continuous_radius.continuousAt.preimage_mem_nhds
  rw [radius_lift hm (hP.nonneg r (interior_subset hr))]
  exact mem_interior_iff_mem_nhds.mp hr

lemma Admissible.volume_pos (hP : Admissible P) (hm : ∀ i, 0 < m i) :
    0 < volume (body P m) :=
  (isOpen_interior.measure_pos volume (hP.body_interior hm)).trans_le (measure_mono interior_subset)

lemma Admissible.uniform_probability (hP : Admissible P) (hm : ∀ i, 0 < m i) :
    IsProbabilityMeasure (uniform (body P m)) := by
  constructor
  rw [uniform, smul_apply, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, smul_eq_mul, ENNReal.inv_mul_cancel (hP.volume_pos hm).ne'
      (hP.body_compact m).measure_lt_top.ne]

/-- The uniform law sees every relatively open neighborhood, including at a boundary point. -/
theorem Admissible.support (hP : Admissible P) (hm : ∀ i, 0 < m i)
    {F : Set (Point m)} (hc : IsClosed F) (ha : ∀ᵐ x ∂uniform (body P m), x ∈ F) :
    body P m ⊆ F := by
  have hsub : _root_.interior (body P m) ⊆ F := by
    have hne : (volume (body P m))⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (hP.body_compact m).measure_lt_top.ne
    have hr : ∀ᵐ x ∂volume.restrict (body P m), x ∈ F :=
      (Measure.ae_ennreal_smul_measure_iff hne).mp ha
    have hn : volume (Fᶜ ∩ body P m) = 0 := by
      rw [← Measure.restrict_apply hc.measurableSet.compl]
      exact ae_iff.mp hr
    have hz := (hc.isOpen_compl.inter (isOpen_interior (s := body P m))).eq_empty_of_measure_zero
      (measure_mono_null (inter_subset_inter_right _ interior_subset) hn)
    intro x hx
    by_contra h
    exact Set.notMem_empty x (hz ▸ (show x ∈ Fᶜ ∩ _root_.interior (body P m) from ⟨h,hx⟩))
  have h := closure_minimal hsub hc
  rw [(hP.body_convex m).closure_interior_eq_closure_of_nonempty_interior
    (hP.body_interior hm)] at h
  exact subset_closure.trans h

end BlockMax
