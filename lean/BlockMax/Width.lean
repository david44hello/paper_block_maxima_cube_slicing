-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Body

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace BlockMax
variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ} {r : Radii k}
namespace Admissible

lemma upper (hP : Admissible P) (i : Fin k) :
    ∃ C : ℝ, ∀ r ∈ P, r i ≤ C := by
  obtain ⟨C,hC⟩ := (hP.compact.image (continuous_apply i)).bddAbove
  exact ⟨C,fun r hr => hC ⟨r,hr,rfl⟩⟩

lemma bounded_fiber (hP : Admissible P) (i : Fin k) (r : Radii k) :
    BddAbove {u | Function.update r i u ∈ P} := by
  obtain ⟨C,hC⟩ := hP.upper i
  exact ⟨C,fun u hu => by simpa using hC (Function.update r i u) hu⟩

lemma width_mem (hP : Admissible P) (hr : r ∈ P) (i : Fin k) :
    Function.update r i (width P i r) ∈ P := by
  have hc : IsClosed {u | Function.update r i u ∈ P} :=
    hP.compact.isClosed.preimage (continuous_const.update i continuous_id)
  exact hc.csSup_mem ⟨r i, by simpa using hr⟩ (hP.bounded_fiber i r)

lemma le_width (hP : Admissible P) (hr : r ∈ P) (i : Fin k) :
    r i ≤ width P i r :=
  le_csSup (hP.bounded_fiber i r) (by simpa using hr)

lemma fiber_iff (hP : Admissible P) (hr : r ∈ P) (i : Fin k) (u : ℝ) :
    Function.update r i u ∈ P ↔ u ∈ Icc 0 (width P i r) := by
  constructor
  · intro hu
    exact ⟨by simpa using hP.nonneg _ hu i, le_csSup (hP.bounded_fiber i r) hu⟩
  · rintro ⟨hu,hw⟩
    apply hP.down _ (hP.width_mem hr i)
    · intro j
      by_cases h : j = i
      · subst j; simpa using hu
      · simpa [Function.update_of_ne h] using hP.nonneg _ hr j
    · intro j
      by_cases h : j = i
      · subst j; simpa using hw
      · simp [Function.update_of_ne h]

lemma ae_body (hP : Admissible P) (m : Fin k → ℕ) :
    ∀ᵐ x ∂uniform (body P m), x ∈ body P m :=
  Measure.ae_smul_measure (ae_restrict_mem (hP.body_closed m).measurableSet) _

lemma measurable_width_indicator (hP : Admissible P) (i : Fin k) :
    Measurable (P.indicator (width P i)) := by
  apply measurable_of_Ici
  intro t
  by_cases ht : 0 < t
  · have he : P.indicator (width P i) ⁻¹' Ici t =
        P ∩ (fun r => Function.update r i t) ⁻¹' P := by
      ext r
      by_cases hr : r ∈ P
      · simp [hr,hP.fiber_iff hr i,ht.le]
      · simp [hr,not_le.mpr ht]
    rw [he]
    exact (hP.compact.isClosed.inter
      (hP.compact.isClosed.preimage (continuous_id.update i continuous_const))).measurableSet
  · suffices P.indicator (width P i) ⁻¹' Ici t = univ by rw [this]; exact MeasurableSet.univ
    apply eq_univ_of_forall
    intro r
    change t ≤ P.indicator (width P i) r
    by_cases hr : r ∈ P
    · rw [indicator_of_mem hr]
      exact (le_of_not_gt ht).trans ((hP.nonneg r hr i).trans (hP.le_width hr i))
    · simpa [hr] using le_of_not_gt ht

lemma permitted_memLp (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    MemLp (permitted P i) 2 (uniform (body P m)) := by
  let _ := hP.uniform_probability hm
  have hm' : AEStronglyMeasurable (permitted P i) (uniform (body P m)) := by
    apply ((hP.measurable_width_indicator i).comp
      (continuous_radius (m := m)).measurable).aestronglyMeasurable.congr
    filter_upwards [hP.ae_body m] with x hx
    exact indicator_of_mem (show radius x ∈ P from hx) _
  obtain ⟨C,hC⟩ := hP.upper i
  apply MemLp.of_bound hm' C
  filter_upwards [hP.ae_body m] with x hx
  have hr : radius x ∈ P := hx
  have h0 : 0 ≤ width P i (radius x) := (radius_nonneg x i).trans (hP.le_width hr i)
  rw [permitted, Real.norm_of_nonneg h0]
  simpa using hC _ (hP.width_mem hr i)

lemma widthVar_nonneg (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) :
    0 ≤ widthVar P m i := integral_nonneg fun _ => sq_nonneg _

lemma zero_var_ae (hP : Admissible P) (hm : ∀ i, 0 < m i) {i : Fin k}
    (hv : widthVar P m i = 0) :
    ∀ᵐ x ∂uniform (body P m), permitted P i x = meanWidth P m i := by
  let _ := hP.uniform_probability hm
  have hi := ((hP.permitted_memLp hm i).sub (memLp_const (meanWidth P m i))).integrable_sq
  have h := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hv
  filter_upwards [h] with x hx
  change (permitted P i x - meanWidth P m i)^2 = 0 at hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

end Admissible
end BlockMax
