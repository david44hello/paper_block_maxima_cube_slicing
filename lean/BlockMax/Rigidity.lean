-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Width

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
namespace BlockMax
variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ} {r : Radii k}

namespace Admissible

lemma upper_of_ae (hP : Admissible P) (hm : ∀ i, 0 < m i)
    {i : Fin k} {a : ℝ} (h : ∀ᵐ x ∂uniform (body P m), permitted P i x ≤ a)
    (hr : r ∈ P) : r i ≤ a := by
  have hs : body P m ⊆ {x | radius x i ≤ a} := by
    apply hP.support hm (isClosed_le ((continuous_apply i).comp continuous_radius) continuous_const)
    filter_upwards [hP.ae_body m, h] with x hx ha
    exact (hP.le_width (show radius x ∈ P from hx) i).trans ha
  have hl := radius_lift hm (hP.nonneg _ hr)
  have hmem : (fun p => r p.1) ∈ body P m := by
    rw [body, mem_preimage, hl]
    exact hr
  have he : radius (m := m) (fun p => r p.1) i ≤ a := hs hmem
  rwa [hl] at he

theorem meanWidth_pos (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    0 < meanWidth P m i := by
  let _ := hP.uniform_probability hm
  have ha : 0 ≤ᵐ[uniform (body P m)] permitted P i := by
    filter_upwards [hP.ae_body m] with x hx
    exact (radius_nonneg x i).trans (hP.le_width hx i)
  apply lt_of_le_of_ne (integral_nonneg_of_ae ha)
  intro he
  have hi := (hP.permitted_memLp hm i).integrable (by norm_num)
  have hz := (integral_eq_zero_iff_of_nonneg_ae ha hi).mp he.symm
  obtain ⟨a,ha',hpos,_⟩ := Level.exists_pos_prod_max hP.compact hP.interior hP.nonneg
  exact (hpos i).not_ge (hP.upper_of_ae hm hz.le ha')

lemma mean_replace (hP : Admissible P) (hm : ∀ i, 0 < m i)
    {i : Fin k} (hv : widthVar P m i = 0) (hr : r ∈ P) :
    Function.update r i (meanWidth P m i) ∈ P := by
  have hs : body P m ⊆ {x | Function.update (radius x) i (meanWidth P m i) ∈ P} := by
    apply hP.support hm (hP.compact.isClosed.preimage
      (continuous_radius.update i continuous_const))
    filter_upwards [hP.ae_body m,hP.zero_var_ae hm hv] with x hx he
    rw [mem_ofPred_eq, ← he]
    exact hP.width_mem hx i
  have hl := radius_lift hm (hP.nonneg _ hr)
  have hmem : (fun p => r p.1) ∈ body P m := by
    rw [body, mem_preimage, hl]
    exact hr
  have he := hs hmem
  change Function.update (radius (m := m) (fun p => r p.1)) i (meanWidth P m i) ∈ P at he
  rwa [hl] at he

/-- If every normalized permitted radius has zero variance, the closed support
is the full box whose sides are the mean permitted radii. -/
theorem box_of_zero (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (hv : ∀ i, v P m i = 0) : Box P := by
  have hzero (i : Fin k) : widthVar P m i = 0 :=
    (div_eq_zero_iff.mp (hv i)).resolve_right (pow_ne_zero 2 (hP.meanWidth_pos hm i).ne')
  have hu (r) (hr : r ∈ P) : r ≤ meanWidth P m :=
    fun i => hP.upper_of_ae hm ((hP.zero_var_ae hm (hzero i)).mono fun _ he => he.le) hr
  have hmem (s : Finset (Fin k)) : (fun i => if i ∈ s then meanWidth P m i else 0) ∈ P := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx⟩ := hP.interior
      have h := interior_subset hx
      simp only [Finset.notMem_empty, ite_false]
      exact hP.down x h 0 le_rfl (hP.nonneg _ h)
    | @insert i s _ ih =>
      convert hP.mean_replace hm (hzero i) ih using 1
      ext j
      by_cases he : j = i
      · simp [he]
      · simp [he]
  have ht : meanWidth P m ∈ P := by simpa using hmem Finset.univ
  exact ⟨meanWidth P m, hP.meanWidth_pos hm, Set.Subset.antisymm
    (fun r hr => ⟨hP.nonneg r hr, hu r hr⟩)
    (fun r hr => hP.down _ ht r hr.1 hr.2)⟩

lemma v_nonneg (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) : 0 ≤ v P m i :=
  div_nonneg (widthVar_nonneg P m i) (sq_nonneg _)

theorem exists_v_pos (hP : Admissible P) (hm : ∀ i, 0 < m i) (h : ¬Box P) :
    ∃ i, 0 < v P m i := by
  by_contra! hn
  exact h (hP.box_of_zero hm fun i => le_antisymm (hn i) (v_nonneg P m i))

end Admissible
end BlockMax
