-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Definitions

@[expose] public section
noncomputable section
namespace BlockMax.FaceBasis

open Module Submodule

variable {k : ℕ} {P : Set (Radii k)}

/-- Downward closure in `hP` and `1 ∈ P` from `h1` give all negative coordinate directions. -/
theorem span_feasible_eq_top (hP : Admissible P) (h1 : AtOne P) :
    span ℝ {v : Radii k | 1 + v ∈ P} = ⊤ := by
  apply (eq_top_iff_forall_basis_mem (Pi.basisFun ℝ (Fin k))).mpr
  intro i
  rw [Pi.basisFun_apply, ← Submodule.neg_mem_iff]
  apply subset_span
  change (1 : Radii k) + -Pi.single i (1 : ℝ) ∈ P
  rw [← sub_eq_add_neg]
  apply hP.down 1 h1.1
  · apply sub_nonneg.mpr
    intro j
    by_cases h : j = i <;> simp [h]
  · exact sub_le_self _ (Pi.single_nonneg.mpr zero_le_one)

/-- For admissible `P` normalized by `AtOne`, choose feasible directions with the translated
face supported on exactly `faceDim P` basis indices. -/
theorem exists_face_basis (hP : Admissible P) (h1 : AtOne P) :
    ∃ (b : Basis (Fin k) ℝ (Radii k)) (I : Finset (Fin k)),
      I.card = faceDim P ∧
      (∀ i, 1 + b i ∈ P) ∧
      (∀ i ∈ I, ∑ j, b i j = 0) ∧
      ∀ r ∈ P, ∑ j, r j = (k : ℝ) → ∀ i ∉ I, b.repr (r - 1) i = 0 := by
  classical
  let F := (fun r : Radii k => r - 1) '' {r ∈ P | ∑ j, r j = (k : ℝ)}
  let V := {v : Radii k | 1 + v ∈ P}
  -- Choose the independent set inside the translated face so its endpoints are feasible.
  obtain ⟨S, hSF, hspan, hind⟩ := exists_linearIndependent ℝ F
  have hS : LinearIndepOn ℝ id S := hind
  have hSV : S ⊆ V := by
    intro v hv
    obtain ⟨r, ⟨hr, _⟩, rfl⟩ := hSF hv
    change 1 + (r - 1) ∈ P
    rwa [add_sub_cancel]
  have hV : ⊤ ≤ span ℝ V := (span_feasible_eq_top hP h1).ge
  let B := Basis.extendLe hS hSV hV
  let b := B.reindex (B.indexEquiv (Pi.basisFun ℝ (Fin k)))
  have hrange : Set.range b = Set.range B := B.range_reindex _
  have hSb : S ⊆ Set.range b := by
    rw [hrange]
    exact Basis.subset_extendLe hS hSV hV
  have hbV : Set.range b ⊆ V := by
    rw [hrange]
    exact Basis.extendLe_subset hS hSV hV
  -- The preimage of S recovers the face indices after reindexing.
  refine ⟨b, (b ⁻¹' S).toFinset, ?_, fun i => hbV (Set.mem_range_self i), ?_, ?_⟩
  · change _ = finrank ℝ (span ℝ F)
    rw [← hspan, finrank_span_set_eq_ncard hS, ← Set.ncard_eq_toFinset_card']
    exact Set.ncard_preimage_of_injective_subset_range b.injective hSb
  · intro i hi
    have hiS : i ∈ b ⁻¹' S := Set.mem_toFinset.mp hi
    obtain ⟨r, ⟨_, hsum⟩, heq⟩ := hSF hiS
    rw [← heq]
    simp [Finset.sum_sub_distrib, hsum]
  · intro r hr hsum i hi
    have hm : r - 1 ∈ span ℝ (b '' (b ⁻¹' S)) := by
      rw [Set.image_preimage_eq_iff.mpr hSb, hspan]
      exact subset_span ⟨r, ⟨hr, hsum⟩, rfl⟩
    apply Finsupp.notMem_support_iff.mp
    exact fun h => hi (Set.mem_toFinset.mpr (b.mem_span_image.mp hm h))

/-- For admissible `P` with `AtOne` and feasible endpoints `hb`, nonnegative coefficients
of total mass at most one give a point in `P`. The unused mass stays at `1`. -/
theorem lower_rectangle_mem (hP : Admissible P) (h1 : AtOne P)
    {b : Basis (Fin k) ℝ (Radii k)} (hb : ∀ i, 1 + b i ∈ P)
    (x : Radii k) (hx : 0 ≤ x) (hsum : ∑ i, x i ≤ 1) :
    1 + ∑ i, x i • b i ∈ P := by
  let w : Option (Fin k) → ℝ := fun i => i.elim (1 - ∑ j, x j) x
  let z : Option (Fin k) → Radii k := fun i => i.elim 0 b
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    rintro (_ | i) _
    · exact sub_nonneg.mpr hsum
    · exact hx i
  have hw1 : ∑ i, w i = 1 := by
    rw [Fintype.sum_option]
    exact sub_add_cancel _ _
  have hz : ∀ i ∈ Finset.univ, z i ∈ (fun v => 1 + v) ⁻¹' P := by
    rintro (_ | i) _
    · change (1 : Radii k) + 0 ∈ P
      simpa only [add_zero] using h1.1
    · exact hb i
  have hm := (hP.convex.translate_preimage_right 1).sum_mem hw hw1 hz
  simpa [Fintype.sum_option, w, z, Option.elim] using hm

end BlockMax.FaceBasis
