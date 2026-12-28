-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Definitions

@[expose] public section
noncomputable section
namespace BlockMax.Truncation

/-- The two nonnegative radii are capped at `1 + δ` and their sum at two. -/
def region (δ : ℝ) : Set (Radii 2) :=
  {r | 0 ≤ r ∧ (∀ i, r i ≤ 1 + δ) ∧ r 0 + r 1 ≤ 2}

variable {δ : ℝ}

/-- For `0 < δ < 1/8`, the truncated square is admissible. -/
theorem admissible (hδ : 0 < δ) (_hδ' : δ < 1 / 8) : Admissible (region δ) := by
  let coord (i : Fin 2) : Radii 2 →ₗ[ℝ] ℝ := LinearMap.proj i
  let L := coord 0 + coord 1
  have he : region δ = Set.Icc (0 : Radii 2) (fun _ => 1 + δ) ∩ {r | L r ≤ 2} := by
    ext r
    exact and_assoc.symm
  refine ⟨?_, ?_, ?_, fun _ hr => hr.1, ?_⟩
  · rw [he]
    exact isCompact_Icc.inter_right (isClosed_le L.continuous_of_finiteDimensional continuous_const)
  · rw [he]
    exact (convex_Icc _ _).inter (convex_halfSpace_le L.isLinear 2)
  · let U : Set (Radii 2) := Set.univ.pi (fun _ => Set.Ioo 0 1)
    have hopen : IsOpen U := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
    have hsub : U ⊆ region δ := by
      intro r hr
      have h (i : Fin 2) : 0 < r i ∧ r i < 1 := hr i (Set.mem_univ i)
      exact ⟨fun i => (h i).1.le, fun i => (h i).2.le.trans (le_add_of_nonneg_right hδ.le),
        by linarith [(h 0).2, (h 1).2]⟩
    refine ⟨fun _ => 1 / 2, interior_maximal hsub hopen ?_⟩
    intro i _
    norm_num
  · intro r hr s hs hsr
    exact ⟨hs, fun i => (hsr i).trans (hr.2.1 i),
      (add_le_add (hsr 0) (hsr 1)).trans hr.2.2⟩

/-- For `0 < δ < 1/8`, the all-ones vector maximizes the product of the radii. -/
theorem atOne (hδ : 0 < δ) (_hδ' : δ < 1 / 8) : AtOne (region δ) := by
  refine ⟨⟨zero_le_one, fun _ => le_add_of_nonneg_right hδ.le, by norm_num⟩, ?_⟩
  rintro r ⟨hn, _, hs⟩
  rw [Fin.prod_univ_two]
  have hsum : 0 ≤ r 0 + r 1 := add_nonneg (hn 0) (hn 1)
  nlinarith [sq_nonneg (r 0 - r 1), mul_self_le_mul_self hsum hs]

/-- For `0 < δ < 1/8`, the region is the convex hull of the five corners of the cut square. -/
theorem polytope (hδ : 0 < δ) (hδ' : δ < 1 / 8) : Polytope (region δ) := by
  classical
  let a := 1 + δ
  let b := 1 - δ
  let S : Finset (Radii 2) := {![0, 0], ![a, 0], ![a, b], ![b, a], ![0, a]}
  let H := convexHull ℝ (S : Set (Radii 2))
  have hH : Convex ℝ H := convex_convexHull ℝ _
  have hb : 0 ≤ b := by unfold b; linarith
  have hba : b ≤ a := by unfold a b; linarith
  have hab : a + b = 2 := by unfold a b; ring
  refine ⟨S, Set.Subset.antisymm ?_ (convexHull_min ?_ (admissible hδ hδ').convex)⟩
  · have hS : (S : Set (Radii 2)) ⊆ H := subset_convexHull ℝ _
    have h00 : ![0, 0] ∈ H := by apply hS; simp [S]
    have ha0 : ![a, 0] ∈ H := by apply hS; simp [S]
    have hab' : ![a, b] ∈ H := by apply hS; simp [S]
    have hba' : ![b, a] ∈ H := by apply hS; simp [S]
    have h0a : ![0, a] ∈ H := by apply hS; simp [S]
    have horizontal {x y u v : ℝ} (hu : ![u, y] ∈ H) (hv : ![v, y] ∈ H)
        (hl : u ≤ x) (hr : x ≤ v) : ![x, y] ∈ H := by
      apply hH.segment_subset hu hv
      obtain ⟨s, t, hs, ht, hst, hx⟩ : x ∈ segment ℝ u v := by
        rw [segment_eq_Icc (hl.trans hr)]
        exact ⟨hl, hr⟩
      refine ⟨s, t, hs, ht, hst, ?_⟩
      ext i
      fin_cases i
      · exact hx
      · change s * y + t * y = y
        rw [← add_mul, hst, one_mul]
    have vertical {x y u v : ℝ} (hu : ![x, u] ∈ H) (hv : ![x, v] ∈ H)
        (hl : u ≤ y) (hr : y ≤ v) : ![x, y] ∈ H := by
      apply hH.segment_subset hu hv
      obtain ⟨s, t, hs, ht, hst, hy⟩ : y ∈ segment ℝ u v := by
        rw [segment_eq_Icc (hl.trans hr)]
        exact ⟨hl, hr⟩
      refine ⟨s, t, hs, ht, hst, ?_⟩
      ext i
      fin_cases i
      · change s * x + t * x = x
        rw [← add_mul, hst, one_mul]
      · exact hy
    rintro r ⟨hn, hu, hsum⟩
    change r ∈ H
    rw [show r = ![r 0, r 1] by ext i; fin_cases i <;> rfl]
    have hbase := horizontal h00 ha0 (hn 0) (hu 0)
    have hmid := horizontal (vertical h00 h0a hb hba) hab' (hn 0) (hu 0)
    -- The rectangles of height b and of width b.
    rcases le_total (r 1) b with hy | hy
    · exact vertical hbase hmid (hn 1) hy
    rcases le_total (r 0) b with hx | hx
    · exact vertical hbase (horizontal h0a hba' (hn 0) hx) (hn 1) (hu 1)
    -- In the remaining triangle the top endpoint is on the sloping edge.
    have hedge : ![r 0, 2 - r 0] ∈ H := by
      apply hH.segment_subset hba' hab'
      obtain ⟨s, t, hs, ht, hst, he⟩ : r 0 ∈ segment ℝ b a := by
        rw [segment_eq_Icc hba]
        exact ⟨hx, hu 0⟩
      refine ⟨s, t, hs, ht, hst, ?_⟩
      ext i
      fin_cases i
      · exact he
      · change s * a + t * b = 2 - r 0
        change s * b + t * a = r 0 at he
        linear_combination (s + t) * hab + 2 * hst - he
    exact vertical hmid hedge hy (by linarith)
  · intro r hr
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      simp [region, Pi.le_def, Fin.forall_fin_two, a, b] <;> grind

/-- For `0 < δ < 1/8`, the face at sum two spans one direction about the all-ones vector. -/
theorem face_dim (hδ : 0 < δ) (hδ' : δ < 1 / 8) : faceDim (region δ) = 1 := by
  let d : Radii 2 := ![1, -1]
  let D := (fun r : Radii 2 => r - 1) '' {r ∈ region δ | ∑ i, r i = ((2 : ℕ) : ℝ)}
  have hspan : Submodule.span ℝ D = Submodule.span ℝ {d} := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨r, ⟨_, hs⟩, rfl⟩
      rw [Fin.sum_univ_two, Nat.cast_ofNat] at hs
      refine Submodule.mem_span_singleton.mpr ⟨r 0 - 1, ?_⟩
      ext i
      fin_cases i <;> simp [d]
      linarith
    · apply (Submodule.span_singleton_le_iff_mem d _).mpr
      apply ((Submodule.span ℝ D).smul_mem_iff hδ.ne').mp
      apply Submodule.subset_span
      refine ⟨![1 + δ, 1 - δ], ⟨?_, ?_⟩, ?_⟩
      · simp [region, Pi.le_def, Fin.forall_fin_two]
        grind
      · rw [Fin.sum_univ_two]
        simp
        ring
      · ext i
        fin_cases i <;> simp [d]
  have hd : d ≠ 0 := fun h => one_ne_zero (congrFun h 0 : (1 : ℝ) = 0)
  change Module.finrank ℝ (Submodule.span ℝ D) = 1
  rw [hspan]
  exact finrank_span_singleton hd

end BlockMax.Truncation
