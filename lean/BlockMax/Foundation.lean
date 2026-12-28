-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Definitions

@[expose] public section
noncomputable section
namespace BlockMax.Foundation

/-- The unit box of radii. -/
def unitBox (k : ℕ) : Set (Radii k) := Set.Icc 0 1

/-- The unit box is admissible in every dimension. -/
theorem unitBox_admissible (k : ℕ) : Admissible (unitBox k) := by
  unfold unitBox
  refine ⟨isCompact_Icc, convex_Icc _ _, ?_, fun _ hr => hr.1,
    fun _ hr _ hs hsr => ⟨hs, hsr.trans hr.2⟩⟩
  refine ⟨fun _ => 1 / 2, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact pi_Icc_mem_nhds' (fun _ => one_half_pos) (fun _ => one_half_lt_one)

/-- The unit box has strictly positive side lengths. -/
theorem unitBox_box (k : ℕ) : Box (unitBox k) :=
  ⟨1, fun _ => zero_lt_one, rfl⟩

/-- The all-ones vector maximizes the product on the unit box. -/
theorem unitBox_atOne (k : ℕ) : AtOne (unitBox k) := by
  refine ⟨⟨fun _ => zero_le_one, le_rfl⟩, ?_⟩
  intro r hr
  exact Finset.prod_le_one₀ (fun i _ => hr.1 i) (fun i _ => hr.2 i)

/-- The nonnegative simplex with total radius at most the dimension. -/
def radiusSimplex (k : ℕ) : Set (Radii k) :=
  {r | 0 ≤ r ∧ ∑ i, r i ≤ (k : ℝ)}

/-- The radius simplex contains the unit box. -/
theorem unitBox_subset_radiusSimplex (k : ℕ) :
    unitBox k ⊆ radiusSimplex k := by
  intro r hr
  refine ⟨hr.1, ?_⟩
  calc
    ∑ i, r i ≤ ∑ _ : Fin k, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => hr.2 i
    _ = (k : ℝ) := by simp

/-- The radius simplex is admissible in every dimension. -/
theorem radiusSimplex_admissible (k : ℕ) :
    Admissible (radiusSimplex k) := by
  refine ⟨?_, ?_, ?_, fun _ hr => hr.1, ?_⟩
  · have hb : IsCompact (Set.Icc (0 : Radii k) (fun _ => (k : ℝ))) :=
      isCompact_Icc
    have hc : Continuous (fun r : Radii k => ∑ i, r i) :=
      continuous_finsetSum _ fun i _ => continuous_apply i
    refine hb.of_isClosed_subset ?_ ?_
    · change IsClosed (Set.Ici (0 : Radii k) ∩
        {r : Radii k | ∑ i, r i ≤ (k : ℝ)})
      exact isClosed_Ici.inter (isClosed_le hc continuous_const)
    · intro r hr
      refine ⟨hr.1, fun i => ?_⟩
      exact (Finset.single_le_sum (f := r) (fun j _ => hr.1 j)
        (Finset.mem_univ i)).trans hr.2
  · have hsum : IsLinearMap ℝ (fun r : Radii k => ∑ i, r i) := by
      constructor
      · intro r s
        simp only [Pi.add_apply, Finset.sum_add_distrib]
      · intro a r
        simp only [Pi.smul_apply, Finset.smul_sum]
    exact (convex_Ici (0 : Radii k)).inter (convex_halfSpace_le hsum (k : ℝ))
  · exact (unitBox_admissible k).interior.mono
      (interior_mono (unitBox_subset_radiusSimplex k))
  · intro r hr s hs hsr
    refine ⟨hs, ?_⟩
    calc
      ∑ i, s i ≤ ∑ i, r i := Finset.sum_le_sum fun i _ => hsr i
      _ ≤ (k : ℝ) := hr.2

/-- AM-GM gives product-maximizer normalization of the radius simplex. -/
theorem radiusSimplex_atOne (k : ℕ) : AtOne (radiusSimplex k) := by
  refine ⟨unitBox_subset_radiusSimplex k (unitBox_atOne k).1, ?_⟩
  intro r hr
  by_cases hk : k = 0
  · subst k
    simp
  have hpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hmean : (∏ i, r i) ^ (k : ℝ)⁻¹ ≤ (∑ i, r i) / (k : ℝ) := by
    simpa using Real.geom_mean_le_arith_mean Finset.univ
      (fun _ : Fin k => (1 : ℝ)) r (fun _ _ => zero_le_one)
      (by simpa using hpos) (fun i _ => hr.1 i)
  refine le_of_not_gt fun h => ?_
  exact (Real.one_lt_rpow h (inv_pos.mpr hpos)).not_ge
    (hmean.trans ((div_le_one hpos).mpr hr.2))

/-- Two distinct coordinates preclude a box representation of the simplex. -/
theorem radiusSimplex_not_box {k : ℕ} (hk : 2 ≤ k) :
    ¬ Box (radiusSimplex k) := by
  rintro ⟨a, ha, hbox⟩
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, hk⟩
  have hij : i ≠ j := by
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)
  have hv : (fun t : Fin k => if t = i then (k : ℝ) else 0) ∈
      radiusSimplex k := by
    refine ⟨fun t => ?_, (Fintype.sum_ite_eq' i (fun _ => (k : ℝ))).le⟩
    change (0 : ℝ) ≤ if t = i then (k : ℝ) else 0
    split
    · exact Nat.cast_nonneg k
    · exact le_rfl
  rw [hbox] at hv
  have hi : (k : ℝ) ≤ a i := by simpa using hv.2 i
  have htop : a ∈ radiusSimplex k := by
    rw [hbox]
    exact ⟨fun t => (ha t).le, le_rfl⟩
  have hpair : a i + a j ≤ ∑ t, a t := by
    rw [← Finset.sum_pair (f := a) hij]
    exact Finset.sum_le_univ_sum_of_nonneg fun t => (ha t).le
  exact (hi.trans_lt (lt_add_of_pos_right _ (ha j))).not_ge
    (hpair.trans htop.2)

/-- Every dimension at least two admits a normalized admissible nonbox. -/
theorem exists_admissible_nonbox {k : ℕ} (hk : 2 ≤ k) :
    ∃ P : Set (Radii k), Admissible P ∧ AtOne P ∧ ¬ Box P :=
  ⟨radiusSimplex k, radiusSimplex_admissible k, radiusSimplex_atOne k,
    radiusSimplex_not_box hk⟩

end BlockMax.Foundation