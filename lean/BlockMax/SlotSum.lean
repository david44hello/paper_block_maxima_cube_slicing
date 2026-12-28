-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Exponential
public import BlockMax.Retain

@[expose] public section
noncomputable section

namespace BlockMax.SlotSum

open MeasureTheory Exponential

/-- For an injective rank, the drops of any set function along successive
prefixes sum to its value at the empty set minus its value at the full set. -/
theorem sum_ordered_drops {α β G : Type*} [Fintype α] [LinearOrder β] [AddCommGroup G]
    (rank : α → β) (hinj : Function.Injective rank) (R : Set α → G) :
    (∑ x, let s : Set α := {y | rank y < rank x}
          R s - R (insert x s)) = R ∅ - R Set.univ := by
  classical
  let drop (x : α) := R {y | rank y < rank x} - R (insert x {y | rank y < rank x})
  have aux (s : Finset α) (hclosed : ∀ x ∈ s, ∀ y, rank y < rank x → y ∈ s) :
      ∑ x ∈ s, drop x = R ∅ - R ↑s := by
    induction s using Finset.induction_on_max_value rank with
    | empty => simp
    | insert x s hx hmax ih =>
      have hlt (y) (hy : y ∈ s) : rank y < rank x :=
        (hmax y hy).lt_of_ne fun he => hx (hinj he ▸ hy)
      have hmem (y) (hy : rank y < rank x) : y ∈ s := by
        have hym := hclosed x (Finset.mem_insert_self x s) y hy
        exact (Finset.mem_insert.mp hym).resolve_left fun he => hy.ne (congrArg rank he)
      have hpred : {y | rank y < rank x} = (↑s : Set α) :=
        Set.ext fun y => ⟨hmem y, hlt y⟩
      have hdown : ∀ y ∈ s, ∀ z, rank z < rank y → z ∈ s :=
        fun y hy z hz => hmem z (hz.trans (hlt y hy))
      rw [Finset.sum_insert hx, ih hdown, Finset.coe_insert]
      dsimp only [drop]
      rw [hpred]
      abel
  simpa only [Finset.coe_univ] using aux Finset.univ (fun _ _ y _ => Finset.mem_univ y)

variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)}

/-- Rank each slot by batch, block and position within the block. -/
def slotRank (t : Slot m) : ℕ ×ₗ Fin k ×ₗ ℕ :=
  toLex (t.2.1.val, toLex (t.1, t.2.2.val))

/-- Equal ranks identify the block and both finite indices of a slot. -/
theorem slotRank_injective (m : Fin k → ℕ) : Function.Injective (slotRank (m := m)) := by
  rintro ⟨i, j, a⟩ ⟨i', j', a'⟩ h
  obtain ⟨hj, hi⟩ := Prod.mk.inj (toLex.injective h)
  obtain ⟨rfl, ha⟩ := Prod.mk.inj (toLex.injective hi)
  rw [show j = j' from Fin.ext hj, show a = a' from Fin.ext ha]

/-- The strict rank comparison is exactly the experiment's observation order. -/
theorem slotRank_lt_iff (t u : Slot m) :
    slotRank t < slotRank u ↔ before u.1 u.2.1.val u.2.2.val t := by
  simp only [slotRank, Prod.Lex.toLex_lt_toLex, before]

/-- For any potential on sets of slots, all drops in the order of `before` telescope. -/
theorem sum_slot_drops (R : Set (Slot m) → ℝ) :
    (∑ u : Slot m, let s : Set (Slot m) := {t | before u.1 u.2.1.val u.2.2.val t}
                   R s - R (insert u s)) = R ∅ - R Set.univ := by
  simpa only [slotRank_lt_iff] using sum_ordered_drops slotRank (slotRank_injective m) R

/-- Extending every block to the full batch count adds only nonnegative
conditional variances. -/
theorem sum_contribution_le_full (P : Set (Radii k)) (m : Fin k → ℕ) :
    (∑ i, ∑ j ∈ Finset.range (count (m i)), ∑ a ∈ Finset.range (size (m i)),
      contribution P m i j a) ≤
    ∑ t : Slot m, contribution P m t.1 t.2.1.val t.2.2.val := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fintype.sum_prod_type]
  have hi : count (m i) ≤ batches m :=
    Finset.le_sup (f := fun l => count (m l)) (Finset.mem_univ i)
  calc
    _ ≤ ∑ j ∈ Finset.range (batches m), ∑ a ∈ Finset.range (size (m i)),
        contribution P m i j a := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) fun j _ _ => ?_
      refine Finset.sum_nonneg fun a _ => ?_
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (integral_nonneg_of_ae (Retain.condVar_nonneg (law P m) (past P m i j a)
          (chance P i j a)))
    _ = _ := by simp only [Finset.sum_range]

/-- A nonnegative terminal potential and a drop covering each slot's
contribution bound the selected sum by `R ∅`. -/
theorem sum_contribution_le (R : Set (Slot m) → ℝ) (hend : 0 ≤ R Set.univ)
    (hstep : ∀ i, ∀ j : Fin (batches m), ∀ a : Fin (size (m i)),
      let s : Set (Slot m) := {t | before i j.val a.val t}
      contribution P m i j.val a.val ≤ R s - R (insert (⟨i, j, a⟩ : Slot m) s)) :
    (∑ i, ∑ j ∈ Finset.range (count (m i)), ∑ a ∈ Finset.range (size (m i)),
      contribution P m i j a) ≤ R ∅ := by
  refine (sum_contribution_le_full P m).trans ?_
  refine le_trans ?_ (sub_le_self (R ∅) hend)
  rw [← sum_slot_drops R]
  exact Finset.sum_le_sum fun ⟨i, j, a⟩ _ => hstep i j a

end BlockMax.SlotSum
