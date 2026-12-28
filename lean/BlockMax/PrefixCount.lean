-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Fisher
public import BlockMax.PrefixDefs

@[expose] public section
noncomputable section

open Finset
open scoped Classical
namespace BlockMax.PrefixCount
open Symbols PrefixLaw FaceChannel BlockFaces

variable {k : ℕ} {m : Fin k → ℕ}

def clock (t : Coord m) := time (m t.1) t.2

def old (t : Coord m) (i : Fin k) :=
  univ.filter (fun a : Fin (m i) => precedes (⟨i,a⟩ : Coord m) t)

/-- Even with ties, every earlier position has rank within the block no
larger than the current clock times block size divided by the scale count. -/
lemma n_le (t : Coord m) (i : Fin k) :
    ((old t i).card:ℝ) * (scales (m i):ℝ) ≤ clock t * m i := by
  have h0 : 0 ≤ clock t := time_nonneg _ _
  rcases (old t i).eq_empty_or_nonempty with he|hs
  · rw [he,card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨a,ha,hmax⟩ := exists_max_image (old t i) Fin.val hs
  have hp : precedes (⟨i,a⟩ : Coord m) t := (mem_filter.mp ha).2
  have hu : time (m i) a ≤ clock t := hp.elim le_of_lt (fun h => h.1.le)
  have hm : 0 < (m i : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt a.isLt
  have hc : (old t i).card ≤ a.val+1 := by
    rw [← card_range (a.val+1)]
    exact card_le_card_of_injOn Fin.val
      (fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hmax x hx))) (Fin.val_injective.injOn)
  rw [mul_comm]
  refine le_trans ?_ ((div_le_iff₀ hm).mp hu)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)

def expense (d : ℕ) (u s : ℝ) :=
  260 * (u * d) * (s⁻¹)^2 + 2 * ((260 * 4096) * d * (2+s)^2)

private theorem one_block (t : Coord m) (i : Fin k) (D : Labels m) {r s : ℝ}
    (hm : 0 < m i) (hr : 0 < r) (hs : 0 < s) :
    (∑ a ∈ old t i, fisher (m i) (label D.1 ⟨i,a⟩) (label D.2 ⟨i,a⟩) r s) ≤
      expense (m i) (clock t) s := by
  let A := 260 * (scales (m i):ℝ) * (s⁻¹)^2
  let B := (260 * 4096) * (m i : ℝ) * (2+s)^2
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hpt (a : Fin (m i)) :
      fisher (m i) (label D.1 ⟨i,a⟩) (label D.2 ⟨i,a⟩) r s ≤
      A + (if a = (D.1 i).1 then B else 0) + (if a = (D.2 i).1 then B else 0) := by
    have hmax : fisher (m i) (label D.1 ⟨i,a⟩) (label D.2 ⟨i,a⟩) r s ≤ B :=
      exceptional_fisher hm _ _ r hs.le
    by_cases h₁ : a = (D.1 i).1 <;> by_cases h₂ : a = (D.2 i).1
    · rw [ite_eq_left h₁,ite_eq_left h₂]; linarith
    · rw [ite_eq_left h₁,ite_eq_right h₂]; linarith
    · rw [ite_eq_right h₁,ite_eq_left h₂]; linarith
    · simp only [label,ite_eq_right h₁,ite_eq_right h₂,add_zero]
      exact ordinary_fisher (m i) hr hs
  have hsum (j : Fin (m i)) :
      (∑ a ∈ old t i, if a = j then B else 0) ≤ B := by
    rw [sum_ite_eq']
    split
    · exact le_rfl
    · exact hb
  refine le_trans (sum_le_sum (fun a _ => hpt a)) ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  refine le_trans (add_le_add (add_le_add le_rfl (hsum _)) (hsum _)) ?_
  unfold A B expense
  linarith only [mul_le_mul_of_nonneg_right (n_le t i) (sq_nonneg (s⁻¹))]

/-- Sum over the actual prefix and charge at most two endpoint costs per block. -/
theorem prefix_bound (t : Coord m) (D : Labels m) (r s w : Radii k)
    (hm : ∀ i, 0 < m i) (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) :
    (∑ u : Seen t, w u.val.1 ^ 2 * fisher (m u.val.1) (label D.1 u.val)
      (label D.2 u.val) (r u.val.1) (s u.val.1)) ≤
      ∑ i, w i ^ 2 * expense (m i) (clock t) (s i) := by
  let F := fun u : Coord m =>
    w u.1 ^ 2 * fisher (m u.1) (label D.1 u) (label D.2 u) (r u.1) (s u.1)
  have hsub : ∑ u : Seen t, F u.val =
      ∑ u : Coord m, if precedes u t then F u else 0 := by
    rw [← sum_filter]
    exact (sum_subtype _ (fun u => by simp) F).symm
  change (∑ u : Seen t, F u.val) ≤ _
  rw [hsub,Fintype.sum_sigma]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter]
  change (∑ a ∈ old t i, w i ^ 2 *
    fisher (m i) (label D.1 ⟨i,a⟩) (label D.2 ⟨i,a⟩) (r i) (s i)) ≤ _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (one_block t i D (hm i) (hr i) (hs i)) (sq_nonneg _)

end BlockMax.PrefixCount
