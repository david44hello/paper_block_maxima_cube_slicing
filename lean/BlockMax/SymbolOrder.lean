-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.BudgetOrder
public import BlockMax.SlotSum

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace BlockMax.MidReference
open Budget PairLaw Symbols

variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

def rank (t : Coord m) : ℝ ×ₗ Fin k ×ₗ ℕ :=
  toLex (time (m t.1) t.2, toLex (t.1,t.2.val))

theorem rank_injective : Function.Injective (rank (m := m)) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  obtain ⟨_,hi⟩ := Prod.mk.inj (toLex.injective h)
  obtain ⟨rfl,hj⟩ := Prod.mk.inj (toLex.injective hi)
  rw [show j = j' from Fin.ext hj]

theorem rank_lt (t u : Coord m) : rank t < rank u ↔ precedes t u := by
  simp only [rank, Prod.Lex.toLex_lt_toLex, precedes]

@[instance_reducible] def localData (P : Set (Radii k)) (t : Coord m) :=
  MeasurableSpace.comap (symbol P t) inferInstance

@[instance_reducible] def readSet (P : Set (Radii k)) (s : Set (Coord m)) :=
  ⨆ t ∈ s, localData P t

lemma prefix_insert (P : Set (Radii k)) (s : Set (Coord m)) (t : Coord m) :
    readSet P (insert t s) = readSet P s ⊔ localData P t := by
  refine le_antisymm (iSup_le fun u => iSup_le fun hu => ?_)
    (sup_le (iSup_le fun u => iSup_le fun hu =>
      le_iSup_of_le u (le_iSup_of_le (Set.mem_insert_of_mem _ hu) le_rfl))
      (le_iSup_of_le t (le_iSup_of_le (mem_insert _ _) le_rfl)))
  rcases hu with rfl | hu
  · exact le_sup_right
  · apply le_trans _ le_sup_left
    exact le_iSup_of_le u (le_iSup_of_le (show u ∈ s from hu) le_rfl)

theorem past_readSet (P : Set (Radii k)) (t : Coord m) :
    past P t = readSet P {u | precedes u t} := by
  apply le_antisymm
  · apply Measurable.comap_le
    refine @Measurable.of_eval _ _ _ (readSet P {u | precedes u t}) _ _ ?_
    intro u
    unfold history
    split
    · rename_i h
      exact Measurable.of_comap_le (le_iSup_of_le u
        (le_iSup_of_le (show u ∈ {a | precedes a t} from h) le_rfl))
    · exact measurable_const
  · have hh : Measurable[past P t] (history P t) := Measurable.of_comap_le le_rfl
    refine iSup_le fun u => iSup_le fun hu => ?_
    have he : symbol P u = Function.eval u ∘ history P t := by
      funext x
      exact (ite_eq_left (show precedes u t from hu)).symm
    unfold localData
    rw [he]
    exact ((measurable_pi_apply u).comp hh).comap_le

theorem prefix_split (h : ∀ t : Coord m, localData P t ≤ seen t) (s : Set (Coord m)) :
    Split block rest (readSet P s) := by
  intro i
  let Y := readSet P (s \ {i})
  let X := readSet P (s ∩ {i})
  have hX : X ≤ block i := by
    refine iSup_le fun t => iSup_le fun ht => ?_
    have he : t = i := ht.2
    exact (h t).trans ((seen_le t).trans_eq (congrArg block he))
  have hY : Y ≤ rest i := iSup_le fun t => iSup_le fun ht =>
    (h t).trans ((seen_le t).trans (other_le (show t ≠ i from ht.2)))
  refine ⟨X,Y,hX,hY,le_antisymm ?_ ?_⟩
  · refine iSup_le fun t => iSup_le fun ht => ?_
    rcases eq_or_ne t i with he | he
    · apply le_trans _ le_sup_left
      exact le_iSup_of_le t (le_iSup_of_le (show t ∈ s ∩ {i} from ⟨ht,he⟩) le_rfl)
    · apply le_trans _ le_sup_right
      exact le_iSup_of_le t (le_iSup_of_le (show t ∈ s \ {i} from ⟨ht,he⟩) le_rfl)
  · have hmono : ∀ u ⊆ s, readSet P u ≤ readSet P s :=
      fun u hu => iSup_le fun t => iSup_le fun ht =>
        le_iSup_of_le t (le_iSup_of_le (hu ht) le_rfl)
    exact sup_le (hmono _ inter_subset_left) (hmono _ sdiff_subset)

lemma past_rest (h : ∀ t : Coord m, localData P t ≤ seen t) (t : Coord m) :
    past P t ≤ rest t := by
  rw [past_readSet]
  refine iSup_le fun u => iSup_le fun hu => ?_
  have hne : u ≠ t := ne_of_apply_ne rank (ne_of_lt ((rank_lt u t).mpr hu))
  exact (h u).trans ((seen_le u).trans (other_le hne))

def value (P : Set (Radii k)) (m : Fin k → ℕ) (R : ℝ) (F : MeasurableSpace (Trial m)) :=
  potential (ref m R) (base P m) (hit P m) rest F

theorem telescoping {R : ℝ} [IsProbabilityMeasure (ref m R)] [IsProbabilityMeasure (base P m)]
    (hc : Conditioning (ref m R) (base P m) (hit P m))
    (hp : ProductLaw (ref m R) block rest)
    (h : ∀ t : Coord m, localData P t ≤ seen t)
    (hgain : ∀ t : Coord m, info P t ≤ value P m R (past P t) -
      value P m R (past P t ⊔ localData P t)) :
    ∑ t : Coord m, info P t ≤ value P m R ⊥ - value P m R (complete m) := by
  let W := fun s : Set (Coord m) => value P m R (readSet P s)
  have he : W ∅ = value P m R ⊥ := by simp [W,readSet]
  have hend : value P m R (complete m) ≤ W univ := by
    exact reveal_iSup hc hp (prefix_split h _) seen seen_le
      (iSup_le fun t => iSup_le fun _ => (h t).trans (le_iSup seen t))
  refine le_trans ?_ (sub_le_sub he.le hend)
  rw [← SlotSum.sum_ordered_drops rank rank_injective]
  refine Finset.sum_le_sum fun t _ => ?_
  simp only [W, rank_lt, prefix_insert, ← past_readSet]
  exact hgain t

end BlockMax.MidReference
