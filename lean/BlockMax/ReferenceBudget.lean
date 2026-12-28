-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Potential
public import BlockMax.RefLaw
public import BlockMax.OneRate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace BlockMax.Reference
open Budget Exponential RealBatch

variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)} {a : Radii k}

theorem exists_box (hP : Admissible P) : ∃ a, (∀ i, 0 < a i) ∧ P ⊆ box a := by
  choose C hC using hP.upper
  refine ⟨fun i => max 1 (C i), fun i => lt_max_of_lt_left zero_lt_one, ?_⟩
  exact fun r hr => ⟨hP.nonneg _ hr,fun i => (hC i r hr).trans (le_max_right _ _)⟩

lemma block_le (m : Fin k → ℕ) (i : Fin k) :
    block m i ≤ (inferInstance : MeasurableSpace (Experiment m)) := by
  apply Measurable.comap_le
  exact (Measurable.of_eval fun j => (measurable_pi_apply (⟨i,j⟩ : Coord m)).comp
    measurable_fst).prodMk (Measurable.of_eval fun p =>
      (measurable_pi_apply (⟨i,p⟩ : Slot m)).comp measurable_snd)

lemma rest_le (m : Fin k → ℕ) (i : Fin k) :
    rest m i ≤ (inferInstance : MeasurableSpace (Experiment m)) :=
  iSup_le fun j => iSup_le fun _ => block_le m j

lemma other_le (m : Fin k → ℕ) {i j : Fin k} (h : i ≠ j) :
    block m i ≤ rest m j :=
  le_iSup_of_le i (le_iSup_of_le h le_rfl)

theorem product_law (ha : ∀ j, 0 < a j) (hm : ∀ j, 0 < m j) :
    ProductLaw (ref a m) (block m) (rest m) := by
  refine ⟨block_le m, rest_le m, RefLaw.indep_block_rest ha hm, fun _ _ => other_le m, ?_⟩
  intro i
  refine le_antisymm (sup_le (le_iSup _ i) (iSup_le fun j => iSup_le fun _ =>
    le_iSup (block m) j)) (iSup_le fun j => ?_)
  rcases eq_or_ne j i with rfl | h
  · exact le_sup_left
  · exact (other_le m h).trans le_sup_right

lemma obs_local (P : Set (Radii k)) (t : Slot m) :
    Measurable[block m t.1] (obs P t) := by
  have hd : Measurable[block m t.1] (data (m := m) t.1) :=
    Measurable.of_comap_le le_rfl
  let _ := block m t.1
  exact ((measurable_pi_apply t.2).comp hd.snd).div (hd.fst.norm.div_const _)

lemma others_le (m : Fin k → ℕ) (i : Fin k) : OneRate.others m i ≤ rest m i := by
  refine Measurable.comap_le ?_
  let _ := rest m i
  refine Measurable.of_eval fun p => ?_
  have hd : Measurable[rest m i] (data (m := m) p.val.1) :=
    Measurable.of_comap_le (other_le m p.property)
  exact (measurable_pi_apply p.val.2).comp hd.fst

lemma observed_insert (P : Set (Radii k)) (s : Set (Slot m)) (t : Slot m) :
    observed P (insert t s) = observed P s ⊔ MeasurableSpace.comap (obs P t) inferInstance := by
  refine le_antisymm (iSup_le fun u => iSup_le fun hu => ?_)
    (sup_le (observed_mono P (subset_insert _ _))
      (le_iSup_of_le t (le_iSup_of_le (mem_insert _ _) le_rfl)))
  rcases hu with rfl | hu
  · exact le_sup_right
  · apply le_trans _ le_sup_left
    exact le_iSup_of_le u (le_iSup_of_le (show u ∈ s from hu) le_rfl)

lemma observed_split (P : Set (Radii k)) (s : Set (Slot m)) :
    Split (block m) (rest m) (observed P s) := by
  intro i
  let s₁ := {t ∈ s | t.1 = i}
  let s₂ := {t ∈ s | t.1 ≠ i}
  refine ⟨observed P s₁,observed P s₂,?_,?_,?_⟩
  · refine iSup_le fun t => iSup_le fun ht => ?_
    exact (obs_local P t).comap_le.trans_eq (congrArg (block m) ht.2)
  · exact iSup_le fun t => iSup_le fun ht => (obs_local P t).comap_le.trans (other_le m ht.2)
  · refine le_antisymm (iSup_le fun t => iSup_le fun ht => ?_)
      (sup_le (observed_mono P (fun _ h => h.1)) (observed_mono P (fun _ h => h.1)))
    rcases eq_or_ne t.1 i with e|e
    · apply le_trans _ le_sup_left
      exact le_iSup_of_le t (le_iSup_of_le (show t ∈ s₁ from ⟨ht,e⟩) le_rfl)
    · apply le_trans _ le_sup_right
      exact le_iSup_of_le t (le_iSup_of_le (show t ∈ s₂ from ⟨ht,e⟩) le_rfl)

def remaining (P : Set (Radii k)) (m : Fin k → ℕ) (a : Radii k) (s : Set (Slot m)) : ℝ :=
  potential (ref a m) (law P m) (hit P m) (rest m) (observed P s)

lemma conditioning (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (ha : ∀ i, 0 < a i) (hs : P ⊆ box a) :
    Conditioning (ref a m) (law P m) (hit P m) := by
  obtain ⟨_,_,hpos,he⟩ := RefLaw.ref_restrict_hit hP hm ha hs
  refine ⟨measurable_fst (hP.body_closed m).measurableSet, ?_, he⟩
  exact pos_of_ne_zero fun he => by simp [measureReal_def,he] at hpos

lemma remaining_nonneg (hk : 1 ≤ k) (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (ha : ∀ i, 0 < a i) (hs : P ⊆ box a) (s : Set (Slot m)) :
    0 ≤ remaining P m a s := by
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let _ := (RefLaw.ref_restrict_hit hP hm ha hs).1
  let _ := law_probability hP hm
  exact potential_nonneg (conditioning hP hm ha hs) (product_law ha hm) (observed_split P s)

end BlockMax.Reference
