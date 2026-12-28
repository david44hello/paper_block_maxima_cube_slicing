-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.MidReference

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace BlockMax.Budget
variable {Ω ι : Type} [Fintype ι] {F mΩ : MeasurableSpace Ω}
  {B R : ι → MeasurableSpace Ω} {Q P : Measure Ω}
  [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {A : Set Ω}

lemma reveal_part (h : Conditioning Q P A) (hp : ProductLaw Q B R) (hs : Split B R F)
    (i : ι) {D : MeasurableSpace Ω} (hD : D ≤ B i) :
    potential Q P A R (F ⊔ D) ≤ potential Q P A R F := by
  rw [← sub_nonneg,drop_eq hp i hD]
  obtain ⟨X,Y,hX,hY,hF⟩ := hs i
  have eqU : F ⊔ D = X ⊔ D ⊔ Y := by rw [hF,sup_right_comm]
  have eqV : F ⊔ R i = X ⊔ R i := by rw [hF,sup_assoc,sup_eq_right.mpr hY]
  have eqD : F ⊔ D ⊔ R i = X ⊔ D ⊔ R i := by rw [eqU,sup_assoc (X ⊔ D),sup_eq_right.mpr hY]
  rw [eqD,eqU,eqV,hF]
  exact h.increasing (hp.block_le i) (hp.rest_le i) (hp.indep i)
    le_sup_left (sup_le hX hD) hY

lemma reveal_family (h : Conditioning Q P A) (hp : ProductLaw Q B R)
    (hs : Split B R F) (D : ι → MeasurableSpace Ω) (hD : ∀ i, D i ≤ B i) (s : Finset ι) :
    Split B R (F ⊔ s.sup D) ∧
    potential Q P A R (F ⊔ s.sup D) ≤ potential Q P A R F := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using And.intro hs (le_refl (potential Q P A R F))
  | @insert i s _ ih =>
    rw [Finset.sup_insert, sup_comm (D i), ← sup_assoc]
    exact ⟨ih.1.add hp i (hD i),(reveal_part h hp ih.1 i (hD i)).trans ih.2⟩

lemma reveal_iSup (h : Conditioning Q P A) (hp : ProductLaw Q B R)
    (hs : Split B R F) (D : ι → MeasurableSpace Ω) (hD : ∀ i, D i ≤ B i)
    (hle : F ≤ ⨆ i, D i) :
    potential Q P A R (⨆ i, D i) ≤ potential Q P A R F := by
  have he : Finset.univ.sup D = ⨆ i, D i := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => le_iSup D i
    · exact iSup_le fun i => Finset.le_sup (f := D) (Finset.mem_univ i)
  have hfin := (reveal_family h hp hs D hD Finset.univ).2
  rwa [he, sup_eq_right.mpr hle] at hfin

end BlockMax.Budget
namespace BlockMax.MidReference
open Budget PairLaw Symbols
variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ} {R : ℝ}

lemma block_le (t : Coord m) :
    block t ≤ (inferInstance : MeasurableSpace (Trial m)) := by
  apply Measurable.comap_le
  unfold data
  fun_prop

lemma rest_le (t : Coord m) :
    rest t ≤ (inferInstance : MeasurableSpace (Trial m)) :=
  iSup_le fun s => iSup_le fun _ => block_le s

lemma other_le {s t : Coord m} (h : s ≠ t) : block s ≤ rest t :=
  le_iSup_of_le s (le_iSup_of_le h le_rfl)

lemma seen_le (t : Coord m) : seen t ≤ block t := by
  apply Measurable.comap_le
  let _ := block t
  have hd : Measurable[block t] (data t) := Measurable.of_comap_le le_rfl
  exact (((hd.fst.fst.add hd.fst.snd).const_mul ((2:ℝ)⁻¹)).prodMk hd.snd)

lemma product_law (hi : ∀ t : Coord m, Indep (block t) (rest t) (ref m R)) :
    ProductLaw (ref m R) (block (m := m)) rest := by
  refine ⟨block_le,rest_le,hi,fun _ _ => other_le,?_⟩
  intro i
  refine le_antisymm (sup_le (le_iSup _ i) (iSup_le fun j => iSup_le fun _ =>
    le_iSup (block (m := m)) j)) (iSup_le fun j => ?_)
  rcases eq_or_ne j i with rfl | h
  · exact le_sup_left
  · exact (other_le h).trans le_sup_right

lemma complete_le (m : Fin k → ℕ) :
    complete m ≤ (inferInstance : MeasurableSpace (Trial m)) :=
  iSup_le fun t => (seen_le t).trans (block_le t)

lemma complete_rest (t : Coord m) : complete m ⊔ rest t = rest t ⊔ seen t := by
  apply le_antisymm
  · refine sup_le (iSup_le fun i => ?_) le_sup_left
    rcases eq_or_ne i t with h|h
    · exact h ▸ le_sup_right
    · exact ((seen_le i).trans (other_le h)).trans le_sup_left
  · exact sup_le le_sup_right ((le_iSup seen t).trans le_sup_left)

end BlockMax.MidReference
