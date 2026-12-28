-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Gain

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace BlockMax.Budget

variable {Ω ι : Type} [Fintype ι] {F G mΩ : MeasurableSpace Ω}
  {B R : ι → MeasurableSpace Ω} {Q P : Measure Ω}
  [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {A E : Set Ω}

/-- The unconditioned law factors across each block and its complement.
Every pair of complementary families together reveals the full data. -/
structure ProductLaw (Q : Measure Ω) (B R : ι → MeasurableSpace Ω) : Prop where
  block_le : ∀ i, B i ≤ mΩ
  rest_le : ∀ i, R i ≤ mΩ
  indep : ∀ i, Indep (B i) (R i) Q
  other : ∀ i j, i ≠ j → B i ≤ R j
  whole : ∀ i, B i ⊔ R i = ⨆ j, B j

def Split (B R : ι → MeasurableSpace Ω) (F : MeasurableSpace Ω) : Prop :=
  ∀ i, ∃ X Y, X ≤ B i ∧ Y ≤ R i ∧ F = X ⊔ Y

def potential (Q P : Measure Ω) (A : Set Ω) (R : ι → MeasurableSpace Ω)
    (F : MeasurableSpace Ω) : ℝ := H Q P A F - ∑ i, H Q P A (F ⊔ R i)

omit [Fintype ι] [IsProbabilityMeasure Q] in
lemma Split.le (h : Split B R F) (hp : ProductLaw Q B R) [Nonempty ι] :
    F ≤ ⨆ i, B i := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨X,Y,hX,hY,rfl⟩ := h i
  exact (sup_le_sup hX hY).trans_eq (hp.whole i)

omit [Fintype ι] [IsProbabilityMeasure Q] in
lemma Split.add (h : Split B R F) (hp : ProductLaw Q B R) (i : ι)
    {D : MeasurableSpace Ω} (hD : D ≤ B i) : Split B R (F ⊔ D) := by
  intro j
  obtain ⟨X,Y,hX,hY,hF⟩ := h j
  by_cases e : i = j
  · subst j
    exact ⟨X ⊔ D,Y,sup_le hX hD,hY,by rw [hF,sup_right_comm]⟩
  · exact ⟨X,Y ⊔ D,hX,sup_le hY (hD.trans (hp.other i j e)),by rw [hF,sup_assoc]⟩

omit [IsProbabilityMeasure Q] [IsProbabilityMeasure P] in
lemma drop_eq (hp : ProductLaw Q B R) (i : ι) {D : MeasurableSpace Ω} (hD : D ≤ B i)
    (F : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (A : Set Ω) :
    potential Q P A R F - potential Q P A R (F ⊔ D) =
    H Q P A (F ⊔ D ⊔ R i) + H Q P A F - H Q P A (F ⊔ D) - H Q P A (F ⊔ R i) := by
  classical
  have hdiff : (∑ j, H Q P A (F ⊔ D ⊔ R j)) - (∑ j, H Q P A (F ⊔ R j)) =
      H Q P A (F ⊔ D ⊔ R i) - H Q P A (F ⊔ R i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · intro j _ hj
      rw [sup_assoc, sup_eq_right.mpr (hD.trans (hp.other i j (Ne.symm hj))), sub_self]
    · simp
  unfold potential
  linarith only [hdiff]

theorem potential_step (h : Conditioning Q P A) (hp : ProductLaw Q B R) (hs : Split B R F)
    (i : ι) {D : MeasurableSpace Ω} (hD : D ≤ B i) (hE : MeasurableSet[F ⊔ D] E)
    (hFG : F ≤ G) (hGR : G ≤ F ⊔ R i) :
    2 * (∫ x, (Var[P⟦E | G⟧; P | F]) x ∂P) ≤
      potential Q P A R F - potential Q P A R (F ⊔ D) := by
  rw [drop_eq hp i hD]
  obtain ⟨X,Y,hX,hY,hF⟩ := hs i
  have eqU : F ⊔ D = X ⊔ D ⊔ Y := by rw [hF, sup_right_comm]
  have eqV : F ⊔ R i = X ⊔ R i := by rw [hF,sup_assoc,sup_eq_right.mpr hY]
  have eqD : F ⊔ D ⊔ R i = X ⊔ D ⊔ R i := by rw [eqU,sup_assoc (X ⊔ D),sup_eq_right.mpr hY]
  rw [eqD,eqU,eqV,hF]
  rw [eqU] at hE
  rw [eqV] at hGR
  rw [hF] at hFG
  exact h.increment (hp.block_le i) (hp.rest_le i) (hp.indep i)
    le_sup_left (sup_le hX hD) hY hE hFG hGR

lemma reveal_le (h : Conditioning Q P A) (hp : ProductLaw Q B R) (hs : Split B R F)
    (i : ι) :
    potential Q P A R (F ⊔ B i) ≤ potential Q P A R F := by
  rw [← sub_nonneg, drop_eq hp i le_rfl]
  obtain ⟨X,Y,hX,hY,hF⟩ := hs i
  have eqU : F ⊔ B i = B i ⊔ Y := by rw [hF, sup_right_comm, sup_eq_right.mpr hX]
  rw [eqU,hF, sup_assoc, sup_eq_right.mpr hY,
    sup_assoc X, sup_eq_right.mpr hY]
  exact h.increasing (hp.block_le i) (hp.rest_le i) (hp.indep i) hX le_rfl hY

/-- Revealing all remaining raw data one block at a time gives a nonnegative final
value. Thus the current potential is nonnegative at any collection of local histories. -/
theorem potential_nonneg [Nonempty ι] (h : Conditioning Q P A) (hp : ProductLaw Q B R)
    (hs : Split B R F) : 0 ≤ potential Q P A R F := by
  classical
  let full := ⨆ j, B j
  have step (s : Finset ι) :
      Split B R (F ⊔ s.sup B) ∧
      potential Q P A R (F ⊔ s.sup B) ≤ potential Q P A R F := by
    induction s using Finset.induction_on with
    | empty => simpa using And.intro hs (le_refl (potential Q P A R F))
    | @insert i s _ ih =>
      rw [Finset.sup_insert, sup_comm (B i), ← sup_assoc]
      exact ⟨ih.1.add hp i le_rfl,(reveal_le h hp ih.1 i).trans ih.2⟩
  have he : Finset.univ.sup B = full := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => le_iSup B i
    · exact iSup_le fun i => Finset.le_sup (f := B) (Finset.mem_univ i)
  have hfin := (step Finset.univ).2
  rw [he, sup_eq_right.mpr (hs.le hp)] at hfin
  refine le_trans ?_ hfin
  have eq (i : ι) : full ⊔ R i = full :=
    sup_eq_left.mpr (le_sup_right.trans_eq (hp.whole i))
  change 0 ≤ potential Q P A R full
  simp only [potential, eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_nonneg]
  have hc : (1:ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
  simpa using mul_le_mul_of_nonpos_right hc (H_nonpos Q P A full)

end BlockMax.Budget
