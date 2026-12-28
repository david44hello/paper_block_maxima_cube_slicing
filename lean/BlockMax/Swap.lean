-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

noncomputable section

namespace BlockMax.Swap

open MeasureTheory ProbabilityTheory Filter Set
open scoped MeasureTheory ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
  {U V U₀ U₁ V₀ V₁ : MeasurableSpace Ω}

/-- For integrable functions, testing conditional expectation on a join reduces to
intersections of one event from each sub-σ-algebra. -/
private theorem condExp_sup_eq_of_inter {A B : MeasurableSpace Ω}
    (hAB : A ⊔ B ≤ mΩ) {f g : Ω → ℝ} (hf : Integrable f Q) (hg : Integrable g Q)
    (hgm : StronglyMeasurable[A ⊔ B] g)
    (h : ∀ a b, MeasurableSet[A] a → MeasurableSet[B] b →
      ∫ x in a ∩ b, g x ∂Q = ∫ x in a ∩ b, f x ∂Q) :
    Q[f | A ⊔ B] =ᵐ[Q] g := by
  let R := {s : Set Ω | ∃ a b, MeasurableSet[A] a ∧ MeasurableSet[B] b ∧ a ∩ b = s}
  have hπ : IsPiSystem R := by
    rintro _ ⟨a, b, ha, hb, rfl⟩ _ ⟨c, d, hc, hd, rfl⟩ _
    exact ⟨a ∩ c, b ∩ d, ha.inter hc, hb.inter hd, inter_inter_inter_comm a c b d⟩
  have hgen : A ⊔ B = MeasurableSpace.generateFrom R := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro a ha
      exact MeasurableSpace.measurableSet_generateFrom ⟨a, univ, ha, .univ, inter_univ _⟩
    · intro b hb
      exact MeasurableSpace.measurableSet_generateFrom ⟨univ, b, .univ, hb, univ_inter _⟩
    · rintro _ ⟨a, b, ha, hb, rfl⟩
      exact (show MeasurableSet[A ⊔ B] a from (le_sup_left : A ≤ A ⊔ B) a ha).inter
        ((le_sup_right : B ≤ A ⊔ B) b hb)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hAB hf (fun _ _ _ ↦ hg.integrableOn)
    (fun s hs hfin ↦ ?_) hgm.aestronglyMeasurable).symm
  clear hfin
  induction s, hs using MeasurableSpace.induction_on_inter hgen hπ with
  | empty => simp
  | basic s hs =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hs
    exact h a b ha hb
  | compl s hs ih =>
    have htotal : ∫ x, g x ∂Q = ∫ x, f x ∂Q := by simpa using h univ univ .univ .univ
    rw [setIntegral_compl (hAB s hs) hg, setIntegral_compl (hAB s hs) hf, htotal, ih]
  | iUnion s hd hs ih =>
    rw [integral_iUnion (fun n ↦ hAB _ (hs n)) hd hg.integrableOn,
      integral_iUnion (fun n ↦ hAB _ (hs n)) hd hf.integrableOn]
    exact tsum_congr ih

/-- Independence of `U` and `V` factors out a `U`-event when integrating a
`V`-measurable function over a rectangle. -/
private theorem setIntegral_inter_of_indep (hU : U ≤ mΩ) (hV : V ≤ mΩ)
    (hind : Indep U V Q) {a b : Set Ω} (ha : MeasurableSet[U] a) (hb : MeasurableSet[V] b)
    {f : Ω → ℝ} (hf : Integrable f Q) (hfm : StronglyMeasurable[V] f) :
    ∫ x in a ∩ b, f x ∂Q = Q.real a • ∫ x in b, f x ∂Q := by
  have he := condExp_indep_eq hV hU (hfm.indicator hb) hind.symm
  rw [← setIntegral_indicator (hV b hb),
    ← setIntegral_condExp hU (hf.indicator (hV b hb)) ha,
    integral_congr_ae (ae_restrict_of_ae he), setIntegral_const, integral_indicator (hV b hb)]

/-- For integrable `V`-measurable `f` and `V₀ ≤ V`, adjoining an independent
σ-algebra `U` to `V₀` leaves the conditional expectation unchanged. -/
theorem condExp_sup_of_indep (hU : U ≤ mΩ) (hV : V ≤ mΩ) (hind : Indep U V Q)
    (hV₀ : V₀ ≤ V) {f : Ω → ℝ} (hf : Integrable f Q) (hfm : Measurable[V] f) :
    Q[f | U ⊔ V₀] =ᵐ[Q] Q[f | V₀] := by
  have hg : StronglyMeasurable[V₀] (Q[f | V₀]) := stronglyMeasurable_condExp
  refine condExp_sup_eq_of_inter (sup_le hU (hV₀.trans hV)) hf integrable_condExp
    (hg.mono le_sup_right) ?_
  intro a b ha hb
  rw [setIntegral_inter_of_indep hU hV hind ha (hV₀ b hb) integrable_condExp (hg.mono hV₀),
    setIntegral_inter_of_indep hU hV hind ha (hV₀ b hb) hf hfm.stronglyMeasurable,
    setIntegral_condExp (hV₀.trans hV) hf hb]

/-- If the conditional probability of `b` given `A` has a `B`-measurable version,
then projecting an integrable `A`-measurable function onto `B ≤ A` preserves its
integral over `a ∩ b` for every `B`-event `a`. -/
private theorem setIntegral_inter_condExp {A B : MeasurableSpace Ω}
    (hA : A ≤ mΩ) (hBA : B ≤ A) {a b : Set Ω} (ha : MeasurableSet[B] a)
    (hb : MeasurableSet[mΩ] b) {p : Ω → ℝ} (hp : StronglyMeasurable[B] p)
    (he : Q[b.indicator (1 : Ω → ℝ) | A] =ᵐ[Q] p)
    {f : Ω → ℝ} (hf : Integrable f Q) (hfm : StronglyMeasurable[A] f) :
    ∫ x in a ∩ b, Q[f | B] x ∂Q = ∫ x in a ∩ b, f x ∂Q := by
  have hproj {k : Ω → ℝ} (hk : Integrable k Q) (hkm : StronglyMeasurable[A] k) :
      Q[b.indicator k | A] =ᵐ[Q] k * p := by
    have hi : b.indicator k = k * b.indicator 1 := by
      ext x
      by_cases hx : x ∈ b <;> simp [hx]
    have hbi : Integrable (b.indicator (1 : Ω → ℝ)) Q := (integrable_const (1 : ℝ)).indicator hb
    have hki := hk.indicator hb
    rw [hi] at hki ⊢
    exact (condExp_mul_of_stronglyMeasurable_left hkm hki hbi).trans (EventuallyEq.rfl.mul he)
  have hfp : Integrable (f * p) Q := integrable_condExp.congr (hproj hf hfm)
  have hgp := hproj (k := Q[f | B]) integrable_condExp
    (stronglyMeasurable_condExp.mono hBA)
  -- Replace both indicators of b by p inside the integrals over a.
  -- Since p is B-measurable, it can then be pulled out of the expectation given B.
  rw [← setIntegral_indicator hb, ← setIntegral_indicator hb,
    ← setIntegral_condExp hA (integrable_condExp.indicator hb) (hBA a ha),
    ← setIntegral_condExp hA (hf.indicator hb) (hBA a ha),
    integral_congr_ae (ae_restrict_of_ae hgp),
    integral_congr_ae (ae_restrict_of_ae (hproj hf hfm)),
    ← setIntegral_condExp (hBA.trans hA) hfp ha]
  exact integral_congr_ae (ae_restrict_of_ae
    (condExp_mul_of_stronglyMeasurable_right hp hfp hf).symm)

/-- For independent `U` and `V` with `U₀ ≤ U₁ ≤ U` and `V₀ ≤ V₁ ≤ V`, conditioning an
integrable `U₁ ⊔ V₀`-measurable function on `U₀ ⊔ V₁` gives the same result as
conditioning on `U₀ ⊔ V₀`. -/
theorem condExp_swap (hU : U ≤ mΩ) (hV : V ≤ mΩ) (hind : Indep U V Q)
    (hU₀ : U₀ ≤ U₁) (hU₁ : U₁ ≤ U) (hV₀ : V₀ ≤ V₁) (hV₁ : V₁ ≤ V)
    {f : Ω → ℝ} (hf : Integrable f Q) (hfm : Measurable[U₁ ⊔ V₀] f) :
    Q[f | U₀ ⊔ V₁] =ᵐ[Q] Q[f | U₀ ⊔ V₀] := by
  have hA := sup_le (hU₁.trans hU) (hV₀.trans (hV₁.trans hV))
  have hC := sup_le (hU₀.trans (hU₁.trans hU)) (hV₁.trans hV)
  have hBA : U₀ ⊔ V₀ ≤ U₁ ⊔ V₀ := sup_le_sup_right hU₀ _
  have hBC : U₀ ⊔ V₀ ≤ U₀ ⊔ V₁ := sup_le_sup_left hV₀ _
  refine condExp_sup_eq_of_inter hC hf integrable_condExp
    (stronglyMeasurable_condExp.mono hBC) ?_
  intro a b ha hb
  have hb' := hV _ (hV₁ b hb)
  -- For this V₁-event, the conditional probability given U₁ ⊔ V₀ depends only on V₀.
  have he := condExp_sup_of_indep (hU₁.trans hU) hV (indep_of_indep_of_le_left hind hU₁)
    (hV₀.trans hV₁) (f := b.indicator (1 : Ω → ℝ)) ((integrable_const (1 : ℝ)).indicator hb')
    (measurable_const.indicator (hV₁ b hb))
  exact setIntegral_inter_condExp hA hBA ((le_sup_left : U₀ ≤ U₀ ⊔ V₀) a ha) hb'
    (stronglyMeasurable_condExp.mono le_sup_right) he hf hfm.stronglyMeasurable

/-- Conditional Lebesgue expectation preserves the pointwise supremum of an
increasing sequence of measurable nonnegative functions, almost everywhere. -/
private theorem condLExp_iSup_nat {A : MeasurableSpace Ω} (hA : A ≤ mΩ)
    {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, Measurable[mΩ] (f n)) (hmono : Monotone f) :
    Q⁻[fun x ↦ ⨆ n, f n x | A] =ᵐ[Q] fun x ↦ ⨆ n, Q⁻[f n | A] x := by
  refine (ae_eq_condLExp hA Q _ (Measurable.iSup fun n ↦ measurable_condLExp A Q (f n)) ?_).symm
  intro s hs
  have hstep (n : ℕ) : Q⁻[f n | A] ≤ᵐ[Q] Q⁻[f n.succ | A] :=
    condLExp_mono (ae_of_all _ (hmono (Nat.le_succ n)))
  rw [lintegral_iSup_ae (fun n ↦ measurable_condLExp' A Q (f n))
    (fun n ↦ ae_restrict_of_ae (hstep n)), lintegral_iSup hf hmono]
  exact iSup_congr fun n ↦ setLIntegral_condLExp hA Q (f n) hs

/-- Under the same independence and nesting hypotheses as `condExp_swap`, the swap
holds for any `U₁ ⊔ V₀`-measurable extended nonnegative function, even with infinite integral. -/
theorem condLExp_swap (hU : U ≤ mΩ) (hV : V ≤ mΩ) (hind : Indep U V Q)
    (hU₀ : U₀ ≤ U₁) (hU₁ : U₁ ≤ U) (hV₀ : V₀ ≤ V₁) (hV₁ : V₁ ≤ V)
    {f : Ω → ℝ≥0∞} (hfm : Measurable[U₁ ⊔ V₀] f) :
    Q⁻[f | U₀ ⊔ V₁] =ᵐ[Q] Q⁻[f | U₀ ⊔ V₀] := by
  have hA := sup_le (hU₁.trans hU) (hV₀.trans (hV₁.trans hV))
  have hC := sup_le (hU₀.trans (hU₁.trans hU)) (hV₁.trans hV)
  have hB := (sup_le_sup_left hV₀ U₀).trans hC
  let trunc (n : ℕ) (x : Ω) := f x ⊓ (n : ℝ≥0∞)
  have hm (n : ℕ) : Measurable[U₁ ⊔ V₀] (trunc n) := hfm.inf measurable_const
  have hm' (n : ℕ) : Measurable[mΩ] (trunc n) := (hm n).mono hA le_rfl
  have hmono : Monotone trunc := fun _ _ h _ ↦ inf_le_inf_left _ (Nat.cast_le.mpr h)
  have hsup : (fun x ↦ ⨆ n, trunc n x) = f := by
    funext x
    simp only [trunc, ← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have he (n : ℕ) : Q⁻[trunc n | U₀ ⊔ V₁] =ᵐ[Q] Q⁻[trunc n | U₀ ⊔ V₀] := by
    have hfin : ∫⁻ x, trunc n x ∂Q ≠ ∞ := by
      apply ne_of_lt
      calc
        _ ≤ ∫⁻ _ : Ω, (n : ℝ≥0∞) ∂Q := lintegral_mono fun _ ↦ inf_le_right
        _ < ∞ := by simp
    have hi := integrable_toReal_of_lintegral_ne_top (hm' n).aemeasurable hfin
    have hr := condExp_swap hU hV hind hU₀ hU₁ hV₀ hV₁ hi (hm n).ennreal_toReal
    have ht := (toReal_condLExp (U₀ ⊔ V₁) (hm' n).aemeasurable hfin).trans
      (hr.trans (toReal_condLExp (U₀ ⊔ V₀) (hm' n).aemeasurable hfin).symm)
    filter_upwards [ht, condLExp_ne_top (mΩ := U₀ ⊔ V₁) hfin,
      condLExp_ne_top (mΩ := U₀ ⊔ V₀) hfin] with x hx hc hb
    exact (ENNReal.toReal_eq_toReal_iff' hc hb).mp hx
  rw [← hsup]
  refine (condLExp_iSup_nat hC hm' hmono).trans
    (EventuallyEq.trans ?_ (condLExp_iSup_nat hB hm' hmono).symm)
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact iSup_congr hx

end BlockMax.Swap
