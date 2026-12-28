-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Divergence
public import BlockMax.Gamble
public import BlockMax.Ticket
public import BlockMax.Swap

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace BlockMax.Budget
variable {Ω : Type} {F G U V mΩ : MeasurableSpace Ω} {Q P : Measure Ω}
  [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {A E : Set Ω}

theorem Conditioning.binary_gain (h : Conditioning Q P A)
    (hFU : F ≤ U) (hFG : F ≤ G) (hGV : G ≤ V) (hU : U ≤ mΩ) (hV : V ≤ mΩ)
    (hswap : ∀ f : Ω → ℝ, Integrable f Q → Measurable[U] f →
      Q[f | V] =ᵐ[Q] Q[f | F]) (hE : MeasurableSet[U] E) :
    2 * (∫ x, (Var[P⟦E | G⟧; P | F]) x ∂P) ≤
      H Q P A (U ⊔ V) + H Q P A F - H Q P A U - H Q P A V := by
  obtain ⟨q,a,C,hq,hqr,hqe,ha,hab,_,_,hr,hb,hlog,_,hgain⟩ :=
    Gamble.exists_binary_log_test (μ := P) hFG (hGV.trans hV) (hU E hE)
  let r := fun x => 1 + a x * (E.indicator (fun _ => (1 : ℝ)) x - q x)
  have hm : Measurable[U ⊔ V] r := by
    apply Measurable.const_add
    have h1 : Measurable[U ⊔ V] a := ha.mono (hGV.trans le_sup_right) le_rfl
    have h2 : Measurable[U ⊔ V] (E.indicator (fun _ => (1:ℝ))) :=
      (measurable_const.indicator hE).mono le_sup_left le_rfl
    exact h1.mul (h2.sub (hq.mono (hFU.trans le_sup_left) le_rfl))
  have hi : Integrable r Q := by
    refine (integrable_const (Real.exp 4)).mono'
      (hm.mono (sup_le hU hV) le_rfl).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (show 0 ≤ r x from (hr x).le)]
      exact (hb x).2
  apply hgain.trans
  exact h.test hFU (hFG.trans hGV) hU hV hm hr hi hlog fun s hs =>
    Ticket.setIntegral_ticket h hFU (hFG.trans hGV) hU hV hswap hE q a hq hqr hqe
      (ha.mono hGV le_rfl) ⟨C,hab⟩ hs

omit [IsProbabilityMeasure Q] [IsProbabilityMeasure P] in
lemma H_nonpos (Q P : Measure Ω) (A : Set Ω) (F : MeasurableSpace Ω) :
    H Q P A F ≤ 0 := by
  exact integral_nonpos fun x => Real.log_nonpos (z_range _ _ _ _).1 (z_range _ _ _ _).2

lemma Conditioning.bottom (h : Conditioning Q P A) :
    H Q P A ⊥ = Real.log (Q.real A) := by
  have he := z_eq (Q := Q) h.measurable (show (⊥ : MeasurableSpace Ω) ≤ mΩ from bot_le)
  have hp : z Q A ⊥ =ᵐ[P] fun _ => Q.real A := by
    apply Filter.Eventually.filter_mono h.ac.ae_le
    simpa only [Filter.EventuallyEq, condExp_bot, integral_indicator h.measurable, setIntegral_const, smul_eq_mul,
      mul_one] using he
  have heq : (fun x => Real.log (z Q A ⊥ x)) =ᵐ[P] fun _ => Real.log (Q.real A) :=
    hp.fun_comp Real.log
  rw [H, integral_congr_ae heq, integral_const, probReal_univ,one_smul]

/-- Independence of two families implies that comparing a longer first history with
a longer second history costs at least the binary information visible in either. -/
theorem Conditioning.increment (h : Conditioning Q P A)
    {B R X Y Z : MeasurableSpace Ω} (hb : B ≤ mΩ) (hr : R ≤ mΩ) (hind : Indep B R Q)
    (hXZ : X ≤ Z) (hZ : Z ≤ B) (hY : Y ≤ R)
    (he : MeasurableSet[Z ⊔ Y] E) (hlo : X ⊔ Y ≤ G) (hhi : G ≤ X ⊔ R) :
    2 * (∫ x, (Var[P⟦E | G⟧; P | X ⊔ Y]) x ∂P) ≤
      H Q P A (Z ⊔ R) + H Q P A (X ⊔ Y) - H Q P A (Z ⊔ Y) - H Q P A (X ⊔ R) := by
  have hinc := h.binary_gain (sup_le_sup_right hXZ Y) hlo hhi
    (sup_le (hZ.trans hb) (hY.trans hr)) (sup_le ((hXZ.trans hZ).trans hb) hr)
    (fun _ hf hfm => Swap.condExp_swap hb hr hind hXZ hZ hY le_rfl hf hfm) he
  have hu : Z ⊔ Y ⊔ (X ⊔ R) = Z ⊔ R := by
    exact le_antisymm (sup_le (sup_le_sup_left hY Z) (sup_le_sup_right hXZ R))
      (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  rwa [hu] at hinc

theorem Conditioning.increasing (h : Conditioning Q P A)
    {B R X Y Z : MeasurableSpace Ω} (hb : B ≤ mΩ) (hr : R ≤ mΩ) (hind : Indep B R Q)
    (hXZ : X ≤ Z) (hZ : Z ≤ B) (hY : Y ≤ R) :
    0 ≤ H Q P A (Z ⊔ R) + H Q P A (X ⊔ Y) - H Q P A (Z ⊔ Y) - H Q P A (X ⊔ R) := by
  refine le_trans ?_ (h.increment hb hr hind hXZ hZ hY (E := ∅) (@MeasurableSet.empty Ω (Z ⊔ Y)) le_rfl
    (sup_le_sup_left hY X))
  exact mul_nonneg (by norm_num) (integral_nonneg_of_ae (condExp_nonneg
    (ae_of_all _ fun _ => sq_nonneg _)))

end BlockMax.Budget
