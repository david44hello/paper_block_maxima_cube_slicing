-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.ChannelSlope
public import BlockMax.GivenRest
public import BlockMax.LogCost

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace BlockMax.Symbols
open Survival Channel Exponential
variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)} {i : Fin k} {δ : ℝ}

lemma measurable_first (hP : Admissible P) (i : Fin k) :
    Measurable (first (m := m) P i) :=
  ((Independent.measurable_permitted hP i).div_const _).comp
    (measurable_fst.comp measurable_fst)

lemma measurable_second (hP : Admissible P) (i : Fin k) :
    Measurable (secondWidth (m := m) P i) :=
  ((Independent.measurable_permitted hP i).div_const _).comp
    (measurable_snd.comp measurable_fst)

lemma measurable_sumSignal (hP : Admissible P) (i : Fin k) :
    Measurable (sumSignal (m := m) P i) :=
  ((measurable_first hP i).add (measurable_second hP i)).sub_const _

lemma measurable_central (hP : Admissible P) (i : Fin k) (δ : ℝ) :
    MeasurableSet (central P m i δ) :=
  (measurableSet_le ((measurable_first hP i).sub_const _).abs measurable_const).inter
    (measurableSet_le ((measurable_second hP i).sub_const _).abs measurable_const)

lemma signal_le {x : Trial m} (hx : x ∈ central P m i δ) :
    |sumSignal P i x| ≤ 2 * δ := by
  have ha := abs_le.mp hx.1
  have hb := abs_le.mp hx.2
  unfold sumSignal
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Integrate a square by dominating it by a sum of two one-sample costs.
The extra noise integrates out, even if the event depends on the noise. -/
private lemma pair_cost (hP : Admissible P) (hm : ∀ l, 0 < m l)
    {S : Set (Trial m)} (hs : MeasurableSet S) {f : Point m → ℝ} {g : Trial m → ℝ}
    (hf : Integrable f (uniform (body P m))) (hf₀ : ∀ x, 0 ≤ f x)
    (hg : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x ∈ S, g x ^ 2 ≤ C * (f x.1.1 + f x.1.2)) :
    IntegrableOn (fun x => g x ^ 2) S (base P m) ∧
    (∫ x in S, g x ^ 2 ∂base P m) ≤ C * (2 * ∫ x, f x ∂uniform (body P m)) := by
  let μ := uniform (body P m)
  let _ := hP.uniform_probability hm
  let _ := cube_probability m
  let w := fun x : Trial m => C * (f x.1.1 + f x.1.2)
  have hw : Integrable w (base P m) :=
    (((hf.comp_fst μ).add (hf.comp_snd μ)).comp_fst _).const_mul C
  have hi : IntegrableOn (fun x => g x ^ 2) S (base P m) := by
    refine hw.integrableOn.mono' (hg.pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb x hx
  refine ⟨hi,(setIntegral_mono_on hi hw.integrableOn hs hb).trans ?_⟩
  apply le_trans (setIntegral_le_integral hw (ae_of_all _ fun x =>
    mul_nonneg hC (add_nonneg (hf₀ _) (hf₀ _))))
  unfold w base
  rw [integral_const_mul,integral_fun_fst (fun p : Point m × Point m => f p.1 + f p.2),
    probReal_univ,one_smul,integral_add (hf.comp_fst μ) (hf.comp_snd μ),
    integral_fun_fst f,integral_fun_snd f,probReal_univ,one_smul,two_mul]

def remainder (P : Set (Radii k)) (t : Coord m) (j : ℕ) (x : Trial m) :=
  prob P t j x - intercept j - slope j * sumSignal P t.1 x

/-- The affine expansion error on the central event costs order
mesh squared times the squared threshold times the width variance. -/
theorem remainder_cost (hP : Admissible P) (hm : ∀ l, 0 < m l)
    (t : Coord m) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ scales (m t.1))
    (hδ : δ ≤ mesh j / 4) :
    IntegrableOn (fun x => remainder P t j x ^ 2) (central P m t.1 δ) (base P m) ∧
    (∫ x in central P m t.1 δ, remainder P t j x ^ 2 ∂base P m) ≤
      256 * mesh j ^ 2 * δ ^ 2 * v P m t.1 := by
  have hg : Measurable (remainder P t j) :=
    ((GivenRest.measurable_prob hP t j).sub_const _).sub
      ((measurable_sumSignal hP t.1).const_mul _)
  have ha := pair_cost hP hm (measurable_central hP t.1 δ)
    (relwidth_square_integrable hP hm t.1) (fun x => sq_nonneg _) hg
    (C := 2 * (8 * mesh j * δ)^2) (by positivity)
  rw [relwidth_square hP hm] at ha
  refine (ha ?_).imp_right (fun h => h.trans_eq (by ring))
  intro x hx
  have he := (slope_bounds P t h1 hj hδ hx).2.2
  change remainder P t j x ^ 2 ≤ 2 * (8 * mesh j * δ)^2 *
    ((first P t.1 x - 1)^2 + (secondWidth P t.1 x - 1)^2)
  rw [← sq_abs (remainder _ _ _ _)]
  refine (pow_le_pow_left₀ (abs_nonneg _) he 2).trans ?_
  rw [mul_pow, mul_comm 2, mul_assoc _ (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith only [sq_nonneg (|first P t.1 x - 1| - |secondWidth P t.1 x - 1|),
    sq_abs (first P t.1 x - 1),sq_abs (secondWidth P t.1 x - 1)]

private def badCost (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) :=
  (widthBad P m i).indicator fun x =>
    (relativeWidth P m i x - 1)^2 + |Real.log (relativeWidth P m i x)|

private lemma badCost_nonneg (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (x : Point m) :
    0 ≤ badCost P m i x := indicator_nonneg (fun _ _ => by positivity) _

private lemma badCost_ge {x : Point m} (h : centralRadius (m i) < |relativeWidth P m i x - 1|) :
    (relativeWidth P m i x - 1)^2 ≤ badCost P m i x := by
  rw [badCost,indicator_of_mem (show x ∈ widthBad P m i from h)]
  exact le_add_of_nonneg_right (abs_nonneg _)

/-- Outside the central event the larger deviation must itself be exceptional. -/
private lemma bad_pair (x : Trial m)
    (hx : x ∈ (central P m i (centralRadius (m i)))ᶜ)
    (y : ℝ) (hy : |y| ≤ 2 * centralRadius (m i)) :
    (sumSignal P i x - y)^2 ≤ 16 * (badCost P m i x.1.1 + badCost P m i x.1.2) := by
  let a := first P i x - 1
  let b := secondWidth P i x - 1
  let w := max |a| |b|
  have he : centralRadius (m i) < w :=
    lt_of_not_ge fun h => hx (max_le_iff.mp h)
  have h1 : |a| ≤ w := le_max_left _ _
  have h2 : |b| ≤ w := le_max_right _ _
  have hu : |sumSignal P i x - y| ≤ 4*w := by
    rw [show sumSignal P i x = a+b by unfold a b sumSignal; ring]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h1).1,(abs_le.mp h2).1,(abs_le.mp hy).2],
      by linarith [(abs_le.mp h1).2,(abs_le.mp h2).2,(abs_le.mp hy).1]⟩
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) hu 2).trans ?_
  rw [mul_pow,show (4:ℝ)^2 = 16 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_total |a| |b| with hab | hab
  · rw [show w = |b| from max_eq_right hab] at he ⊢
    rw [sq_abs]
    exact (badCost_ge (P := P) (m := m) (i := i) (x := x.1.2) he).trans
      (le_add_of_nonneg_left (badCost_nonneg _ _ _ _))
  · rw [show w = |a| from max_eq_left hab] at he ⊢
    rw [sq_abs]
    exact (badCost_ge (P := P) (m := m) (i := i) (x := x.1.1) he).trans
      (le_add_of_nonneg_right (badCost_nonneg _ _ _ _))

/-- A bounded predictor loses at most thirty-two weighted tails on restriction. -/
theorem central_loss (hP : Admissible P) (hm : ∀ l, 0 < m l) (i : Fin k)
    {V : Trial m → ℝ} (hV : Measurable V) (hb : ∀ x, |V x| ≤ 2 * centralRadius (m i)) :
    (∫ x, (sumSignal P i x - V x)^2 ∂base P m) ≤
    (∫ x in central P m i (centralRadius (m i)), (sumSignal P i x - V x)^2 ∂base P m) +
      32 * weightedTail P m i := by
  let _ := base_probability hP hm
  let s := central P m i (centralRadius (m i))
  have hs : MeasurableSet s := measurable_central hP _ _
  have hg := (measurable_sumSignal hP i).sub hV
  have hf : Integrable (badCost P m i) (uniform (body P m)) :=
    (weightedTail_integrable hP hm i).indicator (widthBad_measurable hP m i)
  obtain ⟨hi,he⟩ := pair_cost hP hm hs.compl hf (badCost_nonneg P m i) hg (C := 16)
    (by norm_num) (fun x hx => bad_pair x hx _ (hb x))
  have hc : IntegrableOn (fun x => (sumSignal P i x - V x)^2) s (base P m) := by
    refine Integrable.of_bound (hg.pow_const _).aestronglyMeasurable
      ((4 * centralRadius (m i))^2) ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by
      linarith [signal_le (show x ∈ central P m i (centralRadius (m i)) from hx),hb x])) 2
  have hh : Integrable (fun x => (sumSignal P i x - V x)^2) (base P m) := by
    simpa only [union_compl_self, integrableOn_univ] using hc.union hi
  rw [← integral_add_compl hs hh]
  apply add_le_add le_rfl
  rw [badCost, integral_indicator (widthBad_measurable hP m i)] at he
  exact he.trans_eq (by unfold weightedTail; ring)

end BlockMax.Symbols
