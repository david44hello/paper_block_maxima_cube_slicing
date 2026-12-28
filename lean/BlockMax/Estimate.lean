-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import BlockMax.Inverse

@[expose] public section
noncomputable section

namespace BlockMax.Estimate

/-! # Predicting the width from the past

The past is a sub-σ-algebra. The sum of earlier observations varies with the
outcome, so measurability of the predictor uses both arguments of the inverse.
The two exceptional events are kept separate in the integrated estimate.
-/

open BlockMax.Inverse MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

variable {Ω : Type*} {F G mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {L B U : Ω → ℝ} {m q δ : ℝ}

/-- The probability is jointly measurable in the sum and cutoff for nonnegative exponent. -/
theorem measurable_prob (hp : 0 ≤ m + q - 1) (hL : Measurable L) (hB : Measurable B) :
    Measurable (fun ω => prob m q (L ω) (B ω)) := by
  have hw : Continuous (Function.uncurry (weight m q)) :=
    (continuous_snd.rpow_const (fun _ => Or.inr hp)).mul
      (continuous_fst.neg.mul continuous_snd).rexp
  have hn : Continuous (Function.uncurry (fun l x => Real.exp (-x) * weight m q l x)) :=
    continuous_snd.neg.rexp.mul hw
  have hmass : Continuous (Function.uncurry (mass m q)) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous hw
  have hnum : Continuous (Function.uncurry (numerator m q)) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous hn
  exact (hnum.measurable.div hmass.measurable).comp (hL.prodMk hB)

/-- The good event for the past sum. -/
def typical (m q : ℝ) (L : Ω → ℝ) : Set Ω := {ω | |L ω - q| ≤ m / 8}

/-- The event in the width tail estimate. -/
def outside (δ : ℝ) (B : Ω → ℝ) : Set Ω := {ω | δ < |B ω - 1|}

/-- The good event is known from a measurable past sum. -/
theorem measurableSet_typical (hL : Measurable[F] L) :
    MeasurableSet[F] (typical m q L) :=
  measurableSet_le (hL.sub measurable_const).abs measurable_const

/-- Invert on the good event and predict one elsewhere. -/
def predict (m q δ : ℝ) (L U : Ω → ℝ) : Ω → ℝ :=
  (typical m q L).piecewise (fun ω => inverse m q (L ω) δ (U ω)) (fun _ => 1)

section Central

variable (hm : 8 ≤ m) (hq : 0 ≤ q) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 8)
  (hqd : q * δ ≤ m / 32)

include hm hq hδ₀ hδ hqd

/-- For sums in the good range, strict decrease identifies the inverse's open sublevels. -/
theorem measurable_inverse (hL : Measurable[F] L) (hU : Measurable[F] U)
    (hl : ∀ ω, |L ω - q| ≤ m / 8) :
    Measurable[F] (fun ω => inverse m q (L ω) δ (U ω)) := by
  have hs := fun ω => inverse_spec hm hq hδ₀ hδ hqd (hl ω) (U ω)
  apply measurable_of_Iio
  intro t
  by_cases ha : 1 - δ ≤ t
  · by_cases hb : t ≤ 1 + δ
    · have hp (a : ℝ) : Measurable[F] (fun ω => prob m q (L ω) a) :=
        measurable_prob (by linarith) hL measurable_const
      have hc : Measurable[F] (fun ω => clipProb m q (L ω) δ (U ω)) :=
        (hU.min (hp _)).max (hp _)
      convert! measurableSet_lt (hp t) hc using 1
      ext ω
      simp only [mem_preimage, mem_Iio, mem_ofPred_eq]
      rw [← (hs ω).2]
      exact ((prob_strictAntiOn hm hq hδ hqd (hl ω)).lt_iff_gt ⟨ha, hb⟩ (hs ω).1).symm
    · convert! (MeasurableSet.univ : MeasurableSet[F] (univ : Set Ω)) using 1
      exact eq_univ_of_forall fun ω => (hs ω).1.2.trans_lt (lt_of_not_ge hb)
  · convert! (MeasurableSet.empty : MeasurableSet[F] (∅ : Set Ω)) using 1
    exact eq_empty_of_forall_notMem fun ω ht => ha ((hs ω).1.1.trans (le_of_lt ht))

/-- A past-measurable sum and input give a past-measurable predictor even on bad histories. -/
theorem measurable_predict (hL : Measurable[F] L) (hU : Measurable[F] U) :
    Measurable[F] (predict m q δ L U) := by
  let L' := (typical m q L).piecewise L (fun _ => q)
  have ht : MeasurableSet[F] (typical m q L) := measurableSet_typical hL
  have hL' : Measurable[F] L' := hL.piecewise ht measurable_const
  have hgood (ω : Ω) : |L' ω - q| ≤ m / 8 := by
    by_cases h : ω ∈ typical m q L
    · rw [show L' ω = L ω from piecewise_eq_of_mem _ _ _ h]
      exact h
    · simp [L', h, show 0 ≤ m / 8 by linarith]
  have hi := measurable_inverse hm hq hδ₀ hδ hqd hL' hU hgood
  have hpi : Measurable[F] ((typical m q L).piecewise
      (fun ω => inverse m q (L' ω) δ (U ω)) (fun _ => 1)) := hi.piecewise ht measurable_const
  convert! hpi using 1
  ext ω
  by_cases h : ω ∈ typical m q L <;> simp [predict, L', h]

/-- For every input, the predictor lies in the central interval. -/
theorem predict_mem (L U : Ω → ℝ) (ω : Ω) :
    predict m q δ L U ω ∈ Icc (1 - δ) (1 + δ) := by
  by_cases h : ω ∈ typical m q L
  · simp only [predict, piecewise_eq_of_mem _ _ _ h]
    exact (inverse_spec hm hq hδ₀ hδ hqd h (U ω)).1
  · simp [predict, h, hδ₀]

end Central

/-- Exceedance probability as a random variable with the actual past sum and width. -/
def signal (m q : ℝ) (L B : Ω → ℝ) (ω : Ω) : ℝ := prob m q (L ω) (B ω)

/-- The squared deviation restricted to one exceptional event. -/
def loss (B : Ω → ℝ) (s : Set Ω) : Ω → ℝ := s.indicator fun ω => (B ω - 1) ^ 2

/-- A restricted squared deviation is nonnegative everywhere. -/
theorem loss_nonneg (B : Ω → ℝ) (s : Set Ω) (ω : Ω) : 0 ≤ loss B s ω :=
  indicator_nonneg (fun _ _ => sq_nonneg _) _

/-- The pointwise loss splits into the central error and two exceptional events. -/
theorem predict_sq_error (hm : 8 ≤ m) (hq : 0 ≤ q) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 8)
    (hqd : q * δ ≤ m / 32) (L B U : Ω → ℝ) (ω : Ω) :
    (B ω - predict m q δ L U ω) ^ 2 ≤
      (2 * Real.exp 2) ^ 2 * (signal m q L B ω - U ω) ^ 2 +
        4 * loss B (outside δ B) ω + loss B (typical m q L)ᶜ ω := by
  have he := mul_nonneg (sq_nonneg (2 * Real.exp 2)) (sq_nonneg (signal m q L B ω - U ω))
  have hb := mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) (loss_nonneg B (outside δ B) ω)
  by_cases ht : ω ∈ typical m q L
  · apply le_add_of_le_of_nonneg _ (loss_nonneg _ _ _)
    rw [predict, piecewise_eq_of_mem _ _ _ ht, sub_sq_comm]
    by_cases hc : |B ω - 1| ≤ δ
    · apply le_add_of_le_of_nonneg _ hb
      rw [sub_sq_comm (signal m q L B ω)]
      exact inverse_sq_error_central hm hq hδ₀ hδ hqd ht _ hc
    · apply le_add_of_nonneg_of_le he
      have ho : ω ∈ outside δ B := lt_of_not_ge hc
      rw [loss, indicator_of_mem ho]
      exact inverse_sq_error_tail hm hq hδ₀ hδ hqd ht _ (lt_of_not_ge hc).le
  · apply le_add_of_nonneg_of_le (add_nonneg he hb)
    rw [predict, piecewise_eq_of_notMem _ _ _ ht, loss, indicator_of_mem (mem_compl ht)]

variable [IsProbabilityMeasure μ]

/-- Positive widths and nonnegative exponent make the signal bounded in L². -/
theorem signal_memLp (hp : 0 ≤ m + q - 1) (hL : Measurable L)
    (hB : MemLp B 2 μ) (hpos : ∀ᵐ ω ∂μ, 0 < B ω) :
    MemLp (signal m q L B) 2 μ := by
  refine memLp_of_bounded (a := 0) (b := 1)
    (hpos.mono fun ω h => Ioo_subset_Icc_self (prob_mem_Ioo hp h)) ?_ _
  refine (measurable_prob hp hL hB.aemeasurable.measurable_mk).aestronglyMeasurable.congr ?_
  filter_upwards [hB.aemeasurable.ae_eq_mk] with ω h
  exact congrArg (prob m q (L ω)) h.symm

/-- The mean conditional variance is the mean square of the residual. -/
theorem mean_condVar_eq (hF : F ≤ mΩ) (B : Ω → ℝ) :
    μ[Var[B; μ | F]] = ∫ ω, (B ω - (μ[B | F]) ω) ^ 2 ∂μ :=
  integral_condExp hF

/-- The conditional mean minimizes mean squared error among past-measurable L² estimates. -/
theorem mean_condVar_le (hF : F ≤ mΩ) (hB : MemLp B 2 μ)
    (hU : MemLp U 2 μ) (hUF : Measurable[F] U) :
    μ[Var[B; μ | F]] ≤ ∫ ω, (B ω - U ω) ^ 2 ∂μ := by
  let R := B - μ[B | F]
  let D := μ[B | F] - U
  have hR : MemLp R 2 μ := hB.sub (hB.condExp one_le_two)
  have hD : MemLp D 2 μ := (hB.condExp one_le_two).sub hU
  have hm : StronglyMeasurable[F] D := stronglyMeasurable_condExp.sub hUF.stronglyMeasurable
  have hi : Integrable (R * D) μ := memLp_one_iff_integrable.mp (hR.mul hD)
  have hr : μ[R | F] =ᵐ[μ] 0 := by
    have h := condExp_sub (hB.integrable one_le_two)
      (integrable_condExp (μ := μ) (m := F) (f := B)) F
    rwa [condExp_of_stronglyMeasurable hF stronglyMeasurable_condExp integrable_condExp,
      sub_self] at h
  have hz : ∫ ω, (R * D) ω ∂μ = 0 := by
    rw [← integral_condExp hF, integral_congr_ae
      (condExp_mul_of_stronglyMeasurable_right hm hi (hR.integrable one_le_two)),
      integral_congr_ae (hr.mul (EventuallyEq.refl (ae μ) D)), zero_mul]
    simp
  rw [mean_condVar_eq hF]
  calc
    _ = ∫ ω, (R ω) ^ 2 + 2 * (R * D) ω ∂μ := by
      rw [integral_add hR.integrable_sq (hi.const_mul 2), integral_const_mul, hz, mul_zero,
        add_zero]
      rfl
    _ ≤ _ := by
      apply integral_mono (hR.integrable_sq.add (hi.const_mul 2)) (hB.sub hU).integrable_sq
      intro ω
      simp only [R, D, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
      nlinarith [sq_nonneg ((μ[B | F]) ω - U ω)]

/-- A square-integrable width gives integrable loss on every null-measurable event. -/
theorem integrable_loss (hB : MemLp B 2 μ) {s : Set Ω} (hs : NullMeasurableSet s μ) :
    Integrable (loss B s) μ :=
  (hB.sub (memLp_const (1 : ℝ))).integrable_sq.indicator₀ hs

/-- The paper's predictor applies the clipped inverse to the past conditional signal. -/
def predictor (μ : Measure Ω) (F : MeasurableSpace Ω) (m q δ : ℝ)
    (L B : Ω → ℝ) : Ω → ℝ :=
  predict m q δ L (μ[signal m q L B | F])

section Prediction

variable (hm : 8 ≤ m) (hq : 0 ≤ q) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 8)
  (hqd : q * δ ≤ m / 32) (hF : F ≤ mΩ) (hL : Measurable[F] L)
  (hB : MemLp B 2 μ) (hpos : ∀ᵐ ω ∂μ, 0 < B ω)

include hm hq hδ₀ hδ hqd hL

/-- The predictor uses only the past whenever the previous sum does. -/
theorem measurable_predictor (μ : Measure Ω) (B : Ω → ℝ) :
    Measurable[F] (predictor μ F m q δ L B) :=
  measurable_predict hm hq hδ₀ hδ hqd hL stronglyMeasurable_condExp.measurable

include hF

/-- Clipping bounds the predictor in L² independently of both its inputs. -/
theorem predictor_memLp (B : Ω → ℝ) : MemLp (predictor μ F m q δ L B) 2 μ :=
  memLp_of_bounded (Eventually.of_forall (predict_mem hm hq hδ₀ hδ hqd _ _))
    ((measurable_predictor hm hq hδ₀ hδ hqd hL μ B).mono hF le_rfl).aestronglyMeasurable _

include hB hpos

/-- Mean square error of the predictor with explicit constants for the two tails. -/
theorem integrated_error :
    (∫ ω, (B ω - predictor μ F m q δ L B ω) ^ 2 ∂μ) ≤
      (2 * Real.exp 2) ^ 2 * μ[Var[signal m q L B; μ | F]] +
        4 * μ[loss B (outside δ B)] + μ[loss B (typical m q L)ᶜ] := by
  have hLm := hL.mono hF le_rfl
  have hs := signal_memLp (m := m) (q := q) (by linarith) hLm hB hpos
  have hp := predictor_memLp (μ := μ) hm hq hδ₀ hδ hqd hF hL B
  have hi := (hs.sub (hs.condExp (m := F) one_le_two)).integrable_sq.const_mul
    ((2 * Real.exp 2) ^ 2)
  simp only [Pi.sub_apply] at hi
  have ho : Integrable (loss B (outside δ B)) μ :=
    integrable_loss hB (nullMeasurableSet_lt aemeasurable_const
      (hB.aemeasurable.sub aemeasurable_const).abs)
  have ht : Integrable (loss B (typical m q L)ᶜ) μ :=
    integrable_loss hB (measurableSet_typical hLm).compl.nullMeasurableSet
  rw [mean_condVar_eq hF, ← integral_const_mul, ← integral_const_mul,
    ← integral_add hi (ho.const_mul 4)]
  erw [← integral_add (hi.add (ho.const_mul 4)) ht]
  exact integral_mono (hB.sub hp).integrable_sq ((hi.add (ho.const_mul 4)).add ht)
    (predict_sq_error hm hq hδ₀ hδ hqd L B _)

/-- Integrated conditional variance comparison before substituting any tail bounds. -/
theorem mean_condVar_comparison :
    μ[Var[B; μ | F]] ≤ (2 * Real.exp 2) ^ 2 * μ[Var[signal m q L B; μ | F]] +
      4 * μ[loss B (outside δ B)] + μ[loss B (typical m q L)ᶜ] := by
  have hmP := measurable_predictor hm hq hδ₀ hδ hqd hL μ B
  have hp := predictor_memLp (μ := μ) hm hq hδ₀ hδ hqd hF hL B
  exact (mean_condVar_le hF hB hp hmP).trans
    (integrated_error hm hq hδ₀ hδ hqd hF hL hB hpos)

/-- If each exceptional loss is at most `ε` times the variance, the combined
additive error is at most `5 * ε` times the variance. -/
theorem mean_condVar_tail {ε : ℝ}
    (hwidth : μ[loss B (outside δ B)] ≤ ε * Var[B; μ])
    (hsum : μ[loss B (typical m q L)ᶜ] ≤ ε * Var[B; μ]) :
    μ[Var[B; μ | F]] ≤ (2 * Real.exp 2) ^ 2 * μ[Var[signal m q L B; μ | F]] +
      5 * ε * Var[B; μ] := by
  apply (mean_condVar_comparison hm hq hδ₀ hδ hqd hF hL hB hpos).trans
  linarith only [hwidth, hsum]

end Prediction

/-- A common exponential coefficient for the two exceptional losses. -/
def tailRate (C c m : ℝ) : ℝ := C * Real.exp (-c * m ^ (1 / 6 : ℝ))

/-- Uniformly over the allowed batches, both losses together eventually cost at most
half the retained variance. The threshold depends only on the two tail constants. -/
theorem eventually_absorption {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    ∀ᶠ m : ℝ in atTop, 32 ^ 12 ≤ m ∧ ∀ j : ℕ, (j : ℝ) < m ^ (1 / 4 : ℝ) →
      5 * tailRate C c m * (2 + (j : ℝ)) ≤ 1 / 2 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2) c hc).comp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6))
  have hb := (ht.const_mul (15 * C)).eventually
    (gt_mem_nhds (show 15 * C * 0 < 1 / 2 by norm_num))
  filter_upwards [eventually_ge_atTop ((32 : ℝ) ^ 12), hb] with m hm h
  refine ⟨hm, fun j hj => ?_⟩
  have hm₁ : 1 ≤ m := by linarith
  have hroot := Real.one_le_rpow hm₁ (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hrate : 0 ≤ tailRate C c m := mul_nonneg hC (Real.exp_pos _).le
  calc
    _ ≤ 5 * tailRate C c m * (3 * m ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 15 * C * ((m ^ (1 / 6 : ℝ)) ^ (3 / 2 : ℝ) * Real.exp (-c * m ^ (1 / 6 : ℝ))) := by
      rw [← Real.rpow_mul (by linarith : 0 ≤ m), show (1 / 6 : ℝ) * (3 / 2) = 1 / 4 by norm_num]
      unfold tailRate
      ring
    _ ≤ _ := le_of_lt h

/-- Absorb two losses of relative size `ε` against the given within-batch retention. -/
theorem signal_lower_bound {ε : ℝ} {j : ℕ}
    (hm : 8 ≤ m) (hq : 0 ≤ q) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hqd : q * δ ≤ m / 32)
    (hF : F ≤ mΩ) (hL : Measurable[F] L) (hB : MemLp B 2 μ) (hpos : ∀ᵐ ω ∂μ, 0 < B ω)
    (hwidth : μ[loss B (outside δ B)] ≤ ε * Var[B; μ])
    (hsum : μ[loss B (typical m q L)ᶜ] ≤ ε * Var[B; μ])
    (hretain : Var[B; μ] / (2 + (j : ℝ)) ≤ μ[Var[B; μ | F]])
    (hsmall : 5 * ε * (2 + (j : ℝ)) ≤ 1 / 2) :
    Var[B; μ] / (2 + (j : ℝ)) / (2 * Real.exp 2) ^ 2 ≤
      2 * μ[Var[signal m q L B; μ | F]] := by
  have h := hretain.trans (mean_condVar_tail hm hq hδ₀ hδ hqd hF hL hB hpos hwidth hsum)
  have ha : 10 * ε * Var[B; μ] ≤ Var[B; μ] / (2 + (j : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hsmall (variance_nonneg B μ)]
  rw [div_le_iff₀ (by positivity)]
  linarith only [ha, h]

/-! ## Keeping a binary event -/

/-- Bernoulli relative entropy in nats, used here for interior probabilities. -/
def binaryKL (p r : ℝ) : ℝ :=
  p * Real.log (p / r) + (1 - p) * Real.log ((1 - p) / (1 - r))

/-- Binary Pinsker inequality for two strictly interior probabilities. -/
theorem binaryKL_lower {p r : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    2 * (p - r) ^ 2 ≤ binaryKL p r := by
  let H (t : ℝ) := p * (Real.log p - Real.log t) +
    (1 - p) * (Real.log (1 - p) - Real.log (1 - t)) - 2 * (p - t) ^ 2
  let D (t : ℝ) := (t - p) * (2 * t - 1) ^ 2 / (t * (1 - t))
  have hd (t : ℝ) (h : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt H (D t) t := by
    have ht := h.1.ne'
    have hu := (sub_pos.mpr h.2).ne'
    have hi := hasDerivAt_id' t
    have ha := ((hi.log ht).const_sub (Real.log p)).const_mul p
    have hb := ((((hi.const_sub 1).log hu).const_sub (Real.log (1 - p))).const_mul (1 - p))
    convert! (ha.add hb).sub (((hi.const_sub p).pow 2).const_mul 2) using 1
    unfold D
    field_simp
    ring
  have hmin : H p ≤ H r := by
    rcases le_total p r with h | h
    · have hsub : Icc p r ⊆ Ioo (0 : ℝ) 1 :=
        fun _ ht => ⟨hp.1.trans_le ht.1, ht.2.trans_lt hr.2⟩
      have hmono : MonotoneOn H (Icc p r) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
          (fun _ ht => (hd _ (hsub ht)).continuousAt.continuousWithinAt)
          (fun _ ht => (hd _ (hsub (interior_subset ht))).hasDerivWithinAt) ?_
        intro t ht
        have hmem : t ∈ Icc p r := interior_subset ht
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr hmem.1) (sq_nonneg _))
          (mul_nonneg (hsub hmem).1.le (sub_nonneg.mpr (hsub hmem).2.le))
      exact hmono (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    · have hsub : Icc r p ⊆ Ioo (0 : ℝ) 1 :=
        fun _ ht => ⟨hr.1.trans_le ht.1, ht.2.trans_lt hp.2⟩
      have hanti : AntitoneOn H (Icc r p) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
          (fun _ ht => (hd _ (hsub ht)).continuousAt.continuousWithinAt)
          (fun _ ht => (hd _ (hsub (interior_subset ht))).hasDerivWithinAt) ?_
        intro t ht
        have hmem : t ∈ Icc r p := interior_subset ht
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmem.2) (sq_nonneg _))
          (mul_nonneg (hsub hmem).1.le (sub_nonneg.mpr (hsub hmem).2.le))
      exact hanti (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  rw [binaryKL, Real.log_div hp.1.ne' hr.1.ne',
    Real.log_div (sub_pos.mpr hp.2).ne' (sub_pos.mpr hr.2).ne']
  exact sub_nonneg.mp ((show H p = 0 by simp [H]).symm.le.trans hmin)

open InformationTheory

section Event

variable {ν : Measure Ω} [IsProbabilityMeasure ν] {s : Set Ω}

/-- Jensen on a single event of positive reference probability, under finite KL. -/
theorem kl_event_part (hac : μ ≪ ν) (hint : Integrable (llr μ ν) μ) (hs : 0 < ν.real s) :
    μ.real s * Real.log (μ.real s / ν.real s) + ν.real s - μ.real s ≤
      ∫ x in s, klFun (μ.rnDeriv ν x).toReal ∂ν := by
  have : NeZero (ν.restrict s) := by
    refine ⟨fun he => hs.ne' ?_⟩
    rw [← measureReal_restrict_apply_univ, he]
    simp
  have hi := (integrable_klFun_rnDeriv_iff hac).mpr hint
  have h := convexOn_klFun.map_average_le (μ := ν.restrict s)
    (f := fun x => (μ.rnDeriv ν x).toReal) continuous_klFun.continuousOn isClosed_Ici
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    (Measure.integrable_toReal_rnDeriv.integrableOn) hi.integrableOn
  rw [setAverage_eq, Measure.setIntegral_toReal_rnDeriv hac,
    setAverage_eq, smul_eq_mul, smul_eq_mul, ← div_eq_inv_mul, ← div_eq_inv_mul] at h
  apply le_trans _ ((le_div_iff₀ hs).mp h)
  rw [klFun_apply]
  field_simp
  exact le_of_eq (by ring)

/-- Data processing for the partition into an event and its complement, assuming finite
relative entropy and an interior reference probability. -/
theorem binaryKL_le_klDiv (hs : MeasurableSet s) (hr : ν.real s ∈ Ioo (0 : ℝ) 1)
    (hfin : klDiv μ ν ≠ ∞) :
    binaryKL (μ.real s) (ν.real s) ≤ (klDiv μ ν).toReal := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp hfin
  have hc : 0 < ν.real sᶜ := by rw [probReal_compl_eq_one_sub hs]; exact sub_pos.mpr hr.2
  have h := add_le_add (kl_event_part hac hint hr.1) (kl_event_part hac hint hc)
  rw [integral_add_compl hs ((integrable_klFun_rnDeriv_iff hac).mpr hint),
    probReal_compl_eq_one_sub hs, probReal_compl_eq_one_sub hs] at h
  rw [toReal_klDiv_eq_integral_klFun hac, binaryKL]
  linarith only [h]

/-- Event Pinsker inequality. Only the first probability must be interior.
An infinite KL divergence is allowed. -/
theorem event_pinsker (hs : MeasurableSet s) (hp : μ.real s ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (2 * (μ.real s - ν.real s) ^ 2) ≤ klDiv μ ν := by
  by_cases hfin : klDiv μ ν = ∞
  · exact hfin.symm ▸ le_top
  have hac := (klDiv_ne_top_iff.mp hfin).1
  have hpos (t : Set Ω) (h : 0 < μ.real t) : 0 < ν.real t := by
    refine lt_of_le_of_ne measureReal_nonneg fun he => h.ne' ?_
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
      (hac ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp he.symm))
  have hr : ν.real s ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hpos _ hp.1, sub_pos.mp ?_⟩
    rw [← probReal_compl_eq_one_sub hs]
    apply hpos
    rw [probReal_compl_eq_one_sub hs]
    exact sub_pos.mpr hp.2
  exact (ENNReal.ofReal_le_ofReal ((binaryKL_lower hp hr).trans
    (binaryKL_le_klDiv hs hr hfin))).trans_eq (ENNReal.ofReal_toReal hfin)

end Event

/-! ## Information in a new real observation -/

/-- Divergence of real-valued Markov kernels is measurable, including on the
measurable set where absolute continuity fails. -/
theorem measurable_klDiv_kernel (K H : Kernel Ω ℝ) [IsMarkovKernel K] [IsMarkovKernel H] :
    Measurable (fun ω => klDiv (K ω) (H ω)) := by
  have hm : Measurable (fun p : Ω × ℝ =>
      ENNReal.ofReal (klFun (K.rnDeriv H p.1 p.2).toReal)) :=
    (measurable_klFun.comp (K.measurable_rnDeriv H).ennreal_toReal).ennreal_ofReal
  let D := fun ω => ∫⁻ x, ENNReal.ofReal (klFun (K.rnDeriv H ω x).toReal) ∂H ω
  have hD : Measurable D := hm.lintegral_kernel_prod_right' (κ := H)
  have hp : Measurable ({ω | K ω ≪ H ω}.piecewise D (fun _ => ∞)) :=
    hD.piecewise (K.measurableSet_absolutelyContinuous H) measurable_const
  convert! hp using 1
  ext ω
  by_cases h : K ω ≪ H ω
  · rw [piecewise_eq_of_mem _ _ _ (show ω ∈ {ω | K ω ≪ H ω} from h)]
    unfold D
    rw [klDiv_eq_lintegral_klFun_of_ac h]
    apply lintegral_congr_ae
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := H) (a := ω)] with x hx
    rw [hx]
  · rw [klDiv_of_not_ac h,
      piecewise_eq_of_notMem _ _ _ (show ω ∉ {ω | K ω ≪ H ω} from h)]

/-- For real-valued Markov kernels the joint divergence equals the integral of the
pointwise divergences. No integrability assumption or finite divergence is needed. -/
theorem lintegral_klDiv_eq_joint (μ : Measure Ω) [IsFiniteMeasure μ]
    (K H : Kernel Ω ℝ) [IsMarkovKernel K] [IsMarkovKernel H] :
    (∫⁻ ω, klDiv (K ω) (H ω) ∂μ) = klDiv (μ ⊗ₘ K) (μ ⊗ₘ H) := by
  by_cases hac : μ ⊗ₘ K ≪ μ ⊗ₘ H
  · rw [klDiv_eq_lintegral_klFun_of_ac hac]
    have hr : (fun p => ENNReal.ofReal
        (klFun (((μ ⊗ₘ K).rnDeriv (μ ⊗ₘ H)) p).toReal)) =ᵐ[μ ⊗ₘ H]
        (fun p => ENNReal.ofReal (klFun (K.rnDeriv H p.1 p.2).toReal)) := by
      filter_upwards [rnDeriv_measure_compProd_right μ K H] with p hp
      rw [hp]
    have hm : Measurable (fun p : Ω × ℝ =>
        ENNReal.ofReal (klFun (K.rnDeriv H p.1 p.2).toReal)) :=
      (measurable_klFun.comp (K.measurable_rnDeriv H).ennreal_toReal).ennreal_ofReal
    rw [lintegral_congr_ae hr, Measure.lintegral_compProd hm]
    apply lintegral_congr_ae
    filter_upwards [hac.kernel_of_compProd] with ω hω
    rw [klDiv_eq_lintegral_klFun_of_ac hω]
    apply lintegral_congr_ae
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := H) (a := ω)] with x hx
    simp only [hx]
  · rw [klDiv_of_not_ac hac]
    by_contra hfin
    apply hac
    exact Measure.absolutelyContinuous_compProd_right_iff.mpr
      ((ae_lt_top (measurable_klDiv_kernel K H) hfin).mono
        fun ω hω => (klDiv_ne_top_iff.mp hω.ne).1)

/-- Conditional distribution of `Z` given `F`, viewed as a kernel on the original space. -/
def lawGiven (μ : Measure Ω) [IsProbabilityMeasure μ] (hF : F ≤ mΩ) (Z : Ω → ℝ) :
    Kernel Ω ℝ :=
  (@condDistrib Ω Ω ℝ _ _ _ mΩ F Z id μ _).comap id (measurable_id'' hF)

/-- The conditional distribution is a Markov kernel on the original space. -/
instance lawGiven_markov (hF : F ≤ mΩ) (Z : Ω → ℝ) :
    IsMarkovKernel (lawGiven μ hF Z) := by
  unfold lawGiven
  infer_instance

variable {Z : Ω → ℝ}

/-- Event probabilities of the regular conditional distribution are conditional means. -/
theorem lawGiven_event (hF : F ≤ mΩ) (hZ : Measurable Z) {s : Set ℝ} (hs : MeasurableSet s) :
    (fun ω => (lawGiven μ hF Z ω).real s) =ᵐ[μ] μ⟦Z ⁻¹' s | F⟧ := by
  have h := condDistrib_ae_eq_condExp (μ := μ) (measurable_id'' hF) hZ hs
  rw [MeasurableSpace.comap_id] at h
  exact h

/-- Conditional information gain from enlarging the past `F` to `G`. The two joint laws
have the same history marginal and respective observation kernels given `G` and `F`. -/
def information (μ : Measure Ω) [IsProbabilityMeasure μ] (hF : F ≤ mΩ) (hG : G ≤ mΩ)
    (Z : Ω → ℝ) : ℝ≥0∞ :=
  klDiv (μ ⊗ₘ lawGiven μ hG Z) (μ ⊗ₘ lawGiven μ hF Z)

/-- If the conditional probability of exceeding one given `G` is `U`, its conditional
mean given `F ≤ G` is the exceedance probability given the past alone. -/
theorem past_exceedance (hFG : F ≤ G) (hG : G ≤ mΩ) (hZ : Measurable Z)
    (hlaw : μ⟦Z ⁻¹' Ioi 1 | G⟧ =ᵐ[μ] U) :
    (fun ω => (lawGiven μ (hFG.trans hG) Z ω).real (Ioi 1)) =ᵐ[μ] μ[U | F] := by
  refine (lawGiven_event _ hZ measurableSet_Ioi).trans ?_
  exact (condExp_condExp_of_le hFG hG).symm.trans (condExp_congr_ae hlaw)

/-- Keeping the event `Z > 1` gives the pointwise divergence bound between the
two observation laws when the richer conditional probability is interior a.s. -/
theorem pointwise_kl_lower (hFG : F ≤ G) (hG : G ≤ mΩ) (hZ : Measurable Z)
    (hlaw : μ⟦Z ⁻¹' Ioi 1 | G⟧ =ᵐ[μ] U) (hu : ∀ᵐ ω ∂μ, U ω ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂μ, ENNReal.ofReal (2 * (U ω - (μ[U | F]) ω) ^ 2) ≤
      klDiv (lawGiven μ hG Z ω) (lawGiven μ (hFG.trans hG) Z ω) := by
  filter_upwards [(lawGiven_event hG hZ measurableSet_Ioi).trans hlaw,
    past_exceedance hFG hG hZ hlaw, hu] with ω ha hb hc
  change (lawGiven μ hG Z ω).real (Ioi 1) = U ω at ha
  change (lawGiven μ (hFG.trans hG) Z ω).real (Ioi 1) = (μ[U | F]) ω at hb
  rw [← ha, ← hb]
  exact event_pinsker measurableSet_Ioi (ha.symm ▸ hc)

/-- The event bound integrated over histories. The conditional information can be infinite. -/
theorem information_ge_twice_mean_condVar (hFG : F ≤ G) (hG : G ≤ mΩ) (hZ : Measurable Z)
    (hlaw : μ⟦Z ⁻¹' Ioi 1 | G⟧ =ᵐ[μ] U) (hu : ∀ᵐ ω ∂μ, U ω ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (2 * μ[Var[U; μ | F]]) ≤ information μ (hFG.trans hG) hG Z := by
  have hU : MemLp U 2 μ := memLp_of_bounded (hu.mono fun _ h => Ioo_subset_Icc_self h)
    ((stronglyMeasurable_condExp.mono hG).aestronglyMeasurable.congr hlaw) _
  have hi : Integrable (fun ω => 2 * (U ω - (μ[U | F]) ω) ^ 2) μ :=
    (hU.sub (hU.condExp one_le_two)).integrable_sq.const_mul 2
  rw [mean_condVar_eq (hFG.trans hG), ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ => mul_nonneg (by norm_num) (sq_nonneg _))]
  exact (lintegral_mono_ae (pointwise_kl_lower hFG hG hZ hlaw hu)).trans_eq
    (lintegral_klDiv_eq_joint μ _ _)

/-- One observation in batch `j+1`. The model input identifies its conditional
exceedance probability given the past and the other blocks. The other inputs are
the two tail bounds, retained variance and the scalar absorption condition. -/
theorem information_lower_bound {ε : ℝ} {j : ℕ}
    (hm : 8 ≤ m) (hq : 0 ≤ q) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hqd : q * δ ≤ m / 32)
    (hFG : F ≤ G) (hG : G ≤ mΩ) (hL : Measurable[F] L) (hB : MemLp B 2 μ)
    (hpos : ∀ᵐ ω ∂μ, 0 < B ω) (hZ : Measurable Z)
    (hlaw : μ⟦Z ⁻¹' Ioi 1 | G⟧ =ᵐ[μ] signal m q L B)
    (hwidth : μ[loss B (outside δ B)] ≤ ε * Var[B; μ])
    (hsum : μ[loss B (typical m q L)ᶜ] ≤ ε * Var[B; μ])
    (hretain : Var[B; μ] / (2 + (j : ℝ)) ≤ μ[Var[B; μ | F]])
    (hsmall : 5 * ε * (2 + (j : ℝ)) ≤ 1 / 2) :
    ENNReal.ofReal (Var[B; μ] / (2 + (j : ℝ)) / (2 * Real.exp 2) ^ 2) ≤
      information μ (hFG.trans hG) hG Z := by
  have hv := signal_lower_bound hm hq hδ₀ hδ hqd (hFG.trans hG) hL hB hpos
    hwidth hsum hretain hsmall
  exact (ENNReal.ofReal_le_ofReal hv).trans
    (information_ge_twice_mean_condVar hFG hG hZ hlaw
      (hpos.mono fun ω h => prob_mem_Ioo (by linarith) h))

section Variables

variable {α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
  {P : Ω → α} {X : Ω → β}

/-- Conditioning on the σ-algebra generated by a variable agrees a.s. with evaluating
its regular conditional distribution. Rational thresholds suffice for real observations. -/
theorem lawGiven_comap (hP : Measurable P) (hZ : Measurable Z) :
    (fun ω => lawGiven μ hP.comap_le Z ω) =ᵐ[μ] fun ω => condDistrib Z P μ (P ω) := by
  have hh (r : ℚ) : ∀ᵐ ω ∂μ, lawGiven μ hP.comap_le Z ω (Iic (r : ℝ)) =
      condDistrib Z P μ (P ω) (Iic (r : ℝ)) := by
    have ha := lawGiven_event (μ := μ) hP.comap_le hZ (measurableSet_Iic (a := (r : ℝ)))
    have hb := condDistrib_ae_eq_condExp (μ := μ) hP hZ (measurableSet_Iic (a := (r : ℝ)))
    filter_upwards [ha.trans hb.symm] with ω hω
    exact (ofReal_measureReal (measure_ne_top _ _)).symm.trans
      ((congrArg ENNReal.ofReal hω).trans (ofReal_measureReal (measure_ne_top _ _)))
  filter_upwards [ae_all_iff.mpr hh] with ω hω
  refine ext_of_generate_finite _ Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat
    ?_ (by simp)
  intro s hs
  obtain ⟨r, hr⟩ := mem_iUnion.mp hs
  rw [mem_singleton_iff.mp hr]
  exact hω r

/-- Conditional mutual information of `Z` and `X` given `P`. The reference law keeps
the pair `(P,X)` and draws a fresh observation from its conditional law given only `P`. -/
def conditionalMutualInfo (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Ω → α) (X : Ω → β) (Z : Ω → ℝ) : ℝ≥0∞ :=
  klDiv (μ.map fun ω => ((P ω, X ω), Z ω))
    ((μ.map fun ω => (P ω, X ω)) ⊗ₘ
      (condDistrib Z P μ).comap (Prod.fst : α × β → α) measurable_fst)

/-- The σ-algebra expression is exactly conditional mutual information when the
past is generated by `P` and the other blocks are `X`. -/
theorem information_eq_conditionalMutualInfo (hP : Measurable P) (hX : Measurable X)
    (hZ : Measurable Z) :
    information μ hP.comap_le (hP.prodMk hX).comap_le Z = conditionalMutualInfo μ P X Z := by
  let Y := fun ω => (P ω, X ω)
  have hY : Measurable Y := hP.prodMk hX
  let H : Kernel (α × β) ℝ := (condDistrib Z P μ).comap Prod.fst measurable_fst
  have hj : μ.map (fun ω => ((P ω, X ω), Z ω)) = μ.map Y ⊗ₘ condDistrib Z Y μ :=
    (compProd_map_condDistrib hY.aemeasurable hZ.aemeasurable).symm
  rw [conditionalMutualInfo, hj, information, ← lintegral_klDiv_eq_joint,
    ← lintegral_klDiv_eq_joint, lintegral_map (measurable_klDiv_kernel (condDistrib Z Y μ) H) hY]
  apply lintegral_congr_ae
  filter_upwards [lawGiven_comap (μ := μ) hY hZ, lawGiven_comap (μ := μ) hP hZ] with ω hy hp
  exact congrArg₂ klDiv hy hp

/-- Section 2, one observation. The bound is uniform in the count and batch for
all sufficiently large block sizes. The past is `P`, the other blocks are `X`, and
the two tail hypotheses concern the central width and the previous sum. -/
theorem paper_information {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    ∀ᶠ m : ℝ in atTop, ∀ {q : ℝ} {j : ℕ} {P : Ω → α} {X : Ω → β} {L B Z : Ω → ℝ},
      0 ≤ q → q ≤ m ^ (5 / 4 : ℝ) → (j : ℝ) < m ^ (1 / 4 : ℝ) →
      Measurable P → Measurable X → Measurable Z →
      Measurable[mα.comap P] L →
      MemLp B 2 μ → (∀ᵐ ω ∂μ, 0 < B ω) →
      (μ⟦Z ⁻¹' Ioi 1 | (mα.prod mβ).comap
        (fun ω => (P ω, X ω))⟧ =ᵐ[μ] signal m q L B) →
      μ[loss B (outside (m ^ (-(1 / 3) : ℝ)) B)] ≤ tailRate C c m * Var[B; μ] →
      μ[loss B (typical m q L)ᶜ] ≤ tailRate C c m * Var[B; μ] →
      Var[B; μ] / (2 + (j : ℝ)) ≤
        μ[Var[B; μ | mα.comap P]] →
      ENNReal.ofReal (Var[B; μ] / (2 + (j : ℝ)) / (2 * Real.exp 2) ^ 2) ≤
        conditionalMutualInfo μ P X Z := by
  filter_upwards [eventually_absorption hC hc] with m hm
  intro q j P X L B Z hq hcount hj hP hX hZ hL hB hpos hlaw hwidth hsum hretain
  obtain ⟨hm₈, _, hδ, hqd⟩ := paper_scale_bounds hm.1 hcount
  have hm₀ : 0 < m := by linarith
  have hFG : mα.comap P ≤ (mα.prod mβ).comap (fun ω => (P ω, X ω)) := by
    rw [MeasurableSpace.comap_prodMk]
    exact le_sup_left
  rw [← information_eq_conditionalMutualInfo hP hX hZ]
  exact information_lower_bound hm₈ hq (by positivity) hδ hqd hFG (hP.prodMk hX).comap_le
    hL hB hpos hZ hlaw hwidth hsum hretain (hm.2 j hj)

end Variables

/-! ## Obtaining the event probability from the model -/

/-- The rate law with density proportional to `weight m q l` on `(0,b]`. -/
def rateLaw (m q l b : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 b)).withDensity fun x =>
    ENNReal.ofReal (weight m q l x / mass m q l b)

/-- The normalized density integrates to one for positive cutoff and nonnegative exponent. -/
theorem rateLaw_probability {b : ℝ} (l : ℝ) (hp : 0 ≤ m + q - 1) (hb : 0 < b) :
    IsProbabilityMeasure (rateLaw m q l b) := by
  have hi : Integrable (weight m q l) (volume.restrict (Ioc 0 b)) :=
    (weight_continuous hp).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmass := mass_pos (l := l) hp hb
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 b)] fun x => weight m q l x / mass m q l b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact div_nonneg (weight_pos hx.1).le hmass.le
  constructor
  rw [rateLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) hn, integral_div,
    ← intervalIntegral.integral_of_le hb.le]
  exact (congrArg ENNReal.ofReal (div_self hmass.ne')).trans ENNReal.ofReal_one

/-- For positive cutoff and nonnegative exponent the rate mixture of exponential
survival probabilities is exactly the quotient used by the inverse. -/
theorem integral_rateLaw {b : ℝ} (l : ℝ) (hp : 0 ≤ m + q - 1) (hb : 0 < b) :
    (∫ x, Real.exp (-x) ∂rateLaw m q l b) = prob m q l b := by
  have hf : Measurable (fun x => ENNReal.ofReal (weight m q l x / mass m q l b)) :=
    ((weight_continuous hp).measurable.div measurable_const).ennreal_ofReal
  rw [rateLaw, integral_withDensity_eq_integral_toReal_smul hf
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), prob, numerator,
    intervalIntegral.integral_of_le hb.le, ← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := b))]
    with x hx
  rw [smul_eq_mul, ENNReal.toReal_ofReal
    (div_nonneg (weight_pos hx.1).le (mass_pos hp hb).le)]
  ring

/-- For a positive rate the exponential observation exceeds one with probability
`exp (-r)`. -/
theorem exponential_exceedance {r : ℝ} (hr : 0 < r) :
    (expMeasure r).real (Ioi 1) = Real.exp (-r) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    cdf_expMeasure_eq hr, ite_eq_left zero_le_one, mul_one, sub_sub_cancel]

/-- From the conditional truncated rate density given `G` and exponential sampling
given a refinement `H` that reveals the rate, derive the event law for the predictor. -/
theorem exceedance_of_rate_law {H : MeasurableSpace Ω} {R : Ω → ℝ}
    (hp : 0 ≤ m + q - 1) (hGH : G ≤ H) (hH : H ≤ mΩ)
    (hZ : Measurable[mΩ] Z) (hR : Measurable[mΩ] R) (hr : ∀ᵐ ω ∂μ, 0 < R ω)
    (hb : ∀ᵐ ω ∂μ, 0 < B ω)
    (hsample : ∀ᵐ ω ∂μ, lawGiven μ hH Z ω = expMeasure (R ω))
    (hrate : ∀ᵐ ω ∂μ, lawGiven μ (hGH.trans hH) R ω = rateLaw m q (L ω) (B ω)) :
    μ⟦Z ⁻¹' Ioi 1 | G⟧ =ᵐ[μ] signal m q L B := by
  have he : μ⟦Z ⁻¹' Ioi 1 | H⟧ =ᵐ[μ] (fun ω => Real.exp (-(R ω))) := by
    apply (lawGiven_event hH hZ measurableSet_Ioi).symm.trans
    filter_upwards [hsample, hr] with ω hs h
    exact (congrArg (fun ν : Measure ℝ => ν.real (Ioi 1)) hs).trans (exponential_exceedance h)
  have hi : Integrable (fun ω => Real.exp (-(R ω))) μ := integrable_condExp.congr he
  have hc := condExp_ae_eq_integral_condDistrib (μ := μ) (measurable_id'' (hGH.trans hH))
    hR.aemeasurable (f := fun x => Real.exp (-x)) continuous_id.neg.rexp.stronglyMeasurable hi
  rw [MeasurableSpace.comap_id] at hc
  refine (condExp_condExp_of_le hGH hH).symm.trans ((condExp_congr_ae he).trans (hc.trans ?_))
  filter_upwards [hrate, hb] with ω hd h
  change (∫ x, Real.exp (-x) ∂lawGiven μ (hGH.trans hH) R ω) = prob m q (L ω) (B ω)
  rw [hd, integral_rateLaw _ hp h]

/-! ## Summation over retained batches -/

/-- Sum a single block's one-observation bound over its first `n` batches of length `l`.
The remaining batches up to `N` can be discarded by nonnegativity. -/
theorem batch_information_sum {n N l : ℕ} {v : ℝ} (hn : n ≤ N) (hv : 0 ≤ v)
    (I : ℕ → Fin l → ℝ≥0∞)
    (hI : ∀ j < n, ∀ a, ENNReal.ofReal (v / (2 + (j : ℝ)) / (2 * Real.exp 2) ^ 2) ≤ I j a) :
    ENNReal.ofReal ((l : ℝ) * (∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 2)) * v /
      (2 * Real.exp 2) ^ 2) ≤ ∑ j ∈ Finset.range N, ∑ a, I j a := by
  have he : (l : ℝ) * (∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 2)) * v /
      (2 * Real.exp 2) ^ 2 =
      ∑ j ∈ Finset.range n, ∑ _a : Fin l, v / (2 + (j : ℝ)) / (2 * Real.exp 2) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [he, ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
    (fun _ _ _ => zero_le))
  refine Finset.sum_le_sum fun j hj => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  exact Finset.sum_le_sum fun a _ => hI j (Finset.mem_range.mp hj) a

/-- Combine the information budget and the harmonic estimate for each block.
Here `I i j a` is the conditional information of observation `a` in batch `j+1`. -/
theorem information_budget_lower_bound {ι : Type*} [Fintype ι] {N : ℕ}
    (m n l : ι → ℕ) (v : ι → ℝ) (I : (i : ι) → ℕ → Fin (l i) → ℝ≥0∞) {D : ℝ≥0∞}
    (hn : ∀ i, n i ≤ N) (hv : ∀ i, 0 ≤ v i)
    (hI : ∀ i, ∀ j < n i, ∀ a,
      ENNReal.ofReal (v i / (2 + (j : ℝ)) / (2 * Real.exp 2) ^ 2) ≤ I i j a)
    (hharm : ∀ i, (m i : ℝ) * Real.log (m i) / 32 ≤
      (l i : ℝ) * (∑ j ∈ Finset.range (n i), 1 / ((j : ℝ) + 2)))
    (hbudget : (∑ j ∈ Finset.range N, ∑ i, ∑ a, I i j a) ≤ D) :
    ENNReal.ofReal ((∑ i, (m i : ℝ) * Real.log (m i) * v i) /
      (32 * (2 * Real.exp 2) ^ 2)) ≤ D := by
  apply le_trans _ hbudget
  rw [Finset.sum_comm, Finset.sum_div, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_le_sum fun i _ => le_trans ?_
      (batch_information_sum (hn i) (hv i) (I i) (hI i))
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (m i : ℝ) * Real.log (m i) / 32 * v i / (2 * Real.exp 2) ^ 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hharm i) (hv i))
        (sq_nonneg _)
  · intro i _
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
      (hv i)) (by positivity)

end BlockMax.Estimate
