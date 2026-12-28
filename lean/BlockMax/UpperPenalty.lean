-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.IntervalResidual
public import BlockMax.UpperAverage

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal
namespace BlockMax.UpperMatrix
open PairLaw FixedRate Scalar LeaveOne ReadBlock ConditionalCube
variable {d : ℕ} {b c : ℝ}

/-- A constant offset makes the test nonnegative for Tonelli's theorem.
It cancels under the two probability laws. -/
def shifted (i : Fin d) (z : Sample d) :=
  (d:ℝ) * penalty d (weight i (mid z.2.2)) (mid z.2.2 i)
    (dif z.2.2 i) (H z.1 z.2.1) + (d:ℝ)^2

lemma shifted_nonneg (i : Fin d) (z : Sample d) : 0 ≤ shifted i z := by
  let s := mid z.2.2
  have hp := LeaveOne.weight_pos i s
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr (pow_pos hp 2))
  rw [Real.log_inv, ← inv_pow] at hl
  have hw := inv_sq_le_dim i s
  have hn : -(d:ℝ) ≤ penalty d (weight i s) (s i) (dif z.2.2 i) (H z.1 z.2.1) := by
    unfold penalty
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (by linarith only [hl,hw])
      (by positivity)) (by positivity)
  unfold shifted
  unfold s at hn
  linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) d)]

lemma measurable_shifted (i : Fin d) : Measurable (shifted i) := by
  have hm : Measurable (fun z : Sample d => mid z.2.2) :=
    meas_split.fst.comp measurable_snd.snd
  have ht : Measurable (fun z : Sample d => dif z.2.2) :=
    meas_split.snd.comp measurable_snd.snd
  have hu := (measurable_weight i).comp hm
  have hh : Measurable (fun z : Sample d => H z.1 z.2.1) :=
    (measurable_fst.sub measurable_snd.fst).div_const _
  have hr := ((measurable_pi_apply i).comp ht).sub
    ((measurable_direction.comp ((measurable_pi_apply i).comp hm)).mul hh)
  exact (measurable_const.mul ((((hu.pow_const 2).log).add
    ((measurable_const.mul (hr.pow_const 2)).div (hu.pow_const 2))).add
      (measurable_const.mul (hu.inv.pow_const 2)))).add measurable_const

def ceilingCost (b c : ℝ) (i : Fin d) (s : Fin d → ℝ) :=
  (d:ℝ) * (Real.log (weight i s ^ 2) + ℓ b c (s i) ^ 2 / weight i s ^ 2) +
    ((d:ℝ) * step d ^ 2) * ((weight i s)⁻¹ ^ 2) + 48 * allowance d b c + (d:ℝ)^2

lemma local_bound (b c : ℝ) (s : Fin d → ℝ)
    (hv : 0 < volume (sectionBox b c s)) (i : Fin d) :
    Integrable (fun t => shifted i (b,c,s+t,s-t)) (uniform (sectionBox b c s)) ∧
    (∫ t, shifted i (b,c,s+t,s-t) ∂uniform (sectionBox b c s)) ≤ ceilingCost b c i s := by
  let S := sectionBox b c s
  have hk : IsCompact S := PairSlice.isCompact_slice _ _ _
  let _ : IsProbabilityMeasure (uniform S) := MidpointLaw.uniform_probability hv hk.measure_lt_top
  let f := fun t : Fin d → ℝ => 3 * (t i - direction (s i) * H b c)^2
  let u := weight i s
  let g := fun t => (d:ℝ) * (Real.log (u^2) + f t / u^2 + step d^2 * u⁻¹^2) + (d:ℝ)^2
  have hf : Integrable f (uniform S) := CompactMean.integrable (μ := uniform S) hk
    (Measure.ae_smul_measure (ae_restrict_mem hk.measurableSet) _) (by unfold f; fun_prop)
  have h₁ : Integrable (fun t => Real.log (u^2) + f t / u^2) (uniform S) :=
    (integrable_const _).add (hf.div_const _)
  have h₂ : Integrable (fun t => Real.log (u^2) + f t / u^2 + step d^2 * u⁻¹^2) (uniform S) :=
    h₁.add (integrable_const _)
  have he : (fun t => shifted i (b,c,s+t,s-t)) = g := by
    funext t
    have hm : mid (s+t,s-t) = s := congrArg Prod.fst (split_join (s,t))
    have ht : dif (s+t,s-t) = t := congrArg Prod.snd (split_join (s,t))
    simp only [shifted,hm,ht]
    rfl
  rw [he]
  refine ⟨(h₂.const_mul _).add (integrable_const _),?_⟩
  change (∫ t, g t ∂uniform S) ≤ _
  have hx : (∫ t, f t ∂uniform S) = ℓ b c (s i)^2 + 3 * centerErr b c (s i)^2 :=
    conditional_square b c s hv i
  unfold g
  rw [integral_add (h₂.const_mul _) (integrable_const _),integral_const_mul,
    integral_add h₁ (integrable_const _),integral_add (integrable_const _) (hf.div_const _),
    integral_div,hx]
  simp only [integral_const,probReal_univ,one_smul]
  unfold u ceilingCost
  rw [add_div]
  linarith only [bias_le b c i s]


local notation "lawD" => BlockEstimator.law d b c
local notation "rawD" => Measure.prod (uniform (cube d b)) (uniform (cube d c))

lemma bound_law (ht : 0 < rate d) (hb : 0 < b) (hc : 0 < c) {C : ℝ} (i : Fin d)
    (hinv : (∫ s, (weight i s)⁻¹ ^ 2 ∂lawD) ≤ C * Real.log d * allowance d b c)
    (hcost : d * (∫ s, Real.log (weight i s ^ 2) + ℓ b c (s i) ^ 2 / weight i s ^ 2 ∂lawD) ≤
      d * ((b - 1) + (c - 1)) + C * allowance d b c) :
    Integrable (ceilingCost b c i) lawD ∧
    (∫ s, ceilingCost b c i s ∂lawD) ≤
      (2*C+48) * allowance d b c + (d:ℝ)*((b-1)+(c-1)) + (d:ℝ)^2 := by
  let _ := LeaveOne.law_probability d hb hc
  have ha := (LeaveOne.integrable_cost (μ := lawD) hb c i).const_mul (d:ℝ)
  have hq := (LeaveOne.integrable_inv_sq (μ := lawD) i).const_mul ((d:ℝ)*step d^2)
  have hh : Integrable (fun s =>
      (d:ℝ) * (Real.log (weight i s ^ 2) + ℓ b c (s i) ^ 2 / weight i s ^ 2) +
      ((d:ℝ)*step d^2) * ((weight i s)⁻¹ ^ 2)) lawD := ha.add hq
  have hi : Integrable (fun s =>
      (d:ℝ) * (Real.log (weight i s ^ 2) + ℓ b c (s i) ^ 2 / weight i s ^ 2) +
      ((d:ℝ)*step d^2) * ((weight i s)⁻¹ ^ 2) + 48*allowance d b c) lawD :=
    hh.add (integrable_const _)
  refine ⟨hi.add (integrable_const _),?_⟩
  unfold ceilingCost
  rw [integral_add hi (integrable_const _),integral_add hh (integrable_const _),
    integral_add ha hq,integral_const_mul,integral_const_mul]
  simp only [integral_const,probReal_univ,one_smul]
  have hx : (d:ℝ) * step d^2 * (C * Real.log d * allowance d b c) = C * allowance d b c := by
    rw [step,inv_pow,Real.sq_sqrt ht.le]
    calc
      _ = rate d * (rate d)⁻¹ * (C*allowance d b c) := by unfold rate; ring
      _ = _ := by rw [mul_inv_cancel₀ ht.ne',one_mul]
  linarith only [hcost,hx,mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ (d:ℝ)*step d^2)]

lemma cube_penalty (hb : 0 < b) (hc : 0 < c) (i : Fin d)
    (hi : Integrable (ceilingCost b c i) lawD) :
    Integrable (fun p => shifted i (b,c,p)) rawD ∧
    (∫ p, shifted i (b,c,p) ∂rawD) ≤ ∫ s, ceilingCost b c i s ∂lawD := by
  have hf : Measurable (fun p : Pair (Fin d) => shifted i (b,c,p)) :=
    (measurable_shifted i).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hn : ∀ p : Pair (Fin d), 0 ≤ shifted i (b,c,p) := fun _ => shifted_nonneg _ _
  have hp : ∀ᵐ s ∂lawD, 0 < volume (sectionBox b c s) := by
    unfold BlockEstimator.law
    rw [← PairSlice.withDensity_eq_pi (a := fun _ => b) (b := fun _ => c)
      (fun _ => hb) (fun _ => hc)]
    rw [ae_withDensity_iff (PairSlice.measurable_prod_f _ _)]
    filter_upwards with s hs
    rw [PairSlice.ofReal_prod_f (fun _ => hb) (fun _ => hc)] at hs
    exact pos_iff_ne_zero.mpr fun hz => hs (by unfold sectionBox at hz; simp [hz])
  have hu : 0 ≤ᵐ[lawD] ceilingCost b c i := hp.mono fun s h =>
    (integral_nonneg fun _ => shifted_nonneg _ _).trans (local_bound b c s h i).2
  have he : (∫⁻ p, ENNReal.ofReal (shifted i (b,c,p)) ∂rawD) ≤
      ENNReal.ofReal (∫ s, ceilingCost b c i s ∂lawD) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi hu]
    refine le_trans (le_of_eq (PairSlice.lintegral_uniform_prod (a := fun _ => b)
      (b := fun _ => c) (fun _ => hb) (fun _ => hc) hf.ennreal_ofReal)) ?_
    rw [PairSlice.withDensity_eq_pi (fun _ => hb) (fun _ => hc)]
    apply lintegral_mono_ae
    filter_upwards [hp] with s hs
    obtain ⟨hl,hq⟩ := local_bound b c s hs i
    exact (ofReal_integral_eq_lintegral_ofReal hl (ae_of_all _ fun _ => shifted_nonneg _ _)).symm.le.trans
      (ENNReal.ofReal_le_ofReal hq)
  have hj := (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
    (ae_of_all _ hn)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)
  rw [← ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ hn),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hu)] at he
  exact ⟨hj,he⟩

end BlockMax.UpperMatrix
