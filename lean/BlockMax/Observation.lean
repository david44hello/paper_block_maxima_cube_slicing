-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.SignalLoss
public import BlockMax.SymbolScale
public import BlockMax.SymbolJensen
public import BlockMax.ChainProof

@[expose] public section
noncomputable section

open MeasureTheory Filter
namespace BlockMax
namespace Symbols
open Channel SymbolJensen Exponential

variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)} {c : ℝ}

/-- Prediction from the observations preceding a slot, in mean squared error. -/
def Residual (P : Set (Radii k)) (m : Fin k → ℕ) (c : ℝ) :=
  ∀ t : Coord m, ∀ V : Trial m → ℝ, Measurable[past P t] V →
    (∃ B : ℝ, ∀ x, |V x| ≤ B) →
    c * (v P m t.1 / (1 + time (m t.1) t.2)) ≤
      ∫ x, (sumSignal P t.1 x - V x)^2 ∂base P m

private def gap (P : Set (Radii k)) (t : Coord m) (j : ℕ) :=
  ∫ x, xlog (prob P t j x) - xlog ((base P m)[prob P t j | past P t] x) ∂base P m

private lemma prob_bounds (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (t : Coord m) {j : ℕ} (hj : j ≤ scales (m t.1)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᵐ x ∂base P m, ε ≤ prob P t j x ∧ prob P t j x ≤ 1 := by
  obtain ⟨ε,hε,he⟩ := GivenRest.exists_prob_lower hP hm t
  exact ⟨ε,hε,(he j (Nat.lt_succ_of_le hj)).and
    ((GivenRest.prob_mem_Icc hP hm t j).mono fun _ hx => hx.2)⟩

private lemma zero_gap (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (t : Coord m) : 0 ≤ gap P t 0 := by
  let _ := base_probability hP hm
  obtain ⟨ε,hε,he⟩ := prob_bounds hP hm t (Nat.zero_le _)
  obtain ⟨_,_,_,hg⟩ := exists_event_predictor (N := Set.univ) (past_le P t)
    (GivenRest.measurable_prob hP t 0) hε he zero_lt_one
    (ae_restrict_of_ae (he.mono fun _ h => h.2))
  exact le_trans (div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)) hg

private lemma slope_low {j : ℕ} (h1 : 1 ≤ j) : mesh j * area / 16 ≤ slope j := by
  have h0 : |(1:ℝ) - 1| ≤ 0 := by norm_num
  exact (Score.central_symbol_probability_estimate h0 h0
    (div_nonneg (mesh_pos j).le (by norm_num)) (mesh_pos j)
    (mesh_le_one_div_sixteen h1) integral_bump_pos integral_bump_le_one
    integral_mul_bump_mem.1 integral_mul_bump_mem.2).2.2.1

private lemma convert_cost {v a b D : ℝ} (hv : 0 ≤ v) (hD : 0 < D)
    (h : a * D ≤ b) : a * v ≤ b * (v / D) := by
  rw [← mul_div_assoc, le_div_iff₀ hD, mul_right_comm]
  exact mul_le_mul_of_nonneg_right h hv

private lemma one_positive (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (hc : 0 < c) (hR : Residual P m c) (t : Coord m)
    (ht : 32 * weightedTail P m t.1 ≤
      c / 2 * (v P m t.1 / (1 + time (m t.1) t.2)))
    (hd : centralRadius (m t.1)^2 * v P m t.1 ≤
      (area^2*c/524288) * (v P m t.1 / (1 + time (m t.1) t.2)))
    {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ scales (m t.1))
    (hδ : centralRadius (m t.1) ≤ mesh j/4) :
    (area^2*c/8192) * (v P m t.1 / (1 + time (m t.1) t.2)) ≤ gap P t j := by
  let _ := base_probability hP hm
  let δ := centralRadius (m t.1)
  let N := central P m t.1 δ
  let z := v P m t.1 / (1 + time (m t.1) t.2)
  have hN : MeasurableSet N := measurable_central hP _ _
  have ha : 0 < area := integral_bump_pos
  have hp := mesh_pos j
  have hs := slope_low h1
  have hb : 0 < slope j := lt_of_lt_of_le (by positivity) hs
  have hδ₀ : 0 ≤ δ := by unfold δ centralRadius; positivity
  have hz : 0 ≤ z := div_nonneg (Admissible.v_nonneg _ _ _)
    (add_nonneg zero_le_one (time_nonneg _ _))
  obtain ⟨ε,hε,he⟩ := prob_bounds hP hm t hj
  obtain ⟨hi,herr⟩ := remainder_cost hP hm t h1 hj hδ
  have hW : ∀ᵐ x ∂(base P m).restrict N, prob P t j x ≤ 2 * (mesh j)^2 :=
    (ae_restrict_mem hN).mono fun _ hx => (slope_bounds P t h1 hj hδ hx).1
  have hX : ∀ᵐ x ∂(base P m).restrict N, |sumSignal P t.1 x| ≤ 2 * δ :=
    (ae_restrict_mem hN).mono fun _ hx => signal_le hx
  have hl : ∀ V : Trial m → ℝ, Measurable[past P t] V → (∀ x, |V x| ≤ 2*δ) →
      c / 2 * z ≤ ∫ x in N, (sumSignal P t.1 x - V x)^2 ∂base P m := by
    intro V hV hB
    have hu := (hR t V hV ⟨2*δ,hB⟩).trans
      (central_loss hP hm t.1 (hV.mono (past_le _ _) le_rfl) hB)
    unfold N δ z
    linarith only [hu,ht]
  have hgain := affine_gain_of_prediction_lower_bound (a := intercept j) (past_le P t)
    (GivenRest.measurable_prob hP t j) hε he (by positivity) hW hb (by positivity) hX
    (ae_of_all _ fun x => by unfold remainder; ring) hi hl
  have hs₂ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hs 2) (show 0 ≤ c * z by positivity)
  have hd₂ := mul_le_mul_of_nonneg_left hd (sq_nonneg (mesh j))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  unfold gap
  unfold z at hs₂ hgain
  linarith only [hs₂,hgain,herr,hd₂]

/-- Summing the positive symbols gives a factor of the scale count.
The zero symbol has a nonnegative contribution. -/
theorem step_of_residual (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (hc : 0 < c) (hR : Residual P m c)
    (hb : ∀ i, centralRadius (m i) ≤ mesh (scales (m i)) / 4 ∧
      centralRadius (m i)^2 * (1 + (scales (m i):ℝ)) ≤ area^2*c/524288 ∧
      weightedTail P m i * (1 + (scales (m i):ℝ)) ≤ c/64 * v P m i) :
    Step P m (area^2*c/8192) := by
  intro t
  obtain ⟨hmesh,hd,ht⟩ := hb t.1
  have hD := add_pos_of_pos_of_nonneg zero_lt_one (time_nonneg (m t.1) t.2)
  have hle := add_le_add_right (time_le t.2) (1:ℝ)
  have htail : 0 ≤ weightedTail P m t.1 := integral_nonneg fun _ => by positivity
  have ht' : 32 * weightedTail P m t.1 ≤
      c/2 * (v P m t.1 / (1 + time (m t.1) t.2)) := by
    rw [← mul_div_assoc, le_div_iff₀ hD]
    linarith only [ht,mul_le_mul_of_nonneg_left hle htail]
  have hd' := convert_cost (Admissible.v_nonneg P m t.1) hD
    ((mul_le_mul_of_nonneg_left hle (sq_nonneg (centralRadius (m t.1)))).trans hd)
  change _ ≤ ∑ j ∈ Finset.range (scales (m t.1)+1), gap P t j
  rw [Finset.sum_range_succ']
  refine le_trans ?_ (le_add_of_nonneg_right (zero_gap hP hm t))
  let A := (area^2*c/8192) * (v P m t.1 / (1 + time (m t.1) t.2))
  calc
    _ = ∑ _j ∈ Finset.range (scales (m t.1)), A := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,A]
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hle' : j+1 ≤ scales (m t.1) := Finset.mem_range.mp hj
      exact one_positive hP hm hc hR t ht' hd' (by omega) hle'
        (hmesh.trans (div_le_div_of_nonneg_right (mesh_antitone hle') (by norm_num)))

end Symbols
open Symbols

def PredictionBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ k, 1 ≤ k → ∀ P : Set (Radii k), Admissible P →
    ∀ m : Fin k → ℕ, (∀ i, N ≤ m i) → Residual P m c

/-- The finite channel has the claimed gain if the past cannot predict the sum
of normalized widths too accurately. All constants are uniform over the blocks. -/
theorem gain_of_prediction (hp : PredictionBound) : SymbolGain := by
  obtain ⟨c,hc,N,hN⟩ := hp
  obtain ⟨C,a,hC,ha,M,hM⟩ := weighted_tail
  have harea : 0 < area := Channel.integral_bump_pos
  obtain ⟨D,hD⟩ := eventually_atTop.mp (eventually_small hC ha
    (by positivity : 0 < area^2*c/524288) (by positivity : 0 < c/64))
  refine ⟨area^2*c/8192,by positivity,max 1 (max D (max M N)),?_⟩
  intro k hk P hP m hm
  refine step_of_residual hP (fun i => by have := hm i; omega) hc
    (hN k hk P hP m (fun i => by have := hm i; omega)) ?_
  intro i
  obtain ⟨h,hδ,hr⟩ := hD (m i) (by have := hm i; omega)
  have ht := hM k hk P hP m (fun j => by have := hm j; omega) i
  refine ⟨h,hδ,(mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_⟩
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hr (Admissible.v_nonneg _ _ _)

/-- Theorem 5.1 reduced to prediction loss alone. -/
theorem extra_from_prediction (hp : PredictionBound) : ExtraClaim :=
  extra_from_gain (gain_of_prediction hp)

end BlockMax
