-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Exponential
public import BlockMax.Definitions
public import BlockMax.DirectSum

@[expose] public section
noncomputable section
open Filter MeasureTheory
namespace BlockMax
variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

def price (P : Set (Radii k)) (m : Fin k → ℕ) : ℝ :=
  ∑ i, (m i : ℝ) * v P m i

lemma weighted_nonneg {w : ℝ → ℝ} (hw : ∀ i, 0 ≤ w (m i)) :
    0 ≤ weighted P m w :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw i)) (Admissible.v_nonneg _ _ _)

lemma weighted_pos (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (hnb : ¬Box P) {w : ℝ → ℝ} (hw : ∀ i, 0 < w (m i)) :
    0 < weighted P m w := by
  obtain ⟨i,hi⟩ := hP.exists_v_pos hm hnb
  exact Finset.sum_pos' (fun j _ => mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (hw j).le) (Admissible.v_nonneg _ _ _))
    ⟨i,Finset.mem_univ _,mul_pos (mul_pos (Nat.cast_pos.mpr (hm i)) (hw i)) hi⟩

lemma absorb {C c : ℝ} {w : ℝ → ℝ} (hc : 0 < c) (hw : ∀ i, C / c ≤ w (m i)) :
    C * price P m ≤ c * weighted P m w := by
  rw [price, weighted, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp (hw i))
    (mul_nonneg (Nat.cast_nonneg (m i) : (0:ℝ) ≤ m i) (Admissible.v_nonneg P m i))
  linarith only [hh]

lemma signRule_of_lower (hP : Admissible P) (hm : ∀ i, 0 < m i)
    {w : ℝ → ℝ} (hw : ∀ i, 0 < w (m i)) {c a b : ℝ} (hc : 0 < c)
    (h : c * weighted P m w ≤ min a b) (hz : Box P → a = 0 ∧ b = 0) : SignRule P a b := by
  refine ⟨hz, fun hnb => ?_⟩
  exact lt_min_iff.mp ((mul_pos hc (weighted_pos hP hm hnb hw)).trans_le h)

namespace Exponential

lemma batch_sum {c : ℝ} (hs : Step P m c) (i : Fin k) :
    c * v P m i * ((size (m i) : ℝ) *
      ∑ j ∈ Finset.range (count (m i)), 1 / ((j : ℝ) + 2)) ≤
    ∑ j ∈ Finset.range (count (m i)), ∑ a ∈ Finset.range (size (m i)),
      contribution P m i j a := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have h := Finset.sum_le_sum (s := Finset.range (size (m i))) fun a ha =>
    hs i j (Finset.mem_range.mp hj) a (Finset.mem_range.mp ha)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact le_trans (le_of_eq (by ring)) h

def Enough (d : ℕ) : Prop :=
  (d : ℝ) * Real.log d / 32 ≤
    (size d : ℝ) * ∑ j ∈ Finset.range (count d), 1 / ((j : ℝ) + 2)

theorem dual_lower {c : ℝ} (hc : 0 < c) (hs : Step P m c) (hb : Chain P m)
    (hm : ∀ i, Enough (m i)) :
    c / 32 * weighted P m Real.log ≤ dual P m := by
  rw [weighted, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hb
  refine le_trans ?_ (batch_sum hs i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm i)
    (mul_nonneg hc.le (Admissible.v_nonneg P m i)))
  exact le_of_eq (by ring)

lemma loss_upper (hP : Admissible P) (hm : ∀ i, 0 < m i)
    {C : ℝ} (hlog : ∀ i, Real.log (meanWidth P m i) - logMean P m i ≤ C * v P m i) :
    (∑ i, (m i : ℝ) * loss P m i) ≤ (1 + 2 * C) * price P m := by
  rw [price, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm (1 + 2 * C)]
  exact mul_le_mul_of_nonneg_left (cost_le hP hm i (hlog i)) (Nat.cast_nonneg _)

/-- The last step of the direct estimate, separating the information and cost arguments. -/
theorem direct_pointwise (hP : Admissible P) (hm : ∀ i, 1 < m i)
    {c C : ℝ} (hc : 0 < c) (hs : Step P m c) (hb : Chain P m)
    (hcov : CovFormula P m)
    (hlog : ∀ i, Real.log (meanWidth P m i) - logMean P m i ≤ C * v P m i)
    (hsize : ∀ i, Enough (m i) ∧ (1 + 2 * C) / (c / 32) ≤ Real.log (m i)) :
    c / 32 * weighted P m Real.log ≤ gap (body P m) ∧ 0 ≤ gap (body P m) ∧
      (gap (body P m) = 0 ↔ Box P) := by
  have hm' (i) : 0 < m i := lt_trans Nat.zero_lt_one (hm i)
  have h := dual_lower hc hs hb fun i => (hsize i).1
  have hp := loss_upper hP hm' hlog
  have hc' : 0 < c / 32 := by positivity
  have hab := absorb (P := P) (m := m) (w := Real.log) hc' fun i => (hsize i).2
  have hlow : c / 32 * weighted P m Real.log ≤ gap (body P m) := by
    rw [direct_cost hP hm' hcov]
    linarith only [h, hp, hab]
  have hpos (i) : 0 < Real.log (m i) := Real.log_pos (by exact_mod_cast hm i)
  refine ⟨hlow,(mul_nonneg hc'.le (weighted_nonneg fun i => (hpos i).le)).trans hlow,
    ?_,fun hbox => CubeGap.gap_body_of_box hbox m⟩
  intro hz
  by_contra hn
  exact (mul_pos hc' (weighted_pos hP hm' hn hpos)).not_ge (hlow.trans hz.le)

/-- Theorem 2.1 reduced to the conditional covariance formula, logarithmic tail cost,
binary information budget, and the observation estimate at a uniform threshold. -/
theorem direct_of_estimates {c C : ℝ} (hc : 0 < c) (N : ℕ)
    (h : ∀ k, 1 ≤ k → ∀ P : Set (Radii k), Admissible P →
      ∀ m : Fin k → ℕ, (∀ i, N ≤ m i) →
      CovFormula P m ∧ (∀ i, Real.log (meanWidth P m i) - logMean P m i ≤ C * v P m i) ∧
      Chain P m ∧ Step P m c) : DirectClaim := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (DirectSum.eventually_direct_information_sum.and
      (hlog.eventually (eventually_ge_atTop ((1 + 2*C)/(c/32)))))
  refine ⟨c/32,by positivity,max 2 (max M N),le_max_left _ _,?_⟩
  intro k hk P hP m hm
  obtain ⟨hcov,hl,hb,hs⟩ := h k hk P hP m fun i =>
    (le_max_right _ _).trans ((le_max_right _ _).trans (hm i))
  exact direct_pointwise hP (fun i => (le_max_left _ _).trans (hm i)) hc hs hb hcov hl
    fun i => hM _ ((le_max_left _ _).trans ((le_max_right _ _).trans (hm i)))

end Exponential
end BlockMax
