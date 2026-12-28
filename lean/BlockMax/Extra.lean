-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Symbols
public import BlockMax.Boxes
public import BlockMax.Independent
public import BlockMax.ConditionalCube

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace BlockMax.Symbols
variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)}

lemma correction_nonneg (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    0 ≤ correction P m i := by
  let _ := hP.uniform_probability hm
  apply integral_nonneg_of_ae
  have hp := Independent.ae_permitted_pos (m := m) hP (hm i)
  let μ := uniform (body P m)
  have h₁ : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd (μ.prod μ) μ := measurePreserving_snd
  filter_upwards [h₁.quasiMeasurePreserving.ae hp,h₂.quasiMeasurePreserving.ae hp]
    with x hx hy using (Scalar.phi_q_bounds hx hy).1

theorem entropy_surplus (hP : Admissible P) (hm : ∀ i, 0 < m i) :
    entropyGain (body P m) =
      2 * surplus P m - ∑ i, (m i : ℝ) * loss P m i +
      ∑ i, (m i : ℝ) * correction P m i := by
  rw [normalized_A hP hm (ConditionalCube.covFormula hP hm), surplus, dimension,
    normalizer, mul_sub, Finset.mul_sum]
  have he : (∑ i, (m i:ℝ)) + (∑ i, (m i:ℝ) * Real.log (second P m i)) =
      (∑ i, 2 * ((m i : ℝ) * avgEntropy P m i)) + (∑ i, (m i:ℝ) * loss P m i) -
      ∑ i, (m i:ℝ) * correction P m i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by unfold avgEntropy loss; ring
  linarith only [he]

/-- The ratio corrections cancel between the two unconditional costs. -/
theorem combined_surplus (hP : Admissible P) (hm : ∀ i, 0 < m i) (hp : Pivots P m) :
    2 * surplus P m - 2 * (∑ i, (m i : ℝ) * loss P m i) ≤ combined (body P m) := by
  rw [combined_identity hP hm, entropy_surplus hP hm,
    normalized_B hP hm (ConditionalCube.covFormula hP hm), dimension, normalizer]
  have he : (∑ i, (m i : ℝ) * avgLogLength P m i) +
      (∑ i, (m i : ℝ)) + (∑ i, (m i : ℝ) * loss P m i) +
      (∑ i, (m i : ℝ) * correction P m i) =
      ∑ i, (m i : ℝ) * Real.log (second P m i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by unfold avgLogLength loss; ring
  unfold Pivots at hp
  linarith only [he,hp]

def Enough (d : ℕ) : Prop :=
  (d:ℝ) * Real.log (Real.log d) / 4 ≤
    ∑ j ∈ Finset.range d, (scales d : ℝ) / (1 + time d j)

lemma surplus_lower {c : ℝ} (hc : 0 < c) (hs : Step P m c) (hb : Chain P m)
    (hm : ∀ i, Enough (m i)) :
    c / 4 * weighted P m (fun x => Real.log (Real.log x)) ≤ surplus P m := by
  apply le_trans _ hb
  rw [weighted, Finset.mul_sum, Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = c * v P m i * ((m i : ℝ) * Real.log (Real.log (m i)) / 4) := by ring
    _ ≤ c * v P m i * (∑ j ∈ Finset.range (m i),
        (scales (m i) : ℝ) / (1 + time (m i) j)) :=
      mul_le_mul_of_nonneg_left (hm i) (mul_nonneg hc.le (Admissible.v_nonneg _ _ _))
    _ ≤ _ := by
      rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hs ⟨i,j⟩

theorem extra_pointwise (hP : Admissible P) (hm : ∀ i, 0 < m i)
    {c C : ℝ} (hc : 0 < c) (hs : Step P m c) (hb : Chain P m) (hp : Pivots P m)
    (hlog : ∀ i, Real.log (meanWidth P m i) - logMean P m i ≤ C * v P m i)
    (hsize : ∀ i, Enough (m i) ∧ 0 < Real.log (Real.log (m i)) ∧
      (1 + 2 * C) / (c / 8) ≤ Real.log (Real.log (m i))) :
    let K := body P m
    c / 4 * weighted P m (fun x => Real.log (Real.log x)) ≤
      min (entropyGain K) (combined K) ∧ SignRule P (entropyGain K) (combined K) := by
  have hS := surplus_lower hc hs hb fun i => (hsize i).1
  have hl := Exponential.loss_upper hP hm hlog
  have hw (i) := (hsize i).2.1
  have ha := absorb (P := P) (m := m) (c := c / 8) (w := fun x => Real.log (Real.log x))
    (by positivity) fun i => (hsize i).2.2
  have hn : 0 ≤ weighted P m (fun x => Real.log (Real.log x)) :=
    weighted_nonneg fun i => (hw i).le
  have hq : 0 ≤ ∑ i, (m i : ℝ) * correction P m i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (correction_nonneg hP hm i)
  have hmin : c / 4 * weighted P m (fun x => Real.log (Real.log x)) ≤
      min (entropyGain (body P m)) (combined (body P m)) := by
    apply le_min
    · rw [entropy_surplus hP hm]
      linarith only [hl,ha,hS,hq,mul_nonneg hc.le hn]
    · linarith only [combined_surplus hP hm hp, hl,ha,hS]
  exact ⟨hmin,signRule_of_lower (w := fun x => Real.log (Real.log x)) hP hm hw
    (by positivity) hmin fun h => ⟨CubeMid.entropyGain_body_of_box h _,
      CubeMid.combined_body_of_box h _⟩⟩

/-- Theorem 5.1 from the scalar pivot and logarithmic cost estimates, the finite-channel
information budget and the conditional gain per symbol. The threshold is uniform in k. -/
theorem extra_of_estimates {c C : ℝ} (hc : 0 < c) (N : ℕ)
    (h : ∀ k, 1 ≤ k → ∀ P : Set (Radii k), Admissible P →
      ∀ m : Fin k → ℕ, (∀ i, N ≤ m i) →
      Pivots P m ∧ (∀ i, Real.log (meanWidth P m i) - logMean P m i ≤ C * v P m i) ∧
      Chain P m ∧ Step P m c) : ExtraClaim := by
  have ht : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (DirectSum.eventually_midpoint_information_sum.and
    ((ht.eventually (eventually_gt_atTop 0)).and
    (ht.eventually (eventually_ge_atTop ((1+2*C)/(c/8))))))
  refine ⟨c/4,by positivity,max 3 (max M N),le_max_left _ _,?_⟩
  intro k hk P hP m hm
  obtain ⟨hp,hl,hb,hs⟩ := h k hk P hP m fun i => by have := hm i; omega
  exact extra_pointwise hP (fun i => by have := hm i; omega) hc hs hb hp hl
    fun i => hM (m i) (by have := hm i; omega)

end BlockMax.Symbols
