-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.WeightedShift
public import BlockMax.Prior
public import BlockMax.LogCost
public import BlockMax.LowerRatio

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace BlockMax
open Exponential Survival Projection
variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

/-- Positivity of survival and monotonicity of the radius density below the central interval. -/
def Rising (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) : Prop :=
  let z := meanWidth P m i * (1 - centralRadius (m i) / 4)
  (∀ x ∈ Ioc 0 z, 0 < S P m i x) ∧
  MonotoneOn (fun t => t ^ (m i - 1) * S P m i t) (Ioc 0 z)

def tailIntegrand (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (x : Point m) :=
  (relativeWidth P m i x - 1)^2 + |Real.log (relativeWidth P m i x)|

def low (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) :=
  permitted (m := m) P i ⁻¹' Ico 0 (meanWidth P m i * (1 - centralRadius (m i)))

lemma lower_tail_shift (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k)
    (hmi : 512 ≤ m i) (hr : Rising P m i) :
    ∫ x in low P m i, tailIntegrand P m i x ∂uniform (body P m) ≤
      8192 * Real.exp (-(1 / 32) * (m i : ℝ) ^ (1/6:ℝ)) * v P m i := by
  let M := meanWidth P m i
  let δ := centralRadius (m i)
  let t := M * (1 - δ)
  let d := M * δ / 4
  let C := 8192 * Real.exp (-(1 / 32) * (m i : ℝ) ^ (1/6:ℝ))
  let f := fun x : ℝ => (x/M-1)^2 + |Real.log (x/M)|
  let g := fun x : ℝ => C * (x/M-1)^2
  have hM : 0 < M := hP.meanWidth_pos hm i
  have hδ : δ = (m i : ℝ) ^ (-(1/3) : ℝ) := rfl
  obtain ⟨h1,h2,_⟩ := LowerRatio.cutoff_bounds hmi hδ
  have hd : 0 < d := by unfold d; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have ht : 0 < t := mul_pos hM (by linarith)
  have hp : 0 < S P m i (t+d) := by
    apply hr.1
    change t+d ∈ Ioc 0 (M*(1-δ/4))
    exact ⟨add_pos ht hd,by unfold t d; nlinarith [mul_pos hM h1]⟩
  have h := width_shift hP (hm i) hd hp (f := f) (g := g)
    (by unfold f; fun_prop) (by unfold g; fun_prop)
    (fun x => by unfold f; positivity) (fun x => by unfold g; positivity)
    (fun x hx => LowerRatio.translated_density_one_sixth (S_nonneg P m i)
      (S_logConcave hP m i) hM hmi hδ hr.2 hx.1 hx.2.le rfl)
  refine h.trans ?_
  have hsq := relwidth_square_integrable hP hm i
  change (∫ x in permitted P i ⁻¹' Ico d (t+d),
    C * (relativeWidth P m i x-1)^2 ∂uniform (body P m)) ≤ C * v P m i
  rw [integral_const_mul, ← relwidth_square hP hm]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hsq
    (ae_of_all _ fun x => sq_nonneg _)) hC

def high (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) :=
  {x | 1 + centralRadius (m i) < relativeWidth P m i x}

lemma split_tail (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    weightedTail P m i =
      (∫ x in low P m i, tailIntegrand P m i x ∂uniform (body P m)) +
      (∫ x in high P m i, tailIntegrand P m i x ∂uniform (body P m)) := by
  let μ := uniform (body P m)
  have hp := hP.meanWidth_pos hm i
  have hδ : 0 ≤ centralRadius (m i) := by unfold centralRadius; positivity
  have he : widthBad P m i =ᵐ[μ] low P m i ∪ high P m i := by
    filter_upwards [Independent.ae_permitted_pos hP (hm i)] with x hx
    simp only [widthBad, low, high, mem_preimage, mem_union, mem_Ico, mem_ofPred_eq,
      hx.le, true_and, relativeWidth, lt_abs]
    rw [propext (show permitted P i x < meanWidth P m i * (1 - centralRadius (m i)) ↔
      permitted P i x / meanWidth P m i < 1 - centralRadius (m i) by
        rw [div_lt_iff₀ hp, mul_comm (meanWidth P m i)])]
    constructor <;> rintro (h|h) <;> [right; left; right; left] <;> linarith
  have hd : Disjoint (low P m i) (high P m i) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hl := (div_lt_iff₀ hp).mpr ((show permitted P i x <
      meanWidth P m i * (1-centralRadius (m i)) from hx.2).trans_eq (mul_comm _ _))
    change 1 + centralRadius (m i) < permitted P i x / meanWidth P m i at hy
    linarith
  have hs : MeasurableSet (high P m i) :=
    measurableSet_lt measurable_const ((Independent.measurable_permitted hP i).div_const _)
  have hi := weightedTail_integrable hP hm i
  unfold weightedTail
  rw [setIntegral_congr_set he, setIntegral_union hd hs hi.integrableOn hi.integrableOn]
  rfl

theorem tail_of_rising (hP : Admissible P) (hm : ∀ i, 512 ≤ m i)
    (i : Fin k) (hr : Rising P m i) :
    weightedTail P m i ≤ Estimate.tailRate (8192 + 1536 * (1 + 2048 * 8))
      (min (1 / 32) (1 / (32 * Real.sqrt 8))) (m i) * v P m i := by
  have hp (j) : 0 < m j := by have := hm j; omega
  have hu := Survival.direct_upper_tail hP hp i (by norm_num : (0:ℝ) < 8)
    (Prior.v_le hP (fun j => by have := hm j; omega) i)
  rw [show (-1 / 3:ℝ) = -(1/3) by ring] at hu
  rw [split_tail hP hp i]
  refine (add_le_add (lower_tail_shift hP hp i (hm i) hr) hu).trans ?_
  rw [Estimate.tailRate, add_mul, add_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (Admissible.v_nonneg _ _ _)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity))) (by positivity)
  · have h6 := Admissible.v_nonneg P m i
    apply mul_le_mul_of_nonneg_right _ h6
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    convert mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_right (1/32 : ℝ) (1/(32 * Real.sqrt 8))))
      (show 0 ≤ (m i : ℝ) ^ (1/6:ℝ) by positivity) using 1
    ring

end BlockMax
