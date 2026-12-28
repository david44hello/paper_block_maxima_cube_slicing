-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Direct
public import BlockMax.Independent
public import BlockMax.Estimate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace BlockMax.Exponential
variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

lemma fst_law (hP : Admissible P) (hm : ∀ i, 0 < m i) :
    MeasurePreserving Prod.fst (law P m) (uniform (body P m)) := by
  let _ := hP.uniform_probability hm
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  exact measurePreserving_fst

lemma scaled_mem (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    MemLp (scaled P i) 2 (law P m) := by
  have h := (hP.permitted_memLp hm i).comp_measurePreserving (fst_law hP hm)
  unfold scaled
  simpa only [div_eq_inv_mul, Function.comp_def, Pi.smul_def, smul_eq_mul] using
    h.const_smul (meanWidth P m i)⁻¹

lemma scaled_pos (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    ∀ᵐ x ∂law P m, 0 < scaled P i x := by
  have ha := Independent.ae_permitted_pos hP (m := m) (hm i)
  filter_upwards [(fst_law hP hm).quasiMeasurePreserving.ae ha] with x hx
  exact div_pos hx (hP.meanWidth_pos hm i)

lemma scaled_variance (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    variance (scaled P i) (law P m) = v P m i := by
  have he : scaled P i = fun x : Experiment m =>
      (meanWidth P m i)⁻¹ * permitted P i x.1 := by ext; simp [scaled,div_eq_inv_mul]
  rw [he, variance_const_mul, (fst_law hP hm).variance_fun_comp
    (hP.permitted_memLp hm i).aemeasurable, variance_eq_integral
      (hP.permitted_memLp hm i).aemeasurable, inv_pow, ← div_eq_inv_mul]
  rfl

lemma priorSum_measurable (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (j a : ℕ) :
    Measurable[past P m i j a] (priorSum P i j a) := by
  have h : Measurable[past P m i j a] (prefixValues P i j a (m := m)) :=
    Measurable.of_comap_le le_rfl
  exact Finset.measurable_sum _ fun l _ =>
    Finset.measurable_sum _ fun b _ => (measurable_pi_apply (⟨i,l,b⟩ : Slot m)).comp h

lemma count_bound {d j a : ℕ} (hd : 0 < d) (hj : j < count d) (ha : a < size d) :
    ((j * size d + a : ℕ) : ℝ) ≤ (d:ℝ) ^ (5/4:ℝ) ∧ (j:ℝ) < (d:ℝ) ^ (1/4:ℝ) := by
  have h : (count d : ℝ) ≤ (d:ℝ) ^ (1/4:ℝ) :=
    (Nat.cast_le.mpr (DirectSum.direct_count_le hd)).trans (Nat.floor_le (by positivity))
  refine ⟨?_,(Nat.cast_lt.mpr hj).trans_le h⟩
  have h₁ : j * size d + a ≤ count d * d := by
    have hh : size d ≤ d := Nat.div_le_self _ _
    have hl := Nat.mul_le_mul hj hh
    rw [Nat.succ_mul] at hl
    exact (Nat.add_le_add_left ha.le _).trans hl
  calc
    _ ≤ ((count d * d : ℕ) : ℝ) := by exact_mod_cast h₁
    _ = (count d : ℝ) * (d:ℝ) := by norm_cast
    _ ≤ (d:ℝ) ^ (1/4:ℝ) * d := by gcongr
    _ = _ := by
      rw [show (5/4:ℝ) = 1/4+1 by norm_num, Real.rpow_add_one (by positivity : (d:ℝ) ≠ 0)]

def centralRadius (d : ℕ) : ℝ := (d:ℝ) ^ (-(1/3) : ℝ)

def retained (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (j a : ℕ) : Prop :=
  v P m i / (2 + (j:ℝ)) ≤
    ∫ x, (Var[scaled P i; law P m | past P m i j a]) x ∂law P m

def widthTail (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (ε : ℝ) : Prop :=
  (∫ x, Estimate.loss (scaled P i) (Estimate.outside (centralRadius (m i)) (scaled P i)) x
    ∂law P m) ≤ ε * v P m i

def sumTail (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (j a : ℕ) (ε : ℝ) : Prop :=
  (∫ x, Estimate.loss (scaled P i)
    (Estimate.typical (m i) (j * size (m i) + a : ℕ) (priorSum P i j a))ᶜ x
      ∂law P m) ≤ ε * v P m i

def stepConstant : ℝ := 1 / (2 * Real.exp 2)^2

theorem stepConstant_pos : 0 < stepConstant := by unfold stepConstant; positivity

/-- A prefix need only retain the stated variance and have small weighted exceptions.
The loss on the width tail and on the event for the sum is charged separately. -/
theorem step_of_tails (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (hb : ∀ i, (32:ℝ)^12 ≤ m i)
    (h : ∀ i, ∀ j < count (m i), ∀ a < size (m i), retained P m i j a ∧
      ∃ ε : ℝ, widthTail P m i ε ∧ sumTail P m i j a ε ∧ 5 * ε * (2+(j:ℝ)) ≤ 1/2) :
    Step P m stepConstant := by
  let _ := law_probability hP hm
  intro i j hj a ha
  obtain ⟨hr, ε, hw, hs, he⟩ := h i j hj a ha
  obtain ⟨h8,_,hδ,hqd⟩ := Inverse.paper_scale_bounds (hb i) (count_bound (hm i) hj ha).1
  unfold widthTail at hw
  unfold retained at hr
  unfold sumTail at hs
  rw [← scaled_variance hP hm i] at hw hr hs
  have H := Estimate.signal_lower_bound h8 (by positivity) (by positivity) hδ hqd
    (past_le P m i j a) (priorSum_measurable P m i j a) (scaled_mem hP hm i)
    (scaled_pos hP hm i) hw hs hr he
  rw [scaled_variance hP hm i] at H
  exact le_trans (le_of_eq (by unfold stepConstant; ring)) H

end BlockMax.Exponential
