-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Definitions
public import BlockMax.Independent
public import BlockMax.Survival

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
namespace BlockMax

variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

lemma variance_permitted (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) :
    variance (permitted P i) (uniform (body P m)) = widthVar P m i := by
  rw [variance_eq_integral (hP.permitted_memLp hm i).aemeasurable]
  rfl

lemma maxVariance_eq (hP : Admissible P) {d : ℕ} (hd : 0 < d) :
    Relative.maxVariance (uniform (body P (equal k d))) (permitted P) = maxVar P d := by
  unfold Relative.maxVariance maxVar
  simp_rw [variance_permitted (m := equal k d) hP (fun _ => hd)]
  rfl

/-- The single-block inputs at the largest directional standard deviation.
The center is the actual mean in the product-maximizer normalization. -/
def OneBlockTails (P : Set (Radii k)) (d : ℕ) (A₀ C a : ℝ) : Prop :=
  let μ := uniform (body P (equal k d))
  ∀ i, ∀ A ≥ A₀, (∫ x in Relative.tailSet μ (permitted P i) (A * sigma P d),
    Relative.sqDev μ (permitted P i) x ∂μ) ≤
      C * Real.exp (-a * A) * widthVar P (equal k d) i

/-- Lemma 3.1 follows from the individual weighted tails, a lower bound for the
directional scale and the distances of the radius means from the mode. -/
theorem relative_of_tails (h : ∀ k : ℕ, 1 ≤ k → ∃ H A₀ C a c : ℝ,
    0 ≤ C ∧ 0 < a ∧ 0 < c ∧ ∀ᶠ d : ℕ in atTop,
    ∀ P : Set (Radii k), Admissible P → AtOne P →
      c ≤ d * sigma P d ∧
      (∀ i, |(∫ x, radius x i ∂uniform (body P (equal k d))) - 1| ≤ H * sigma P d) ∧
      OneBlockTails P d A₀ C a) : RelativeClaim := by
  intro k hk ε hε
  obtain ⟨H,A₀,C,a,c,hC,ha,hc,hest⟩ := h k hk
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨L,hL,hrel⟩ := Relative.relative_epsilon (Fin k) (H+k/c) A₀
    hk' hc hC ha (by norm_num : (0:ℝ) ≤ 4718592) hε
  refine ⟨L,hL,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ),hest] with d hd he
  intro P hP h1 j
  have hm : ∀ i, 0 < equal k d i := fun _ => hd
  let _ := hP.uniform_probability hm
  obtain ⟨hs,hr,ht⟩ := he P hP h1
  have Hdata := Independent.relativeInputs (d := d) (A₀ := A₀) (C := C) (a := a)
    (D := 4718592) hP h1 hk hc hs hr
    (fun i t ht' => by rw [variance_permitted hP hm]; exact ht i t ht')
    (fun i => by
      rw [variance_permitted hP hm]
      exact Survival.upper_fourth_moment hP hm i)
  rw [← maxVariance_eq hP hd]
  exact hrel L le_rfl Hdata j

end BlockMax
