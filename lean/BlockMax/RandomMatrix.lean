-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Ridge

@[expose] public section
noncomputable section

open Matrix MeasureTheory
namespace BlockMax.RandomMatrix
variable {X ι κ : Type} [MeasurableSpace X] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {M : X → Matrix ι ι ℝ}

omit [Fintype κ] [DecidableEq κ] in
lemma det (h : Measurable M) : Measurable (fun x => (M x).det) :=
  (continuous_id.matrix_det (n := ι) (R := ℝ)).measurable.comp h

omit [Fintype κ] [DecidableEq κ] in
lemma inverse (h : Measurable M) : Measurable (fun x => (M x)⁻¹) := by
  simp_rw [Matrix.inv_def,Ring.inverse_eq_inv]
  exact (det h).inv.smul ((continuous_id.matrix_adjugate (n := ι)
    (R := ℝ)).measurable.comp h)

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
lemma action {B : X → Matrix κ ι ℝ} {v : X → ι → ℝ}
    (h : Measurable B) (hv : Measurable v) : Measurable (fun x => B x *ᵥ v x) := by
  refine Measurable.of_eval fun i => ?_
  exact Finset.measurable_fun_sum _ fun j _ =>
    (h.eval_matrix (i := i) (j := j)).mul ((measurable_pi_apply j).comp hv)

omit [Fintype κ] [DecidableEq κ] in
lemma quad {v : X → ι → ℝ} (h : Measurable M) (hv : Measurable v) :
    Measurable (fun x => v x ⬝ᵥ ((M x)⁻¹ *ᵥ v x)) := by
  have hc : Continuous (fun p : (ι → ℝ) × (ι → ℝ) => p.1 ⬝ᵥ p.2) := by fun_prop
  exact hc.measurable.comp (hv.prodMk (action (inverse h) hv))

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
lemma sandwich {B : X → Matrix κ ι ℝ} (h : Measurable B) (hm : Measurable M) :
    Measurable (fun x => B x * M x * (B x)ᵀ) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.mul_apply,transpose_apply]
  exact Finset.measurable_fun_sum _ fun l _ =>
    (Finset.measurable_fun_sum _ fun a _ => h.eval_matrix.mul hm.eval_matrix).mul h.eval_matrix

end BlockMax.RandomMatrix
