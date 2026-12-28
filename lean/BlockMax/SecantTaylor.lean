-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Tilt

@[expose] public section
noncomputable section
open BlockMax.Tilt

namespace BlockMax.SecantTaylor

variable {k : ℕ} {K : Set (Radii k)} {α : Radii k} {g : Radii k → ℝ}

/-- The derivative with respect to the logarithm of each radius. -/
def D (g : Radii k → ℝ) (x : Radii k) (i : Fin k) : ℝ :=
  x i * fderiv ℝ g x (Pi.single i 1)

/-- Strict positivity in every coordinate defines an open set. -/
lemma isOpen_positive : IsOpen {x : Radii k | ∀ i, 0 < x i} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

/-- On a subset of the positive orthant, a C² test has continuous weighted energy. -/
theorem continuousOn_energy (hp : ∀ x ∈ K, ∀ i, 0 < x i)
    (hg : ContDiffOn ℝ 2 g {x | ∀ i, 0 < x i}) (α : Radii k) :
    ContinuousOn (energy α (D g)) K := by
  have hsub : K ⊆ {x | ∀ i, 0 < x i} := fun x hx => hp x hx
  have hd := (hg.continuousOn_fderiv_of_isOpen isOpen_positive (by norm_num)).mono hsub
  unfold energy D
  refine continuousOn_finsetSum _ fun i _ => ?_
  exact (((continuous_apply i).continuousOn.mul
    (hd.clm_apply continuousOn_const)).pow 2).div_const _

/-- Energy is globally measurable for any test, regardless of its values off the orthant. -/
theorem measurable_energy (α : Radii k) (g : Radii k → ℝ) :
    Measurable (energy α (D g)) := by
  unfold energy D
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact (((measurable_pi_apply i).mul
    (measurable_fderiv_apply_const ℝ g (Pi.single i 1))).pow_const 2).div_const _

private lemma center_eq_midpoint (x y : Radii k) : center x y = midpoint ℝ x y := by
  simp [center, midpoint_eq_smul_add, invOf_eq_inv]

/-- For positive endpoints the relative linear term is the ordinary differential. -/
lemma linear_term (g : Radii k → ℝ) {x y : Radii k}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    2 * (∑ i, D g (center x y) i * disp x y i) = fderiv ℝ g (center x y) (x - y) := by
  have h : (∑ i, ((x - y) i) • (Pi.single i 1 : Radii k)) = x - y := by
    simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
  rw [← h, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, Pi.sub_apply, D, disp]
  have hm : center x y i = (x i + y i) / 2 := by
    simp [center]
    ring
  rw [hm]
  field_simp [(add_pos (hx i) (hy i)).ne']

/-- On a compact convex positive set, the penalty for positive weights controls squared
distance. Bound each rescaled coordinate at the midpoint, uniformly over the set. -/
theorem exists_norm_sq_le_penalty (hK : IsCompact K) (hcv : Convex ℝ K)
    (hp : ∀ x ∈ K, ∀ i, 0 < x i) (hα : ∀ i, 0 < α i) :
    ∃ B : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ^ 2 ≤ B * penalty α x y := by
  let scale : Radii k → Radii k := fun z i => (2 * z i) ^ 2 / α i
  have hc : Continuous scale := by unfold scale; fun_prop
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨B, fun x hx y hy => ?_⟩
  have hz : center x y ∈ K := by rw [center_eq_midpoint]; exact hcv.midpoint_mem hx hy
  have hB' := hB _ hz
  have hB0 := (norm_nonneg _).trans hB'
  have hn (i) (_ : i ∈ Finset.univ) : 0 ≤ α i * disp x y i ^ 2 :=
    mul_nonneg (hα i).le (sq_nonneg _)
  have hpen : 0 ≤ penalty α x y := Finset.sum_nonneg hn
  rw [← Real.le_sqrt (norm_nonneg _) (mul_nonneg hB0 hpen),
    pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs, Pi.sub_apply]
  apply Real.abs_le_sqrt
  have hs : scale (center x y) i ≤ B :=
    (le_abs_self _).trans ((norm_le_pi_norm (scale (center x y)) i).trans hB')
  calc
    (x i - y i) ^ 2 = scale (center x y) i * (α i * disp x y i ^ 2) := by
      simp only [scale, center, disp, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
      field_simp [(hα i).ne', (add_pos (hp x hx i) (hp y hy i)).ne']
    _ ≤ B * penalty α x y :=
      mul_le_mul hs (Finset.single_le_sum hn (Finset.mem_univ i)) (hn i (Finset.mem_univ i)) hB0

private lemma norm_sub_center_le {x y z : Radii k} (hz : z ∈ segment ℝ y x) :
    ‖z - center x y‖ ≤ ‖x - y‖ / 2 := by
  have h := dist_midpoint_midpoint_le z z x y
  rw [midpoint_self, dist_comm z y, add_comm, dist_add_dist_of_mem_segment hz,
    dist_comm y x] at h
  rw [center_eq_midpoint, ← dist_eq_norm, ← dist_eq_norm]
  exact h

/-- On a compact convex set in an open C² domain, the midpoint differential approximates
the chord increment with uniform quadratic error. -/
theorem exists_midpoint_bound (hK : IsCompact K) (hcv : Convex ℝ K)
    {U : Set (Radii k)} (ho : IsOpen U) (hsub : K ⊆ U) (hg : ContDiffOn ℝ 2 g U) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, ∀ y ∈ K,
      |g x - g y - fderiv ℝ g (center x y) (x - y)| ≤ L * ‖x - y‖ ^ 2 := by
  have hd : ContDiffOn ℝ 1 (fderiv ℝ g) U :=
    hg.fderiv_of_isOpen ho (by norm_num)
  have hg' (z) (hz : z ∈ K) : DifferentiableAt ℝ g z :=
    (hg.differentiableOn (by norm_num)).differentiableAt (ho.mem_nhds (hsub hz))
  have hd' (z) (hz : z ∈ K) : DifferentiableAt ℝ (fderiv ℝ g) z :=
    hd.differentiableOn_one.differentiableAt (ho.mem_nhds (hsub hz))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((hd.continuousOn_fderiv_of_isOpen ho le_rfl).mono hsub)
  refine ⟨|M| / 2, by positivity, fun x hx y hy => ?_⟩
  -- Apply the scalar mean value theorem along the affine line from y to x.
  obtain ⟨z, hz, heq⟩ := domain_mvt (f' := fderiv ℝ g)
    (fun w hw => (hg' w hw).hasFDerivAt.hasFDerivWithinAt) hcv hy hx
  have hm : center x y ∈ K := by rw [center_eq_midpoint]; exact hcv.midpoint_mem hx hy
  have hlip := hcv.norm_image_sub_le_of_norm_fderiv_le hd' hM hm (hcv.segment_subset hy hx hz)
  have hbound : ‖fderiv ℝ g z - fderiv ℝ g (center x y)‖ ≤ |M| * (‖x - y‖ / 2) :=
    hlip.trans (mul_le_mul (le_abs_self M) (norm_sub_center_le hz) (norm_nonneg _) (abs_nonneg _))
  rw [heq, ← Real.norm_eq_abs]
  calc
    _ ≤ ‖fderiv ℝ g z - fderiv ℝ g (center x y)‖ * ‖x - y‖ :=
      (fderiv ℝ g z - fderiv ℝ g (center x y)).le_opNorm (x - y)
    _ ≤ |M| * (‖x - y‖ / 2) * ‖x - y‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
    _ = |M| / 2 * ‖x - y‖ ^ 2 := by ring

/-- A C² test on the positive orthant satisfies the weighted secant inequality on
every compact convex subset with strictly positive weights. -/
theorem exists_secant (hK : IsCompact K) (hcv : Convex ℝ K)
    (hp : ∀ x ∈ K, ∀ i, 0 < x i) (hα : ∀ i, 0 < α i)
    (hg : ContDiffOn ℝ 2 g {x | ∀ i, 0 < x i}) :
    ∃ C, Tilt.Secant K α g (D g) C := by
  obtain ⟨L, hL, hrem⟩ := exists_midpoint_bound hK hcv isOpen_positive (fun x hx => hp x hx) hg
  obtain ⟨B, hB⟩ := exists_norm_sq_le_penalty hK hcv hp hα
  refine ⟨L * B, fun x hx y hy => ?_⟩
  rw [linear_term g (hp x hx) (hp y hy), mul_assoc]
  exact (le_abs_self _).trans ((hrem x hx y hy).trans
    (mul_le_mul_of_nonneg_left (hB x hx y hy) hL))

/-- For a C² test on the positive orthant, supply the test hypotheses of
`Tilt.compact_variance` on a compact convex cutoff with positive weights.
Extending the test by zero off the orthant leaves the original energy in the bound. -/
theorem compact_variance_inputs (hK : IsCompact K) (hcv : Convex ℝ K)
    (hp : ∀ x ∈ K, ∀ i, 0 < x i) (hα : ∀ i, 0 < α i)
    (hg : ContDiffOn ℝ 2 g {x | ∀ i, 0 < x i}) :
    ∃ (f : Radii k → ℝ) (C : ℝ), Set.EqOn f g K ∧ ContinuousOn f K ∧ Measurable f ∧
      ContinuousOn (energy α (D g)) K ∧ Measurable (energy α (D g)) ∧
      Tilt.Secant K α f (D g) C := by
  classical
  let U := {x : Radii k | ∀ i, 0 < x i}
  let f := U.piecewise g (fun _ => 0)
  have hsub : K ⊆ U := fun x hx => hp x hx
  have hfg : Set.EqOn f g K := fun _ hx => Set.piecewise_eq_of_mem U g _ (hsub hx)
  have hfm : Measurable f :=
    hg.continuousOn.measurable_piecewise continuousOn_const isOpen_positive.measurableSet
  obtain ⟨C, hsec⟩ := exists_secant hK hcv hp hα hg
  refine ⟨f, C, hfg, (hg.continuousOn.mono hsub).congr hfg, hfm,
    continuousOn_energy hp hg α, measurable_energy α g, fun x hx y hy => ?_⟩
  rw [hfg hx, hfg hy]
  exact hsec x hx y hy

end BlockMax.SecantTaylor
