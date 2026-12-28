-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Tilt
public import BlockMax.PLMoment
public import BlockMax.Perturbation

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace BlockMax.Tilt

variable {k : ℕ} {K : Set (Radii k)} {g p : Radii k → ℝ}
    {D : Radii k → Radii k} {α : Radii k} {C : ℝ}

def prob (K : Set (Radii k)) (p : Radii k → ℝ) :=
  (volume.restrict K).withDensity (fun x => ENNReal.ofReal (p x / ∫ y in K, p y))

lemma prob_mem (hK : IsCompact K) (p : Radii k → ℝ) :
    ∀ᵐ x ∂prob K p, x ∈ K :=
  (ae_restrict_mem hK.measurableSet).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

lemma prob_bounded (hK : IsCompact K) (p : Radii k → ℝ) (hg : ContinuousOn g K) :
    ∃ M : ℝ, ∀ᵐ x ∂prob K p, |g x| ≤ M := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hg
  exact ⟨M,(prob_mem hK p).mono fun x hx => by simpa [Real.norm_eq_abs] using hM x hx⟩

/-- Diagonal Brascamp–Lieb on a compact convex subset of the open positive orthant.
The density has log profile c plus the sum of αᵢ log xᵢ − lᵢ xᵢ. The test's logarithmic
gradient D has a uniform quadratic Taylor remainder on relative chords. -/
theorem compact_variance (hK : IsCompact K) (hcv : Convex ℝ K)
    (hpos : ∀ x ∈ K, ∀ i, 0 < x i) (hα : ∀ i, 0 < α i)
    (hp : ContinuousOn p K) (hpp : ∀ x ∈ K, 0 < p x) (hm : 0 < ∫ x in K, p x)
    (l : Radii k) (c : ℝ) (hlog : ∀ x ∈ K, Real.log (p x) = profile α l c x)
    (hg : ContinuousOn g K) (hgm : Measurable g)
    (he : ContinuousOn (energy α D) K) (hem : Measurable (energy α D))
    (hsec : Secant K α g D C) :
    variance g (prob K p) ≤ ∫ x, energy α D x ∂prob K p := by
  let _ : IsProbabilityMeasure (prob K p) := PLMoment.isProbabilityMeasure_normalized
    hK hp (fun x hx => (hpp x hx).le) hm rfl
  have hE (x : Radii k) : 0 ≤ energy α D x :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hα i).le
  refine Perturbation.variance_le_integral_of_symmetric_pl hgm hem
    (prob_bounded hK p hg) (prob_bounded hK p he) (ae_of_all _ hE) ?_
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn he
  have hbd (x) (hx : x ∈ K) : energy α D x ≤ M := by
    simpa only [Real.norm_of_nonneg (hE x)] using hM x hx
  intro δ hδ
  filter_upwards [product_tilt hcv hpos hα hsec hbd l c hδ] with u hu
  refine PLMoment.exp_moment_mul_le_normalized hcv hK hp hg he hpp hm ?_
  intro x hx y hy
  have hz : center x y ∈ K := by
    rw [center,smul_add]
    exact hcv hx hy (by norm_num) (by norm_num) (by norm_num)
  change Real.log (p x) + Real.log (p y) + u * (g x - g y) ≤
    2 * Real.log (p (center x y)) + u^2 * (energy α D (center x y) + δ)
  rw [hlog x hx, hlog y hy, hlog _ hz]
  exact hu x hx y hy

end BlockMax.Tilt
