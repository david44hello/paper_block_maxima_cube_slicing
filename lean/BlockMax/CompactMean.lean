-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace BlockMax.CompactMean

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure F} [IsFiniteMeasure μ] {K : Set F}

omit [NormedSpace ℝ F] in
theorem integrable (hK : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    {f : F → ℝ} (hf : Continuous f) : Integrable f μ := by
  have h : IntegrableOn f K μ := hf.continuousOn.integrableOn_compact hK
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hμ] at h

/-- Averaging a jointly twice continuously differentiable function against a
finite measure carried on a compact set preserves this regularity. -/
theorem smooth (hK : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K) {f : E → F → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ContDiff ℝ 2 (fun x => ∫ y, f x y ∂μ) := by
  have h := ContDiff.parametric_integral (n := 2) (𝕜 := ℝ) (f := f) hK (Subset.rfl)
    (measure_ne_top μ K) hf
  rwa [Measure.restrict_eq_self_of_ae_mem hμ] at h

/-- Differentiate a compactly supported parameter average along a scalar line. -/
theorem hasDeriv (hK : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K) {f : ℝ → F → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (a : ℝ) :
    HasDerivAt (fun t => ∫ y, f t y ∂μ) (∫ y, deriv (fun t => f t y) a ∂μ) a ∧
    Integrable (fun y => deriv (fun t => f t y) a) μ := by
  let D := fun t y => deriv (fun u => f u y) t
  have ht (y) (x : ℝ) : HasDerivAt (fun t => f t y)
      (fderiv ℝ (Function.uncurry f) (x,y) (1,0)) x := by
    have h := ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
    exact (hf.differentiable (by norm_num) (x,y)).hasFDerivAt.comp_hasDerivAt x h
  have hD : Continuous (Function.uncurry D) := by
    have he : Function.uncurry D =
        fun p => fderiv ℝ (Function.uncurry f) p (1,0) :=
      funext fun p => (ht _ _).deriv
    rw [he]
    exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := a-1) (b := a+1) |>.prod hK).exists_bound_of_continuousOn
    hD.continuousOn
  have hfa (x) : Continuous (f x) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hda : Continuous (D a) := hD.comp (continuous_const.prodMk continuous_id)
  refine And.symm (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := D)
    (Icc_mem_nhds (by linarith : a-1 < a) (by linarith : a < a+1))
    (Eventually.of_forall fun x => (hfa x).aestronglyMeasurable)
    (integrable hK hμ (hfa a)) hda.aestronglyMeasurable ?_ (integrable_const B) ?_)
  · filter_upwards [hμ] with y hy x hx using hB (x,y) ⟨hx,hy⟩
  · exact ae_of_all _ fun y x _ => (ht y x).differentiableAt.hasDerivAt

end BlockMax.CompactMean
