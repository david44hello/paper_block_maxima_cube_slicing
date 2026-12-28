-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.HalfLength
public import BlockMax.PairSlice
public import BlockMax.PivotFiber
public import BlockMax.Normalization

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace BlockMax
open MidpointLaw PairLaw

variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

lemma length_join (hP : Admissible P) {s t : Point m} (ht : t ∈ slice (body P m) s)
    (c : Coord m) :
    logLength P c (PairLaw.join (s,t)) =
      Real.log (PivotFiber.half (slice (body P m) s) c t ^ 2) := by
  have he : mid (PairLaw.join (s,t)) = s := congrArg Prod.fst (split_join (s,t))
  rw [logLength, he, PivotFiber.half, slice_coord hP ht, PairSlice.half_length]
  rfl

lemma pivot_integrable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Set (ι → ℝ)}
    (hK : IsCompact K) (hV : 0 < volume K) :
    Integrable (fun s => Real.log ((3:ℝ) • cov (slice K s)).det) (midLaw K) := by
  let _ := midLaw_probability hK hV
  have hi : Integrable (fun s => Real.log (cov (slice K s)).det) (midLaw K) := by
    rw [midLaw,integrable_withDensity_iff_integrable_smul'
      (measurable_midDensity hK.measurableSet).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (midDensity_nonneg K _),smul_eq_mul]
    exact integrable_midDensity_mul_log_det_cov_slice hK hV
  refine ((integrable_const ((Fintype.card ι : ℝ)*Real.log 3)).add hi).congr ?_
  filter_upwards [ae_cov_slice_posDef hK] with s hs
  exact (scaled_logdet hs.det_pos).symm

/-- Averaging the deterministic pivot bound over the midpoint gives the sum of
the log section lengths under the unconditional independent pair. -/
theorem pivot_pairs (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (hi : ∀ c : Coord m, Integrable (logLength P c) (pairs (body P m))) :
    (∑ c : Coord m, ∫ p, logLength P c p ∂pairs (body P m)) ≤ pivotMean (body P m) := by
  let K := body P m
  have hK := hP.body_compact m
  have hV := hP.volume_pos hm
  have hd (c : Coord m) := integral_pairs hK hV (logLength_meas hP c) (hi c)
  have he : (∑ c : Coord m, ∫ p, logLength P c p ∂pairs K) =
      ∫ s, ∑ c : Coord m,
        ∫ t, logLength P c (PairLaw.join (s,t)) ∂uniform (slice K s) ∂midLaw K := by
    rw [integral_finsetSum _ (fun c _ => (hd c).1)]
    exact Finset.sum_congr rfl fun c _ => (hd c).2
  have hp : pivotMean K = ∫ s, Real.log ((3:ℝ) • cov (slice K s)).det ∂midLaw K :=
    (integral_midLaw hK.measurableSet _).symm
  rw [he,hp]
  apply integral_mono_ae (integrable_finsetSum _ (fun c _ => (hd c).1)) (pivot_integrable hK hV)
  filter_upwards [ae_slice_volume hK.measurableSet] with s hs
  refine le_trans (le_of_eq ?_) (PivotFiber.sum_integral_log_half_sq_le_log_det
    (isCompact_slice hK s) (convex_slice (hP.body_convex m) s) hs.1)
  refine Finset.sum_congr rfl fun c _ => integral_congr_ae ?_
  filter_upwards [Measure.ae_smul_measure (ae_restrict_mem
    (measurableSet_slice hK.measurableSet s)) (volume (slice K s))⁻¹] with t ht
  exact length_join hP ht c

end BlockMax
