-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.SliceObservation

@[expose] public section
noncomputable section

open MeasureTheory Matrix Filter Set
namespace BlockMax.SliceMoment
open MidpointLaw PairLaw JointBudget
variable {k d : ℕ} {P : Set (Radii k)}
local notation "dim" => equal k d
local notation "ν" => pairs (body P dim)

/-- Integrate the deterministic observation bound on the actual slices.
The error term only involves widths and the linear observation coefficients. -/
theorem lower_integrated (hP : Admissible P) (hd : 0 < d) {B : Observer k d}
    (hb : Measurable B) (hi : Integrable (costWidth P B) ν) :
    Integrable (observed d (observation P B) B) ν ∧
      (∑ i, (d:ℝ) * Symbols.avgLogLength P dim i) +
        (∫ p, observed d (observation P B) B p ∂ν) ≤
      pivotMean (body P dim) + (∫ p, costWidth P B p ∂ν) + k := by
  let K := body P dim
  have hm : ∀ i, 0 < dim i := fun _ => hd
  have hk := hP.body_compact dim
  have hv := hP.volume_pos hm
  let _ := midLaw_probability hk hv
  let M := observation P B
  let R := observed d M B
  have hM : Measurable M := measurable_updated hk.measurableSet hb
  have hR : Measurable R := meas_observed hb hM
  have hn (p) : 0 ≤ R p := by
    have hu : (M (mid p)-1).PosSemidef := slice_gram hk _ _
    have hp := pos_of_gram hu
    have hl := Gaussian.log_mono PosDef.one hp hu
    rw [det_one,Real.log_one] at hl
    exact add_nonneg hl (mul_nonneg (by norm_num) (Ridge.nn hp _))
  let C := fun s => ∫ t, costWidth P B (PairLaw.join (s,t)) ∂uniform (slice K s)
  let H := fun (i : Coord dim) s => ∫ t, logLength P i (PairLaw.join (s,t)) ∂uniform (slice K s)
  let L := fun s => Real.log (pivot (slice K s)).det
  let G := fun s => L s + C s + k - ∑ i, H i s
  have ht (i : Coord dim) : Integrable (logLength P i) ν ∧
      (∫ p, logLength P i p ∂ν) = Symbols.avgLogLength P dim i.1 :=
    ScalarMean.logLength_mean hP hm i.1 i.2
  have hH (i : Coord dim) := integral_pairs hk hv (logLength_meas hP i) (ht i).1
  obtain ⟨hc,he⟩ := integral_pairs hk hv (measurable_costWidth hP hb) hi
  change Integrable C (midLaw K) at hc
  change (∫ p, costWidth P B p ∂ν) = ∫ s,C s ∂midLaw K at he
  have hl : Integrable L (midLaw K) := pivot_integrable hk hv
  have hsum : Integrable (fun s => ∑ i,H i s) (midLaw K) :=
    integrable_finsetSum _ fun i _ => (hH i).1
  have hg1 : Integrable (fun s => L s+C s) (midLaw K) := hl.add hc
  have hg2 : Integrable (fun s => L s+C s+k) (midLaw K) := hg1.add (integrable_const _)
  have hg : Integrable G (midLaw K) := hg2.sub hsum
  have hu : ∀ᵐ s ∂midLaw K,
      Integrable (fun t => R (PairLaw.join (s,t))) (uniform (slice K s)) ∧
      (∫ t, R (PairLaw.join (s,t)) ∂uniform (slice K s)) ≤ G s := by
    filter_upwards [ae_slice_volume hk.measurableSet] with s hs
    have hmid (t : Point dim) : R (PairLaw.join (s,t)) = localCost (slice K s) (B s) t := by
      have hh := split_join (s,t)
      have hx : mid (PairLaw.join (s,t)) = s := congrArg Prod.fst hh
      have hy : dif (PairLaw.join (s,t)) = t := congrArg Prod.snd hh
      unfold R observed
      rw [hx,hy]
      rfl
    have heq : (fun t => R (PairLaw.join (s,t))) = localCost (slice K s) (B s) := funext hmid
    rw [heq]
    have hcom := isCompact_slice hk s
    let _ := uniform_probability hs.1 hs.2
    have ha : ∀ᵐ t ∂uniform (slice K s), t ∈ slice K s :=
      Measure.ae_smul_measure (ae_restrict_mem hcom.measurableSet) _
    refine ⟨CompactMean.integrable hcom ha (continuous_const.add (continuous_const.mul
      ((Ridge.quad_cont _).comp (B s).mulVecLin.continuous_of_finiteDimensional))),?_⟩
    have hh (i : Coord dim) : H i s = ∫ t, Real.log ((PivotFiber.half (slice K s) i t)^2)
        ∂uniform (slice K s) :=
      integral_congr_ae (ha.mono fun t ht => length_join hP ht i)
    have hc' : C s = ∫ t, widthCost (slice K s) (B s) t ∂uniform (slice K s) :=
      integral_congr_ae (ha.mono fun t ht => costWidth_join hP B s ht)
    unfold G L
    simp_rw [hh,hc']
    rw [le_sub_iff_add_le,add_comm]
    exact slice_lower hcom (convex_slice (hP.body_convex _) s) hs.1
      (centered hk.measurableSet s) (B s)
  obtain ⟨hri,hr⟩ := transfer hk hv hR hn hg hu
  refine ⟨hri,?_⟩
  have hL : pivotMean K = ∫ s,L s ∂midLaw K := (integral_midLaw hk.measurableSet _).symm
  have hhs : (∫ s, ∑ i,H i s ∂midLaw K) = ∑ i, (d:ℝ) * Symbols.avgLogLength P dim i := by
    rw [integral_finsetSum _ (show ∀ i ∈ Finset.univ, Integrable (H i) (midLaw K)
      from fun i _ => (hH i).1)]
    have hhs' (i) : (∫ s, H i s ∂midLaw K) = Symbols.avgLogLength P dim i.1 :=
      (hH i).2.symm.trans (ht i).2
    simp_rw [hhs']
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ _ : Fin (dim i), Symbols.avgLogLength P dim i) = _
    rw [Finset.sum_const,nsmul_eq_mul]
    have e : (Finset.univ : Finset (Fin (dim i))).card = d :=
      Finset.card_univ.trans (Fintype.card_fin d)
    rw [e]
  unfold G at hr
  rw [integral_sub hg2 hsum,integral_add hg1 (integrable_const _),integral_add hl hc,
    integral_const,probReal_univ,one_smul,hhs,← he,← hL] at hr
  rw [add_comm]
  exact le_sub_iff_add_le.mp hr

end BlockMax.SliceMoment
