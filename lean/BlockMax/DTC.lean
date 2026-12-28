-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.ReferenceBudget
public import BlockMax.SlotSum
public import BlockMax.DirectProof

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace BlockMax.Reference
open Budget Exponential RealBatch

variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)} {a : Radii k}

lemma log_hit_rest (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (ha : ∀ i, 0 < a i) (hs : P ⊆ box a) (i : Fin k) :
    H (ref a m) (law P m) (hit P m) (rest m i) =
      (m i : ℝ) * (logMean P m i - Real.log (a i)) := by
  let _ := (RefLaw.ref_restrict_hit hP hm ha hs).1
  let _ := law_probability hP hm
  let _ := hP.uniform_probability hm
  have h := conditioning hP hm ha hs
  have hZ := (z_eq (Q := ref a m) h.measurable (rest_le m i)).filter_mono h.ac.ae_le
  have he := hZ.trans (RefLaw.cond_hit_eq hP hm ha hs i)
  have hl : (fun x => Real.log (z (ref a m) (hit P m) (rest m i) x)) =ᵐ[law P m]
      fun x => (m i : ℝ) * (Real.log (permitted P i x.1) - Real.log (a i)) := by
    filter_upwards [he,(fst_preserving P m).quasiMeasurePreserving.ae
      (Independent.ae_permitted_pos hP (hm i))] with x hx hp
    rw [hx,Real.log_pow, Real.log_div hp.ne' (ha i).ne']
  rw [H,integral_congr_ae hl,integral_const_mul]
  have hi := LogWidth.integrable_log_permitted hP hm i
  have him : Integrable (fun x : Experiment m => Real.log (permitted P i x.1)) (law P m) :=
    (fst_preserving P m).integrable_comp_of_integrable hi
  have heq : (∫ x, Real.log (permitted P i x.1) ∂law P m) = logMean P m i :=
    calc
      _ = ∫ x, Real.log (permitted P i x) ∂(law P m).map Prod.fst :=
        (integral_map measurable_fst.aemeasurable (by
          rw [(fst_preserving P m).map_eq]
          exact hi.aestronglyMeasurable)).symm
      _ = _ := by rw [(fst_preserving P m).map_eq]; rfl
  rw [integral_sub (f := fun x : Experiment m => Real.log (permitted P i x.1))
    him (integrable_const _), heq,integral_const,probReal_univ,one_smul]

lemma initial (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (ha : ∀ i, 0 < a i) (hs : P ⊆ box a) :
    remaining P m a ∅ = dual P m := by
  obtain ⟨hp,hv,_,_⟩ := RefLaw.ref_restrict_hit hP hm ha hs
  let _ := law_probability hP hm
  have h0 : observed P (∅ : Set (Slot m)) = ⊥ := by simp [observed]
  have hvol : 0 < volume.real (body P m) :=
    ENNReal.toReal_pos (hP.volume_pos hm).ne' (hP.body_compact m).measure_lt_top.ne
  have hh (i : Fin k) : 0 < (2 * a i)^m i := pow_pos (by have := ha i; positivity) _
  rw [remaining,h0,potential,(conditioning hP hm ha hs).bottom,hv,box,
    CubeGap.volume_real_body_Icc ha, Real.log_div hvol.ne'
      (Finset.prod_pos fun i _ => hh i).ne',Real.log_prod (fun i _ => (hh i).ne'),
    dual, sub_sub, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bot_sup_eq, log_hit_rest hP hm ha hs, Real.log_pow,
    Real.log_mul (by norm_num) (ha i).ne']
  ring

/-- Each drop pays for the variance of the forecast of the next binary event. -/
theorem drop_pays (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (ha : ∀ i, 0 < a i) (hs : P ⊆ box a) (i : Fin k) (j : Fin (batches m))
    (b : Fin (size (m i))) :
    let s := {t : Slot m | before i j b t}
    contribution P m i j b ≤ remaining P m a s -
      remaining P m a (insert (⟨i,j,b⟩ : Slot m) s) := by
  let _ := (RefLaw.ref_restrict_hit hP hm ha hs).1
  let _ := law_probability hP hm
  let s := {t : Slot m | before i j b t}
  let t := (⟨i,j,b⟩ : Slot m)
  let D := MeasurableSpace.comap (obs P t) inferInstance
  let E := obs P t ⁻¹' Ioi 1
  have hD : D ≤ block m i := (obs_local P t).comap_le
  have hE : MeasurableSet[observed P s ⊔ D] E :=
    (show D ≤ observed P s ⊔ D from le_sup_right) E ((show Measurable[D] (obs P t) from Measurable.of_comap_le le_rfl)
      measurableSet_Ioi)
  have h := potential_step (conditioning hP hm ha hs) (product_law ha hm) (observed_split P s)
    i hD hE (G := observed P s ⊔ OneRate.others m i) le_sup_left
    (sup_le_sup_left (others_le m i) _)
  dsimp only
  rw [remaining,remaining,observed_insert,contribution,← integral_congr_ae
    (condVar_congr_ae (m := past P m i j b) (OneRate.exceedance_pos hP hm i j b)),
    past_eq_observed]
  exact h

/-- The dual total correlation budget for the full finite array of exponential observations.
All conditional laws are those of the actual uniform body and independent unit noises. -/
theorem chain (hk : 1 ≤ k) (hP : Admissible P) (hm : ∀ i, 0 < m i) : Chain P m := by
  obtain ⟨a,ha,hs⟩ := exists_box hP
  exact (SlotSum.sum_contribution_le (remaining P m a) (remaining_nonneg hk hP hm ha hs _)
    (drop_pays hP hm ha hs)).trans_eq (initial hP hm ha hs)

end BlockMax.Reference
namespace BlockMax

theorem exponential_budget : ExponentialBudget :=
  ⟨1,fun _ hk _ hP _ hm => Reference.chain hk hP hm⟩

/-- Theorem 2.1. The sharp cube comparison with a uniform logarithmic gain
and equality exactly for coordinate boxes, for all sufficiently large block sizes. -/
theorem sharp_cube : DirectClaim :=
  direct_of_budget exponential_budget

end BlockMax
