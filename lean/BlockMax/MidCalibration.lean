-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.BudgetOrder
public import BlockMax.Channel
public import BlockMax.ScalarMean

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace BlockMax.MidReference
open Budget PairLaw Symbols MidpointLaw

variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)} {R : ℝ}

lemma fst_mid (hP : Admissible P) (hm : ∀ i, 0 < m i) :
    MeasurePreserving (fun x : Trial m => mid x.1) (base P m) (midLaw (body P m)) := by
  let _ := hP.uniform_probability hm
  let _ := Channel.cube_probability m
  have h1 : MeasurePreserving Prod.fst (base P m) (pairs (body P m)) :=
    measurePreserving_fst
  have h2 : MeasurePreserving mid (pairs (body P m)) (midLaw (body P m)) :=
    ⟨meas_split.fst,map_midpoint (hP.body_compact _) (hP.volume_pos hm)⟩
  exact h2.comp h1

section
variable [IsProbabilityMeasure (ref m R)] [IsProbabilityMeasure (base P m)]

lemma full_log (hP : Admissible P) (hm : ∀ i, 0 < m i) (hR : 0 < R)
    (hc : Conditioning (ref m R) (base P m) (hit P m))
    (hmass : (ref m R).real (hit P m) = (volume.real (body P m))^2 /
      (2 ^ Fintype.card (Coord m) * (2 * R) ^ (2 * Fintype.card (Coord m))))
    (hz : (ref m R)⟦hit P m | complete m⟧ =ᵐ[base P m] fun x =>
      volume.real (slice (body P m) (mid x.1)) / (2 * R) ^ Fintype.card (Coord m)) :
    H (ref m R) (base P m) (hit P m) ⊥ - H (ref m R) (base P m) (hit P m) (complete m) =
      midEntropy (body P m) - Fintype.card (Coord m) * Real.log (2 * R) := by
  let K := body P m
  have hK := hP.body_compact m
  have hV := hP.volume_pos hm
  have hv := volumeReal_pos hK hV
  let f := fun s => Real.log (volume.real (slice K s))
  have hi : Integrable f (midLaw K) := by
    rw [midLaw,integrable_withDensity_iff_integrable_smul'
      (measurable_midDensity hK.measurableSet).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (midDensity_nonneg (body P m) _),smul_eq_mul]
    exact integrable_midDensity_mul_log_volume_slice hK hV
  have hb := fst_mid hP hm
  have hfi : Integrable (fun x : Trial m => f (mid x.1)) (base P m) :=
    hb.integrable_comp_of_integrable hi
  have hmap : (∫ x : Trial m, f (mid x.1) ∂base P m) = ∫ s, f s ∂midLaw K := by
    have hfm : AEStronglyMeasurable f ((base P m).map (fun x => mid x.1)) := by
      rw [hb.map_eq]; exact hi.aestronglyMeasurable
    have he := integral_map hb.aemeasurable hfm
    rw [hb.map_eq] at he
    exact he.symm
  have hfull := ((z_eq (Q := ref m R) hc.measurable (complete_le m)).filter_mono
    hc.ac.ae_le).trans hz
  have he : (fun x => Real.log (z (ref m R) (hit P m) (complete m) x)) =ᵐ[base P m]
      fun x => f (mid x.1) - Fintype.card (Coord m) * Real.log (2 * R) := by
    filter_upwards [hfull, hb.quasiMeasurePreserving.ae (ae_slice_volume hK.measurableSet)]
      with x hx hs
    rw [hx,Real.log_div (volumeReal_pos (isCompact_slice hK _) hs.1).ne' (by positivity),
      Real.log_pow]
  rw [hc.bottom,hmass,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    H,integral_congr_ae he,integral_sub hfi (integrable_const _),integral_const,
    probReal_univ,one_smul,hmap,integral_midLaw hK.measurableSet]
  unfold f K
  push_cast
  linarith only [midEntropy_add_integral_log_volume_slice hK hV]

lemma local_log (hP : Admissible P) (hm : ∀ i, 0 < m i) (hR : 0 < R)
    (hc : Conditioning (ref m R) (base P m) (hit P m)) (t : Coord m)
    (hrest : (ref m R)⟦hit P m | rest t⟧ =ᵐ[base P m] fun x =>
      permitted P t.1 x.1.1 * permitted P t.1 x.1.2 / (2 * R^2))
    (hseen : (ref m R)⟦hit P m | rest t ⊔ seen t⟧ =ᵐ[base P m] fun x =>
      Scalar.ℓ (permitted P t.1 x.1.1) (permitted P t.1 x.1.2) (mid x.1 t) / R) :
    H (ref m R) (base P m) (hit P m) (complete m ⊔ rest t) -
      H (ref m R) (base P m) (hit P m) (rest t) =
      Real.log (2 * R) - avgEntropy P m t.1 := by
  rw [complete_rest]
  let _ := hP.uniform_probability hm
  let _ := Channel.cube_probability m
  have hr := rest_le t
  have hs := sup_le hr ((seen_le t).trans (block_le t))
  have h1 := ((z_eq (Q := ref m R) hc.measurable hr).filter_mono hc.ac.ae_le).trans hrest
  have h2 := ((z_eq (Q := ref m R) hc.measurable hs).filter_mono hc.ac.ae_le).trans hseen
  let f := fun x : Pair (Coord m) =>
    Real.log (Scalar.f (permitted P t.1 x.1) (permitted P t.1 x.2) (mid x t))
  let _ : IsProbabilityMeasure (pairs (body P m)) := by unfold pairs; infer_instance
  have hi : Integrable f (pairs (body P m)) ∧
      (∫ x, f x ∂pairs (body P m)) = -avgEntropy P m t.1 := by
    rcases t with ⟨i,a⟩
    exact ScalarMean.logDensity_mean hP hm i a
  let _ : IsProbabilityMeasure (aux m) := Channel.cube_probability m
  have hfi : Integrable (fun x : Trial m => f x.1) (base P m) :=
    hi.1.comp_fst (aux m)
  have hi' : (∫ x : Trial m, f x.1 ∂base P m) = -avgEntropy P m t.1 := by
    change (∫ x, f x.1 ∂(pairs (body P m)).prod (aux m)) = _
    rw [integral_fun_fst f, probReal_univ, one_smul, hi.2]
  rw [H,H,← integral_sub (hc.log_integrable hs) (hc.log_integrable hr)]
  calc
    _ = ∫ x : Trial m, Real.log (2*R) + f x.1 ∂base P m := by
      apply integral_congr_ae
      filter_upwards [h1,h2,hc.z_pos hr,hc.z_pos hs] with x hx hy hp hq
      let a := permitted P t.1 x.1.1
      let b := permitted P t.1 x.1.2
      let u := mid x.1 t
      have he : z (ref m R) (hit P m) (rest t ⊔ seen t) x /
            z (ref m R) (hit P m) (rest t) x = 2*R*Scalar.f a b u := by
        rw [hx,hy]
        change Scalar.ℓ a b u / R / (a * b / (2 * R ^ 2)) = _
        unfold Scalar.f
        simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,pow_two]
        field_simp
      have hq' : 0 < Scalar.f a b u :=
        pos_of_mul_pos_right (he ▸ div_pos hq hp) (by positivity)
      rw [← Real.log_div hq.ne' hp.ne',he,Real.log_mul (by positivity) hq'.ne']
    _ = _ := by
      rw [integral_add (integrable_const _) hfi, integral_const,probReal_univ,one_smul,hi',sub_eq_add_neg]
end

end BlockMax.MidReference
