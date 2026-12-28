-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.EntropyBase

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal
namespace BlockMax.EntropyTest
open PairLaw MidpointLaw PrefixLaw FaceDensity
variable {k d : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

abbrev Input (m : Fin k → ℕ) := Radii k × Radii k × Point m

def run (p : Pair (Coord m)) : Input m := (radius p.1,radius p.2,mid p)

def price (P : Set (Radii k)) (c : Input m → ℝ) (z : Input m) :=
  test (midDensity (body P m) z.2.2) (c z)

def reference (P : Set (Radii k)) (c : Input m → ℝ) (L : ℝ) (z : Input m) :=
  ENNReal.ofReal (midDensity (body P m) z.2.2) * ENNReal.ofReal (Real.exp (L - c z))

def refMass (P : Set (Radii k)) (c : Input m → ℝ) (L : ℝ) (r s : Radii k) :=
  ∫⁻ x, reference P c L (r,s,x)

def Valid (P : Set (Radii k)) (c : Input m → ℝ) (L C : ℝ) : Prop :=
  ∀ x : Point m, (∫⁻ s, ∫⁻ r, ENNReal.ofReal (Real.exp (L-c (r,s,x))) ∂radiiLaw P m
    ∂radiiLaw P m) ≤ ENNReal.ofReal C

variable {c : Input m → ℝ} {L C : ℝ}

lemma meas_price (hP : Admissible P) (hc : Measurable c) : Measurable (price P c) := by
  have h := measurable_midDensity (hP.body_compact m).measurableSet
  have hu : Measurable (fun z : Input m => midDensity (body P m) z.2.2) :=
    h.comp measurable_snd.snd
  exact Measurable.ite (measurableSet_lt measurable_const hu)
    ((hu.log.neg.add hc).ennreal_ofReal) measurable_const

lemma meas_ref (hP : Admissible P) (hc : Measurable c) (L : ℝ) :
    Measurable (reference P c L) :=
  (((measurable_midDensity (hP.body_compact m).measurableSet).comp
    measurable_snd.snd).ennreal_ofReal).mul ((measurable_const.sub hc).exp.ennreal_ofReal)

lemma meas_refMass (hP : Admissible P) (hc : Measurable c) (L : ℝ) :
    Measurable (Function.uncurry (refMass P c L)) := by
  have h : Measurable (fun z : (Radii k × Radii k) × Point m =>
      reference P c L (z.1.1,z.1.2,z.2)) := (meas_ref hP hc L).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  exact h.lintegral_prod_right'

lemma ref_bound (hP : Admissible P) (hm : ∀ i, 0 < m i) (hc : Measurable c)
    (hv : Valid P c L C) :
    (∫⁻ r, ∫⁻ s, refMass P c L r s ∂radiiLaw P m ∂radiiLaw P m) ≤ ENNReal.ofReal C := by
  let ρ := radiiLaw P m
  let _ := radii_probability hP hm
  have hh (r : Radii k) :
      (∫⁻ s, refMass P c L r s ∂ρ) =
      ∫⁻ x, ∫⁻ s, reference P c L (r,s,x) ∂ρ ∂volume :=
    lintegral_lintegral_swap (f := fun s x => reference P c L (r,s,x))
      ((meas_ref hP hc L).comp (measurable_const.prodMk measurable_id)).aemeasurable
  have h : Measurable (fun z : (Radii k × Point m) × Radii k =>
      reference P c L (z.1.1,z.2,z.1.2)) := (meas_ref hP hc L).comp
    (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  have hvr (x : Point m) : (∫⁻ r, ∫⁻ s, reference P c L (r,s,x) ∂ρ ∂ρ) ≤
      ENNReal.ofReal (midDensity (body P m) x) * ENNReal.ofReal C := by
    have hu : Measurable (fun z : Radii k × Radii k => reference P c L (z.1,z.2,x)) :=
      (meas_ref hP hc L).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    rw [lintegral_lintegral_swap (f := fun r s => reference P c L (r,s,x)) hu.aemeasurable]
    unfold reference
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (hv x) _
  change (∫⁻ r, ∫⁻ s, refMass P c L r s ∂ρ ∂ρ) ≤ _
  simp_rw [hh]
  rw [lintegral_lintegral_swap (f := fun r x => ∫⁻ s, reference P c L (r,s,x) ∂ρ)
    h.lintegral_prod_right'.aemeasurable]
  refine (lintegral_mono hvr).trans ?_
  have hk := hP.body_compact m
  have hvol := hP.volume_pos hm
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_midDensity hk hvol)
      (ae_of_all _ (midDensity_nonneg _)),integral_midDensity hk hvol,ENNReal.ofReal_one,one_mul]

/-- The cost is paid in the actual experiment. At zero-density midpoints the
extended nonnegative test can be infinite without affecting the mean. -/
lemma price_eq (hP : Admissible P) (h1 : AtOne P) (hm : ∀ i, 0 < m i)
    (hn : ∀ᵐ z ∂pairs (body P m), 0 ≤ c (run z))
    (hi : Integrable (fun z => c (run z)) (pairs (body P m))) :
    (∫⁻ z, price P c (run z) ∂pairs (body P m)) =
      ENNReal.ofReal (midEntropy (body P m) + ∫ z, c (run z) ∂pairs (body P m)) := by
  let K := body P m
  have hk := hP.body_compact m
  have hV := hP.volume_pos hm
  have hM := LocationMix.midpoint hk hV
  let B := fun p : Pair (Coord m) => Real.log (midDensity K (mid p))
  have hb : Integrable B (pairs K) :=
    hM.integrable_comp_of_integrable (LocationMix.log_integrable hk hV)
  have he : (∫ p, B p ∂pairs K) = -midEntropy K := by
    rw [midEntropy,neg_neg,← integral_midLaw hk.measurableSet (fun x => Real.log (midDensity K x)),
      ← hM.map_eq,integral_map hM.aemeasurable
        (measurable_midDensity hk.measurableSet).log.aestronglyMeasurable]
  let W := fun p => -B p + c (run p)
  have hw : Integrable W (pairs K) := hb.neg.add hi
  have hu : 0 ≤ᵐ[pairs K] W := hn.mono fun p hp =>
    add_nonneg (neg_nonneg.mpr (Real.log_nonpos (midDensity_nonneg _ _)
      (density_at_most_one hP h1 hm _))) hp
  have ha : ∀ᵐ z ∂pairs K, price P c (run z) = ENNReal.ofReal (W z) := by
    filter_upwards [hM.quasiMeasurePreserving.ae (ae_slice_volume hk.measurableSet)] with z hz
    exact ite_eq_left ((midDensity_pos_iff hk hV _).mpr hz.1)
  have hv : (∫ p, W p ∂pairs K) = midEntropy K + ∫ p, c (run p) ∂pairs K := by
    unfold W
    have hn' : Integrable (fun p => -B p) (pairs K) := hb.neg
    rw [integral_add hn' hi,integral_neg,he,neg_neg]
  exact (lintegral_congr_ae ha).trans
    ((ofReal_integral_eq_lintegral_ofReal hw hu).symm.trans (congrArg ENNReal.ofReal hv))

end BlockMax.EntropyTest
