-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import BlockMax.Exponential
public import BlockMax.Independent
public import BlockMax.Retain

/-! Version 1.00. Section 2, weighted deviations of the sum preceding a block observation. -/

@[expose] public section
noncomputable section

namespace BlockMax.ExpLoss

open MeasureTheory ProbabilityTheory Filter Set Exponential
open scoped ENNReal

variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)}

/-- Slots of block `i` strictly before position `(j,a)` in the experiment. -/
def priorSlots (m : Fin k → ℕ) (i : Fin k) (j a : ℕ) : Finset (Slot m) := by
  classical
  let e : Fin (batches m) × Fin (size (m i)) ↪ Slot m :=
    ⟨fun p => ⟨i, p⟩, fun p q h => by simpa using h⟩
  exact (Finset.univ.filter fun p => before i j a (e p)).map e

/-- Every selected position has exactly `j * size (m i) + a` predecessors in its block. -/
theorem card_priorSlots (i : Fin k) {j a : ℕ} (hj : j < count (m i)) (ha : a < size (m i)) :
    (priorSlots m i j a).card = j * size (m i) + a := by
  classical
  let l : Fin (batches m) :=
    ⟨j, hj.trans_le (Finset.le_sup (f := fun r => count (m r)) (Finset.mem_univ i))⟩
  let b : Fin (size (m i)) := ⟨a, ha⟩
  unfold priorSlots
  rw [Finset.card_map]
  trans ((Finset.Iio l ×ˢ (Finset.univ : Finset (Fin (size (m i))))) ∪
    ({l} ×ˢ Finset.Iio b)).card
  · congr 1
    ext ⟨u, w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, Finset.mem_singleton, Finset.mem_Iio, and_true]
    change before i j a (m := m) ⟨i, u, w⟩ ↔ u < l ∨ u = l ∧ w < b
    simp [before, l, b, Fin.lt_def, Fin.ext_iff, -Fin.val_fin_lt]
  · rw [Finset.card_union_of_disjoint]
    · simp [Fin.card_Iio, l, b]
    · rw [Finset.disjoint_left]
      rintro ⟨u, w⟩ hu hw
      have he : u = l := Finset.mem_singleton.mp (Finset.mem_product.mp hw).1
      exact (ne_of_lt (Finset.mem_Iio.mp (Finset.mem_product.mp hu).1)) he

/-- The unscaled noise sum over any finite set of experiment slots. -/
def noiseSum (s : Finset (Slot m)) : (Slot m → ℝ) → ℝ :=
  ∑ t ∈ s, fun z => z t

/-- The common block rate factors out of the entire prefix, including an empty prefix. -/
theorem priorSum_eq (P : Set (Radii k)) (i : Fin k) (j a : ℕ) (x : Experiment m) :
    priorSum P i j a x =
      noiseSum (priorSlots m i j a) x.2 / (radius x.1 i / meanWidth P m i) := by
  classical
  unfold priorSum priorSlots noiseSum
  rw [Finset.sum_apply, Finset.sum_map, Finset.sum_filter, Fintype.sum_prod_type]
  simp [Finset.sum_div, prefixValues, obs, ite_div]
  rfl

/-- Marginal law of the unit-rate noise array in the experiment. -/
abbrev noiseLaw (m : Fin k → ℕ) : Measure (Slot m → ℝ) :=
  Measure.pi fun _ => expMeasure 1

/-- Under the product noise law, each slot is a unit exponential. -/
private lemma slot_law (t : Slot m) :
    HasLaw (fun z : Slot m → ℝ => z t) (expMeasure 1) (noiseLaw m) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  exact (measurePreserving_eval (fun _ : Slot m => expMeasure 1) t).hasLaw

/-- Distinct slots are jointly independent under the product noise marginal. -/
private lemma slots_independent (m : Fin k → ℕ) :
    iIndepFun (fun t (z : Slot m → ℝ) => z t) (noiseLaw m) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  exact iIndepFun_pi (μ := fun _ : Slot m => expMeasure 1) (X := fun _ => id)
    (fun _ => aemeasurable_id)

/-- Chebyshev for any subset of the independent noises, with its exact variance. -/
theorem noiseSum_deviation (s : Finset (Slot m)) {r : ℝ} (hr : 0 < r) :
    (noiseLaw m).real {z | r < |noiseSum s z - (s.card : ℝ)|} ≤ (s.card : ℝ) / r ^ 2 := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let Z (t : Slot m) (z : Slot m → ℝ) := z t
  obtain ⟨hlp, hmean, hvar⟩ := Retain.unitExp_stats
  have hZ (t : Slot m) : MemLp (Z t) 2 (noiseLaw m) := (slot_law t).memLp hlp
  have hsum : MemLp (noiseSum s) 2 (noiseLaw m) := memLp_finsetSum' s fun t _ => hZ t
  have hind : iIndepFun Z (noiseLaw m) := slots_independent m
  have hm : ∫ z, noiseSum s z ∂noiseLaw m = (s.card : ℝ) := by
    have he (t : Slot m) : ∫ z, Z t z ∂noiseLaw m = 1 := (slot_law t).integral_eq.trans hmean
    change ∫ z, (∑ t ∈ s, Z t) z ∂noiseLaw m = _
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun t _ => (hZ t).integrable one_le_two)]
    simp [he]
  have hv : Var[noiseSum s; noiseLaw m] = (s.card : ℝ) := by
    have he (t : Slot m) : Var[Z t; noiseLaw m] = 1 := (slot_law t).variance_eq.trans hvar
    change Var[∑ t ∈ s, Z t; noiseLaw m] = _
    rw [IndepFun.variance_sum (fun t _ => hZ t) (fun _ _ _ _ h => hind.indepFun h)]
    simp [he]
  have h := meas_ge_le_variance_div_sq hsum hr
  rw [hm, hv] at h
  refine le_trans ?_ (ENNReal.toReal_le_of_le_ofReal (by positivity) h)
  exact measureReal_mono fun z (hz : r < |noiseSum s z - (s.card : ℝ)|) => hz.le

/-- Compactness bounds the permitted width even when some blocks have size zero. -/
private lemma width_memLp (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    MemLp (permitted P i) 2 (uniform (body P m)) := by
  let _ := Independent.uniform_probability hP m
  obtain ⟨C, hC⟩ := hP.upper i
  apply MemLp.of_bound (Independent.measurable_permitted hP i).aestronglyMeasurable C
  filter_upwards [hP.ae_body m] with x hx
  have h₀ : 0 ≤ permitted P i x := (radius_nonneg x i).trans (hP.le_width hx i)
  rw [Real.norm_of_nonneg h₀]
  simpa [permitted] using hC _ (hP.width_mem hx i)

/-- In a positive-dimensional block the normalized squared deviation has mean `v`. -/
theorem integral_width_sq (hP : Admissible P) (i : Fin k) (hi : 0 < m i) :
    (∫ x, (permitted P i x / meanWidth P m i - 1) ^ 2 ∂uniform (body P m)) = v P m i := by
  let _ := Independent.uniform_probability hP m
  have hmean : meanWidth P m i ≠ 0 := by
    intro he
    have hp := Independent.ae_permitted_pos hP hi
    have hz := (integral_eq_zero_iff_of_nonneg_ae (hp.mono fun _ h => h.le)
      ((width_memLp hP m i).integrable one_le_two)).mp he
    obtain ⟨x, hx, hx₀⟩ := (hp.and hz).exists
    exact hx.ne' hx₀
  unfold v widthVar
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← div_pow, sub_div, div_self hmean]

/-- Squared deviation is integrable under the full observation law. -/
theorem integrable_scaled_sq (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) :
    Integrable (fun x => (scaled P i x - 1) ^ 2) (law P m) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let _ := Independent.uniform_probability hP m
  have h : MemLp (fun x : Point m => permitted P i x / meanWidth P m i) 2
      (uniform (body P m)) := by
    simp only [div_eq_mul_inv, mul_comm (permitted P i _)]
    exact (width_memLp hP m i).const_mul _
  exact (h.sub (memLp_const (1 : ℝ))).integrable_sq.comp_fst (noiseLaw m)

/-- Events on either component of the experiment separate under the width weight. -/
theorem integral_scaled_rect (hP : Admissible P) (i : Fin k)
    (s : Set (Point m)) (t : Set (Slot m → ℝ)) :
    (∫ x in s ×ˢ t, (scaled P i x - 1) ^ 2 ∂law P m) =
      (∫ x in s, (permitted P i x / meanWidth P m i - 1) ^ 2 ∂uniform (body P m)) *
        (noiseLaw m).real t := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let _ := Independent.uniform_probability hP m
  simpa only [mul_one, setIntegral_const, smul_eq_mul, scaled, law, noiseLaw] using
    setIntegral_prod_mul (μ := uniform (body P m)) (ν := noiseLaw m)
      (fun x => (permitted P i x / meanWidth P m i - 1) ^ 2) (fun _ => (1 : ℝ)) s t

/-- A width tail on the experiment is exactly the corresponding uniform-volume tail. -/
theorem integral_scaled_tail (hP : Admissible P) (m : Fin k → ℕ) (i : Fin k) (δ : ℝ) :
    (∫ x in {x | δ < |scaled P i x - 1|}, (scaled P i x - 1) ^ 2 ∂law P m) =
      ∫ x in {x | δ < |permitted P i x / meanWidth P m i - 1|},
        (permitted P i x / meanWidth P m i - 1) ^ 2 ∂uniform (body P m) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have h := integral_scaled_rect hP i
    {x : Point m | δ < |permitted P i x / meanWidth P m i - 1|} univ
  rw [probReal_univ, mul_one, prod_univ] at h
  exact h

/-- A lower-tail event for the fraction is independent of the entire squared width weight. -/
theorem integral_fraction_lt (hP : Admissible P) (i : Fin k) (hi : 0 < m i) (u : ℝ) :
    (∫ x in {x | Independent.fraction P i x.1 < u}, (scaled P i x - 1) ^ 2 ∂law P m) =
      v P m i * (uniform (body P m)).real {x | Independent.fraction P i x < u} := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let _ := Independent.uniform_probability hP m
  let T : Point m → ℝ := Independent.fraction P i
  let f (r : ℝ) := (r / meanWidth P m i - 1) ^ 2
  let g := (Iio u).indicator (fun _ => (1 : ℝ))
  have hT : Measurable T := Independent.measurable_fraction hP i
  have hs : MeasurableSet {x | T x < u} := measurableSet_lt hT measurable_const
  have h := integral_scaled_rect hP i {x | T x < u} univ
  rw [probReal_univ, mul_one, prod_univ] at h
  refine h.trans ?_
  rw [← integral_indicator hs, ← integral_width_sq hP i hi, ← integral_indicator_one hs]
  have hind := (Independent.indepFun_permitted hP m i).integral_fun_comp_mul_comp
    (f := f) (g := g) (Independent.measurable_permitted hP i).aemeasurable hT.aemeasurable
    (by unfold f; fun_prop) (measurable_const.indicator measurableSet_Iio).aestronglyMeasurable
  refine Eq.trans ?_ (hind.trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : Independent.fraction P i x < u <;> simp [g, f, indicator, T, hx]
  · rfl

/-- Splitting a nonnegative integrable weight over a union only overcounts the overlap. -/
private lemma integral_union_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w : Ω → ℝ} (hw : Integrable w μ) (hw₀ : ∀ x, 0 ≤ w x)
    (s : Set Ω) {t : Set Ω} (ht : MeasurableSet t) :
    (∫ x in s ∪ t, w x ∂μ) ≤ (∫ x in s, w x ∂μ) + ∫ x in t, w x ∂μ := by
  rw [← Set.sdiff_union_self (s := s) (t := t),
    setIntegral_union Set.disjoint_sdiff_left ht hw.integrableOn hw.integrableOn]
  exact add_le_add_left
    (setIntegral_mono_set (s := s \ t) (t := s) hw.integrableOn (Eventually.of_forall hw₀)
      (Eventually.of_forall fun _ hx => hx.1)) _

/-- A central width, a large radius fraction and a central noise sum force a good prefix. -/
private lemma central_sum {d q δ B T G : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q)
    (hδ : δ ≤ 1 / 4) (hsmall : q * δ ≤ d / 128)
    (hB : |B - 1| ≤ δ) (ht : 1 - δ ≤ T) (ht' : T ≤ 1)
    (hg : |G - q| ≤ d / 32) :
    |G / (B * T) - q| ≤ d / 8 := by
  have hB' := abs_le.mp hB
  have h₁ : 1 - 2 * δ ≤ B * T := by
    have h := mul_le_mul (show 1 - δ ≤ B by linarith) ht
      (by linarith) (by linarith)
    nlinarith only [h, sq_nonneg δ]
  have h₂ : B * T ≤ 1 + δ :=
    (mul_le_of_le_one_right (by linarith : 0 ≤ B) ht').trans (by linarith)
  have h₃ : 1 / 2 ≤ B * T := by linarith
  have hpos : 0 < B * T := by linarith
  rw [show G / (B * T) - q = (G - q * (B * T)) / (B * T) by
    rw [sub_div, mul_div_cancel_right₀ _ hpos.ne'], abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have hlow := mul_le_mul_of_nonneg_left h₁ hq
  have hupp := mul_le_mul_of_nonneg_left h₂ hq
  have hden := mul_le_mul_of_nonneg_left h₃ hd
  rw [abs_le] at hg ⊢
  constructor <;> linarith

/-- In a positive-dimensional block any noise event costs its probability times `v`. -/
theorem integral_noise (hP : Admissible P) (i : Fin k) (hi : 0 < m i)
    (t : Set (Slot m → ℝ)) :
    (∫ x in {x | x.2 ∈ t}, (scaled P i x - 1) ^ 2 ∂law P m) = v P m i * (noiseLaw m).real t := by
  have h := integral_scaled_rect hP i univ t
  rw [univ_prod, setIntegral_univ, integral_width_sq hP i hi] at h
  exact h

/-- The experiment has total weight `v` in every positive-dimensional block. -/
theorem integral_scaled_sq (hP : Admissible P) (i : Fin k) (hi : 0 < m i) :
    (∫ x, (scaled P i x - 1) ^ 2 ∂law P m) = v P m i := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  simpa using integral_noise hP i hi univ

/-- A visit to a slot implies that its own block has positive dimension. -/
private lemma dimension_pos {a d : ℕ} (ha : a < size d) : 0 < d := by
  unfold size at ha
  omega

/-- The weighted bad prefix costs at most the weighted width tail and the two independent
deviation probabilities times `v`, whenever `q * δ ≤ m / 128` and `0 ≤ δ ≤ 1/4`. -/
theorem priorSum_split (hP : Admissible P) (i : Fin k)
    {j a : ℕ} (hj : j < count (m i)) (ha : a < size (m i))
    {δ ε η : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hsmall : ((j * size (m i) + a : ℕ) : ℝ) * δ ≤ (m i : ℝ) / 128)
    (htail : (∫ x in {x | δ < |scaled P i x - 1|}, (scaled P i x - 1) ^ 2 ∂law P m) ≤
      ε * v P m i)
    (hnoise : (noiseLaw m).real {z | (m i : ℝ) / 32 <
      |noiseSum (priorSlots m i j a) z - ((priorSlots m i j a).card : ℝ)|} ≤ η) :
    (∫ x in {x | (m i : ℝ) / 8 <
      |priorSum P i j a x - ((j * size (m i) + a : ℕ) : ℝ)|},
      (scaled P i x - 1) ^ 2 ∂law P m) ≤
        (ε + Real.exp (-(m i : ℝ) * δ) + η) * v P m i := by
  let _ := Independent.uniform_probability hP m
  have hi := dimension_pos ha
  rw [card_priorSlots i hj ha] at hnoise
  let q : ℝ := (j * size (m i) + a : ℕ)
  let W (x : Experiment m) := (scaled P i x - 1) ^ 2
  let T : Point m → ℝ := Independent.fraction P i
  let G := noiseSum (priorSlots m i j a)
  let A : Set (Experiment m) := {x | δ < |scaled P i x - 1|}
  let U : Set (Experiment m) := {x | T x.1 < 1 - δ}
  let N : Set (Experiment m) := {x | (m i : ℝ) / 32 < |G x.2 - q|}
  have hU : MeasurableSet U :=
    measurableSet_lt ((Independent.measurable_fraction hP i).comp measurable_fst) measurable_const
  have hG : Measurable G := by
    unfold G noiseSum
    fun_prop
  have hN : MeasurableSet N := measurableSet_lt measurable_const
    (((hG.comp measurable_snd).sub_const q).abs)
  have hcover : {x | (m i : ℝ) / 8 < |priorSum P i j a x - q|} ≤ᵐ[law P m] A ∪ U ∪ N := by
    unfold law
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hP.ae_body m)] with x hx
    intro hbad
    by_contra h
    simp only [A, U, N, mem_union, mem_ofPred_eq, not_or, not_lt] at h
    have hgood := central_sum (Nat.cast_nonneg (m i)) (show 0 ≤ q by unfold q; positivity)
      hδ hsmall h.1.1 h.1.2 (Independent.fraction_mem hP hx i).2 h.2
    have hrate : radius x.1 i / meanWidth P m i = scaled P i x * T x.1 := by
      rw [Independent.radius_eq_mul hP hx i]
      unfold scaled T
      ring
    apply not_lt_of_ge hgood
    change (m i : ℝ) / 8 < |priorSum P i j a x - q| at hbad
    rwa [priorSum_eq, hrate] at hbad
  have hT : (uniform (body P m)).real {x | T x < 1 - δ} ≤ Real.exp (-(m i : ℝ) * δ) :=
    Relative.prob_smallT_le ((hP.ae_body m).mono fun _ hx => Independent.fraction_mem hP hx i)
      (fun t ht => (Independent.cdf hP m i t ht).le) hδ₀
  have hu : (∫ x in U, W x ∂law P m) ≤ Real.exp (-(m i : ℝ) * δ) * v P m i := by
    refine (integral_fraction_lt hP i hi (1 - δ)).trans_le ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hT (Admissible.v_nonneg P m i)
  have hn : (∫ x in N, W x ∂law P m) ≤ η * v P m i := by
    refine (integral_noise hP i hi {z | (m i : ℝ) / 32 < |G z - q|}).trans_le ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hnoise (Admissible.v_nonneg P m i)
  have hw : Integrable W (law P m) := integrable_scaled_sq hP m i
  have hw₀ : ∀ x, 0 ≤ W x := fun _ => sq_nonneg _
  rw [add_mul, add_mul]
  refine (setIntegral_mono_set hw.integrableOn (Eventually.of_forall hw₀) hcover).trans ?_
  refine (integral_union_le hw hw₀ (A ∪ U) hN).trans (add_le_add ?_ hn)
  exact (integral_union_le hw hw₀ A hU).trans (add_le_add htail hu)

/-- The dyadic batch count is bounded by the fourth root in positive dimension. -/
theorem count_le_rpow {d : ℕ} (hd : 0 < d) :
    (count d : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) := by
  rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num),
    Real.rpow_ofNat]
  have h : (count d) ^ 4 ≤ d := by
    unfold count
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans
      (Nat.pow_log_le_self 2 hd.ne')
  exact_mod_cast h

/-- The deterministic prefix length bound holds throughout all selected batches. -/
theorem length_le_rpow {d j a : ℕ} (hd : 0 < d) (hj : j < count d) (ha : a < size d) :
    ((j * size d + a : ℕ) : ℝ) ≤ (d : ℝ) ^ (5 / 4 : ℝ) := by
  have h : j * size d + a ≤ count d * d := by
    calc
      _ ≤ (j + 1) * size d := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul hj (Nat.div_le_self d 2)
  rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add (by positivity : 0 < (d : ℝ)),
    Real.rpow_one]
  exact (show ((j * size d + a : ℕ) : ℝ) ≤ (count d : ℝ) * d by exact_mod_cast h).trans
    (mul_le_mul_of_nonneg_right (count_le_rpow hd) (by positivity))

/-- A uniform central interval and prefix length condition at the paper's scale. -/
private lemma scale_bounds {d q : ℝ} (hd : 128 ^ 12 ≤ d) (hq : q ≤ d ^ (5 / 4 : ℝ)) :
    d ^ (-(1 / 3) : ℝ) ≤ 1 / 4 ∧ q * d ^ (-(1 / 3) : ℝ) ≤ d / 128 := by
  have hd₀ : 0 < d := by linarith
  have hroot : 128 ≤ d ^ (1 / 12 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num) hd (show (0 : ℝ) ≤ 1 / 12 by norm_num)
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 128),
      show (↑(12 : ℕ) : ℝ) * (1 / 12) = 1 by norm_num, Real.rpow_one] at h
    exact h
  constructor
  · exact (Inverse.paper_scale_bounds (by linarith) hq).2.2.1.trans (by norm_num)
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 128)]
    calc
      _ ≤ d ^ (5 / 4 : ℝ) * d ^ (-(1 / 3) : ℝ) * d ^ (1 / 12 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hq (by positivity)) hroot
          (by norm_num) (by positivity)
      _ = d := by
        rw [← Real.rpow_add hd₀, ← Real.rpow_add hd₀,
          show (5 / 4 : ℝ) + -(1 / 3) + 1 / 12 = 1 by norm_num, Real.rpow_one]

/-- The power-law CDF forces a small-fraction probability below the inverse square root. -/
private lemma fraction_rate {d : ℝ} (hd : 1 ≤ d) :
    Real.exp (-d * d ^ (-(1 / 3) : ℝ)) ≤ d ^ (-(1 / 2) : ℝ) := by
  have hd₀ : 0 < d := by linarith
  rw [neg_mul, Real.exp_neg, Real.rpow_neg hd₀.le (1 / 2)]
  apply inv_anti₀ (by positivity)
  calc
    _ ≤ d ^ (1 + -(1 / 3) : ℝ) := Real.rpow_le_rpow_of_exponent_le hd (by norm_num)
    _ = d * d ^ (-(1 / 3) : ℝ) := by rw [Real.rpow_add hd₀, Real.rpow_one]
    _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

/-- The variance bound divided by the squared cutoff, uniformly in the prefix length. -/
private lemma chebyshev_rate {d q : ℝ} (hd : 1 ≤ d) (hq : q ≤ d ^ (5 / 4 : ℝ)) :
    q / (d / 32) ^ 2 ≤ 1024 * d ^ (-(1 / 2) : ℝ) := by
  have hd₀ : 0 < d := by linarith
  rw [div_le_iff₀ (by positivity)]
  refine hq.trans ?_
  calc
    _ ≤ d ^ (-(1 / 2) + 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd (by norm_num)
    _ = _ := by rw [Real.rpow_add hd₀, Real.rpow_ofNat]; ring

/-- Polynomial form of §2 (directsum). For an admissible body in the stated size range,
a weighted width tail at most `ε * v` suffices, uniformly over all selected slots. -/
theorem priorSum_chebyshev (hP : Admissible P) (i : Fin k)
    (hd : 128 ^ 12 ≤ (m i : ℝ)) {ε : ℝ}
    (htail : (∫ x in {x | (m i : ℝ) ^ (-(1 / 3) : ℝ) < |scaled P i x - 1|},
      (scaled P i x - 1) ^ 2 ∂law P m) ≤ ε * v P m i) :
    ∀ j < count (m i), ∀ a < size (m i),
      (∫ x in {x | (m i : ℝ) / 8 < |priorSum P i j a x - ((j * size (m i) + a : ℕ) : ℝ)|},
        (scaled P i x - 1) ^ 2 ∂law P m) ≤
          (ε + 1025 * (m i : ℝ) ^ (-(1 / 2) : ℝ)) * v P m i := by
  intro j hj a ha
  have hd₁ : 1 ≤ (m i : ℝ) := by linarith
  have hq := length_le_rpow (dimension_pos ha) hj ha
  obtain ⟨hδ, hsmall⟩ := scale_bounds hd hq
  have hnoise := noiseSum_deviation (priorSlots m i j a)
    (show 0 < (m i : ℝ) / 32 by positivity)
  refine (priorSum_split hP i hj ha (by positivity) hδ hsmall htail hnoise).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Admissible.v_nonneg P m i)
  rw [card_priorSlots i hj ha]
  linarith only [fraction_rate hd₁, chebyshev_rate hd₁ hq]

/-- Even after multiplying the polynomial rate by the number of batches, the loss
is eventually bounded by one half, for any fixed coefficient `C ≥ 0`. -/
theorem eventually_absorb (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ d : ℕ in atTop, ∀ j < count d,
      5 * (C * (d : ℝ) ^ (-(1 / 2) : ℝ)) * (2 + (j : ℝ)) ≤ 1 / 2 := by
  have hlim : Tendsto (fun d : ℕ => 15 * C * (d : ℝ) ^ (-(1 / 4) : ℝ)) atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (15 * C)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlim.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with d hd he
  intro j hj
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) < d := by linarith
  have hj' : (j : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) :=
    (Nat.cast_le.mpr hj.le).trans (count_le_rpow hd)
  have hr := Real.one_le_rpow hd₁ (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  calc
    _ ≤ 5 * (C * (d : ℝ) ^ (-(1 / 2) : ℝ)) * (3 * (d : ℝ) ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 15 * C * (d : ℝ) ^ (-(1 / 4) : ℝ) := by
      rw [show (-(1 / 4) : ℝ) = -(1 / 2) + 1 / 4 by norm_num, Real.rpow_add hd₀]
      ring
    _ ≤ _ := le_of_lt he

/-- Any fixed exponential width rate with positive decay eventually fits under `m^(-1/2)`. -/
private lemma eventually_width_rate (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop,
      C * Real.exp (-c * (d : ℝ) ^ (1 / 6 : ℝ)) ≤ (d : ℝ) ^ (-(1 / 2) : ℝ) := by
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 c hc).comp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).comp
      tendsto_natCast_atTop_atTop)).const_mul C
  rw [mul_zero] at hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlim.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with d hd he
  change C * (((d : ℝ) ^ (1 / 6 : ℝ)) ^ (3 : ℝ) *
    Real.exp (-c * (d : ℝ) ^ (1 / 6 : ℝ))) < 1 at he
  rw [← Real.rpow_mul (Nat.cast_nonneg d), show (1 / 6 : ℝ) * 3 = 1 / 2 by norm_num] at he
  rw [Real.rpow_neg (Nat.cast_nonneg d), ← one_div, le_div_iff₀ (by positivity)]
  linarith only [he]

/-- Polynomial version with a uniform cutoff depending only on the constants in (directtail).
For every admissible body and every sufficiently large block, the same rate controls both
the weighted bad prefix and the factor needed for absorption in the variance estimate. -/
theorem exists_polynomial_cutoff (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ D : ℕ, ∀ {n : ℕ} {Q : Set (Radii n)} {d : Fin n → ℕ}, Admissible Q →
      ∀ i : Fin n, D ≤ d i →
      (∫ x in {x | (d i : ℝ) ^ (-(1 / 3) : ℝ) < |scaled Q i x - 1|},
        (scaled Q i x - 1) ^ 2 ∂law Q d) ≤
          C * Real.exp (-c * (d i : ℝ) ^ (1 / 6 : ℝ)) * v Q d i →
      ∀ j < count (d i),
        5 * (1026 * (d i : ℝ) ^ (-(1 / 2) : ℝ)) * (2 + (j : ℝ)) ≤ 1 / 2 ∧
        ∀ a < size (d i),
          (∫ x in {x | (d i : ℝ) / 8 < |priorSum Q i j a x - ((j * size (d i) + a : ℕ) : ℝ)|},
            (scaled Q i x - 1) ^ 2 ∂law Q d) ≤
              1026 * (d i : ℝ) ^ (-(1 / 2) : ℝ) * v Q d i := by
  obtain ⟨D, hD⟩ := eventually_atTop.1 ((eventually_ge_atTop (128 ^ 12 : ℕ)).and
    ((eventually_width_rate C hc).and (eventually_absorb 1026 (by norm_num))))
  refine ⟨D, ?_⟩
  intro n Q d hQ i hd htail j hj
  obtain ⟨hs, hr, ha⟩ := hD (d i) hd
  refine ⟨ha j hj, fun a h => ?_⟩
  have hs' : 128 ^ 12 ≤ (d i : ℝ) := by exact_mod_cast hs
  refine (priorSum_chebyshev hQ i hs' htail j hj a h).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [hr]) (Admissible.v_nonneg Q d i)

/-- The exact transform of a unit exponential for real `t < 1`. -/
private lemma unitExp_transform {t : ℝ} (ht : t < 1) :
    (∫ x, Real.exp (t * x) ∂expMeasure 1) = 1 / (1 - t) := by
  change ∫ x, Real.exp (t * x) ∂volume.withDensity (exponentialPDF 1) = _
  have hm : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  have hfin : ∀ᵐ x ∂volume, exponentialPDF 1 x < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm hfin]
  calc
    _ = ∫ x : ℝ, (Ici 0).indicator (fun y => Real.exp ((t - 1) * y)) x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : 0 ≤ x
      · rw [indicator_of_mem (mem_Ici.mpr hx), exponentialPDF_of_nonneg hx,
          ENNReal.toReal_ofReal (by positivity), smul_eq_mul, one_mul, one_mul, ← Real.exp_add]
        congr 1
        ring
      · simp [exponentialPDF_of_neg (lt_of_not_ge hx), indicator_of_notMem, hx]
    _ = _ := by
      rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
        integral_exp_mul_Ioi (sub_neg.mpr ht), mul_zero, Real.exp_zero, ← neg_sub 1 t, neg_div_neg_eq]

/-- Independence gives the transform bound for any finite noise sum when `t ≤ 1/2`. -/
private lemma noiseSum_transform (s : Finset (Slot m)) {t : ℝ} (ht : t ≤ 1 / 2) :
    Integrable (fun z => Real.exp (t * noiseSum s z)) (noiseLaw m) ∧
      mgf (noiseSum s) (noiseLaw m) t ≤ Real.exp ((s.card : ℝ) * (t + 2 * t ^ 2)) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have ht' : t < 1 := by linarith
  have he := Retain.unitExp_integrable_exp ht'
  have hm (i : Slot m) :
      mgf (fun z : Slot m → ℝ => z i) (noiseLaw m) t = 1 / (1 - t) :=
    ((slot_law i).integral_comp he.aestronglyMeasurable).trans (unitExp_transform ht')
  have hb : 1 / (1 - t) ≤ Real.exp (t + 2 * t ^ 2) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_le_iff₀ (by linarith : 0 < 1 - t)]
    nlinarith only [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 2 * t by linarith)]
  have hi := slots_independent m
  constructor
  · exact hi.integrable_exp_mul_sum measurable_pi_apply (s := s)
      (fun i _ => (slot_law i).integrable_comp he)
  · unfold noiseSum
    rw [hi.mgf_sum measurable_pi_apply, Real.exp_natCast_mul]
    simp only [hm, Finset.prod_const]
    exact pow_le_pow_left₀ (div_nonneg zero_le_one (sub_nonneg.mpr ht'.le)) hb _

/-- The two-sided Chernoff estimate for the independent array. The hypothesis
`s.card * δ ≤ d/128` absorbs the quadratic term in both transforms. -/
theorem noiseSum_chernoff (s : Finset (Slot m)) {d δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hq : (s.card : ℝ) * δ ≤ d / 128) :
    (noiseLaw m).real {z | d / 32 < |noiseSum s z - (s.card : ℝ)|} ≤
      2 * Real.exp (-(d * δ) / 64) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let q : ℝ := s.card
  have hq' : q * δ * δ ≤ d / 128 * δ := mul_le_mul_of_nonneg_right hq hδ₀
  obtain ⟨hp, hmp⟩ := noiseSum_transform s hδ
  obtain ⟨hn, hmn⟩ := noiseSum_transform s (show -δ ≤ 1 / 2 by linarith)
  have hu : (noiseLaw m).real {z | q + d / 32 ≤ noiseSum s z} ≤
      Real.exp (-(d * δ) / 64) := by
    refine (measure_ge_le_exp_mul_mgf (q + d / 32) hδ₀ hp).trans ?_
    refine (mul_le_mul_of_nonneg_left hmp (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    unfold q at *
    linarith only [hq']
  have hl : (noiseLaw m).real {z | noiseSum s z ≤ q - d / 32} ≤
      Real.exp (-(d * δ) / 64) := by
    refine (measure_le_le_exp_mul_mgf (q - d / 32) (neg_nonpos.mpr hδ₀) hn).trans ?_
    refine (mul_le_mul_of_nonneg_left hmn (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    unfold q at *
    linarith only [hq']
  rw [two_mul]
  refine le_trans ?_ (add_le_add hu hl)
  refine le_trans ?_ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro z hz
  change d / 32 < |noiseSum s z - q| at hz
  change q + d / 32 ≤ noiseSum s z ∨ noiseSum s z ≤ q - d / 32
  rcases lt_abs.mp hz with h | h
  · left; linarith
  · right; linarith

/-- Exponential form with an arbitrary relative width tail `ε`. The two independent
deviations together cost at most `3 * exp (-m^(2/3) / 64)` times `v`. -/
theorem priorSum_chernoff (hP : Admissible P) (i : Fin k)
    (hd : 128 ^ 12 ≤ (m i : ℝ)) {ε : ℝ}
    (htail : (∫ x in {x | (m i : ℝ) ^ (-(1 / 3) : ℝ) < |scaled P i x - 1|},
      (scaled P i x - 1) ^ 2 ∂law P m) ≤ ε * v P m i) :
    ∀ j < count (m i), ∀ a < size (m i),
      (∫ x in {x | (m i : ℝ) / 8 < |priorSum P i j a x - ((j * size (m i) + a : ℕ) : ℝ)|},
        (scaled P i x - 1) ^ 2 ∂law P m) ≤
          (ε + 3 * Real.exp (-((m i : ℝ) ^ (2 / 3 : ℝ)) / 64)) * v P m i := by
  intro j hj a ha
  have hd₀ : 0 < (m i : ℝ) := by exact_mod_cast dimension_pos ha
  obtain ⟨hδ, hsmall⟩ := scale_bounds hd (length_le_rpow (dimension_pos ha) hj ha)
  have hnoise := noiseSum_chernoff (priorSlots m i j a) (d := (m i : ℝ)) (by positivity)
    (hδ.trans (by norm_num)) (by rw [card_priorSlots i hj ha]; exact hsmall)
  refine (priorSum_split hP i hj ha (by positivity) hδ hsmall htail hnoise).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Admissible.v_nonneg P m i)
  have hpow : (m i : ℝ) * (m i : ℝ) ^ (-(1 / 3) : ℝ) = (m i : ℝ) ^ (2 / 3 : ℝ) := by
    rw [show (2 / 3 : ℝ) = 1 + -(1 / 3) by norm_num, Real.rpow_add hd₀, Real.rpow_one]
  rw [neg_mul, hpow]
  have he : Real.exp (-((m i : ℝ) ^ (2 / 3 : ℝ))) ≤
      Real.exp (-((m i : ℝ) ^ (2 / 3 : ℝ)) / 64) :=
    Real.exp_le_exp.mpr (by linarith [Real.rpow_nonneg hd₀.le (2 / 3 : ℝ)])
  linarith only [he]

/-- Section 2 (directsum) under the actual experiment law. For admissible `P` and large
block size, only the weighted second-moment part of (directtail) is required. The output
constants are `C + 3` and `min c (1 / 64)`, uniformly over selected positions. -/
theorem directsum_large (hP : Admissible P) (i : Fin k)
    (hd : 128 ^ 12 ≤ (m i : ℝ)) {C c : ℝ} (hC : 0 ≤ C)
    (htail : (∫ x in {x | (m i : ℝ) ^ (-(1 / 3) : ℝ) < |scaled P i x - 1|},
      (scaled P i x - 1) ^ 2 ∂law P m) ≤
        C * Real.exp (-c * (m i : ℝ) ^ (1 / 6 : ℝ)) * v P m i) :
    ∀ j < count (m i), ∀ a < size (m i),
      (∫ x in {x | (m i : ℝ) / 8 < |priorSum P i j a x - ((j * size (m i) + a : ℕ) : ℝ)|},
        (scaled P i x - 1) ^ 2 ∂law P m) ≤
          (C + 3) * Real.exp (-min c (1 / 64) * (m i : ℝ) ^ (1 / 6 : ℝ)) * v P m i := by
  intro j hj a ha
  refine (priorSum_chernoff hP i hd htail j hj a ha).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Admissible.v_nonneg P m i)
  rw [add_mul]
  have hd₁ : 1 ≤ (m i : ℝ) := by linarith
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  · exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity)
  · have hpow := Real.rpow_le_rpow_of_exponent_le hd₁ (show (1 / 6 : ℝ) ≤ 2 / 3 by norm_num)
    have hmin := mul_le_mul_of_nonneg_right (min_le_right c (1 / 64))
      (show 0 ≤ (m i : ℝ) ^ (1 / 6 : ℝ) by positivity)
    linarith only [hpow, hmin]

/-- Below the large-block cutoff, the relaxed exponential coefficient is at least one. -/
private lemma small_block_rate {d C c : ℝ} (hd₀ : 0 ≤ d) (hd : d ≤ 128 ^ 12) (hC : 0 ≤ C) :
    1 ≤ (C + 3) * Real.exp (-min c (1 / 32768) * d ^ (1 / 6 : ℝ)) := by
  have hroot : d ^ (1 / 6 : ℝ) ≤ 16384 := by
    refine (Real.rpow_le_rpow hd₀ hd (by norm_num : (0 : ℝ) ≤ 1 / 6)).trans ?_
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 128),
      show (↑(12 : ℕ) : ℝ) * (1 / 6) = 2 by norm_num, Real.rpow_ofNat]
    norm_num
  have hmin := mul_le_mul_of_nonneg_right (min_le_right c (1 / 32768))
    (show 0 ≤ d ^ (1 / 6 : ℝ) by positivity)
  have he : 1 / 2 ≤ Real.exp (-min c (1 / 32768) * d ^ (1 / 6 : ℝ)) :=
    (show 1 / 2 ≤ -min c (1 / 32768) * d ^ (1 / 6 : ℝ) + 1 by
      linarith only [hmin, hroot]).trans (Real.add_one_le_exp _)
  exact (show (1 : ℝ) ≤ 2 * (1 / 2) by norm_num).trans
    (mul_le_mul (by linarith) he (by norm_num) (by linarith))

/-- Section 2 (directsum) in every dimension. For admissible `P`, the weighted width tail
from (directtail) with `C ≥ 0` gives the claimed estimate for every selected slot.
The decay constant `min c (1 / 32768)` is positive whenever the input `c` is positive. -/
theorem directsum (hP : Admissible P) (i : Fin k) {C c : ℝ} (hC : 0 ≤ C)
    (htail : (∫ x in {x | (m i : ℝ) ^ (-(1 / 3) : ℝ) < |scaled P i x - 1|},
      (scaled P i x - 1) ^ 2 ∂law P m) ≤
        C * Real.exp (-c * (m i : ℝ) ^ (1 / 6 : ℝ)) * v P m i) :
    ∀ j < count (m i), ∀ a < size (m i),
      (∫ x in {x | (m i : ℝ) / 8 < |priorSum P i j a x - ((j * size (m i) + a : ℕ) : ℝ)|},
        (scaled P i x - 1) ^ 2 ∂law P m) ≤
          (C + 3) * Real.exp (-min c (1 / 32768) * (m i : ℝ) ^ (1 / 6 : ℝ)) * v P m i := by
  intro j hj a ha
  rcases le_total (128 ^ 12 : ℝ) (m i : ℝ) with hd | hd
  · refine (directsum_large hP i hd hC htail j hj a ha).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Admissible.v_nonneg P m i)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_min_left c (by norm_num)))
      (by positivity)
  · refine (setIntegral_le_integral (integrable_scaled_sq hP m i)
      (Eventually.of_forall fun _ => sq_nonneg _)).trans ?_
    rw [integral_scaled_sq hP i (dimension_pos ha)]
    exact le_mul_of_one_le_left (Admissible.v_nonneg P m i)
      (small_block_rate (Nat.cast_nonneg _) hd hC)

end BlockMax.ExpLoss
