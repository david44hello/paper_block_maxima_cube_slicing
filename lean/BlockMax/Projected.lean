-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Bayes
public import BlockMax.RealBatch
public import BlockMax.SmoothExp
public import BlockMax.Variance

/-! # Projected posterior variance for a complete exponential batch

Version 1.00. Factor the projected test through the completed observations and
the new batch. Freeze the prefix in each conditional law, then use the score
covariance to identify the logarithmic derivative in the posterior bound.
-/

@[expose] public section
noncomputable section
namespace BlockMax.Projected

open MeasureTheory ProbabilityTheory Filter Exponential RealBatch SecantTaylor

variable {k : ℕ} {P : Set (Radii k)} {m l : Fin k → ℕ} {M : Radii k} {B : ℝ}

/-- A bounded measurable batch test at positive scales satisfies posterior BL
for admissible radii and dimensions at least two, for any past counts and sums. -/
theorem batch_variance (hP : Admissible P) (hm : ∀ i, 2 ≤ m i)
    (q : Fin k → ℕ) (s : Radii k) (hM : ∀ i, 0 < M i)
    {t : Point l → ℝ} (ht : Measurable t) (hb : ∀ u, |t u| ≤ B) :
    variance (SmoothExp.g M t) (Cutoff.law P (posteriorWeight m q s)) ≤
      ∫ r, Tilt.energy (power m q) (D (SmoothExp.g M t)) r
        ∂Cutoff.law P (posteriorWeight m q s) := by
  have hi := ((weight_continuous m q s).continuousOn.integrableOn_compact
    (μ := volume) hP.compact).integrable
  have hg := SmoothExp.measurable_g M ht
  apply posterior_variance hP hm q s (SmoothExp.contDiffOn_g hM ht hb) hg
  · apply hi.mul_bdd (c := B ^ 2) (hg.pow_const 2).aestronglyMeasurable
    filter_upwards [Cutoff.ae_mem_pos hP] with r hr
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (SmoothExp.abs_g_le hM hb hr.2) _
  · apply hi.mul_bdd (c := ∑ i, (B * Real.sqrt (l i)) ^ 2 / power m q i)
      (measurable_energy _ _).aestronglyMeasurable
    filter_upwards [Cutoff.ae_mem_pos hP] with r hr
    unfold Tilt.energy
    have hp (i) : 0 ≤ power m q i := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hp i))]
    refine Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ (hp i)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (SmoothExp.abs_D_g_le hM ht hb hr.2 i) 2

/-- At positive dimensions, the posterior powers at batch j are the score denominators. -/
private theorem power_eq_denom (hm : ∀ i, 0 < m i) (l : Fin k → ℕ) (j : ℕ) :
    power m (fun i => j * l i) = Retain.denom m l j := by
  funext i
  unfold power Retain.denom
  rw [Nat.cast_sub (by have := hm i; omega), Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  ring

section Conditioning

variable {Ω : Type} {G R : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- An almost sure identity holds inside almost every conditional law given G. -/
private theorem inside (hG : G ≤ mΩ) {p : Ω → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂condExpKernel μ G x, p y := by
  apply ae_of_ae_trim hG
  apply Measure.ae_ae_of_ae_comp
  rwa [condExpKernel_comp_trim hG]

/-- A countable vector of known observations is constant in the conditional law. -/
private theorem freeze {I : Type} [Countable I] {Z : Ω → I → ℝ}
    (hG : G ≤ mΩ) (hZ : Measurable[G] Z) :
    ∀ᵐ x ∂μ, Z =ᵐ[condExpKernel μ G x] fun _ => Z x := by
  filter_upwards [ae_all_iff.mpr fun i => Retain.known_in_kernel (μ := μ) hG
    ((measurable_pi_apply i).comp hZ)] with x hx
  filter_upwards [ae_all_iff.mpr hx] with y hy
  exact funext hy

omit [StandardBorelSpace Ω] in
/-- A bounded test measurable after adjoining U to a prefix Z factors through
the two vectors, with the same bound at every argument, including null fibers. -/
private theorem factor_test {I : Type} {Z : Ω → I → ℝ} {U : Ω → Point l} {f : Ω → ℝ}
    (hZ : G ≤ MeasurableSpace.comap Z inferInstance)
    (hf : Measurable[G ⊔ MeasurableSpace.comap U inferInstance] f)
    (hb : ∀ᵐ x ∂μ, |f x| ≤ B) :
    ∃ t : (I → ℝ) → Point l → ℝ, (∀ z, Measurable (t z)) ∧
      (∀ z u, |t z u| ≤ B) ∧ ∀ᵐ x ∂μ, f x = t (Z x) (U x) := by
  let V (x : Ω) := (Z x, U x)
  let A := MeasurableSpace.comap V inferInstance
  have hV : Measurable[A] V := Measurable.of_comap_le le_rfl
  have hA : G ⊔ MeasurableSpace.comap U inferInstance ≤ A :=
    sup_le (hZ.trans (measurable_fst.comp hV).comap_le) (measurable_snd.comp hV).comap_le
  obtain ⟨a, ha, he⟩ := (hf.mono hA le_rfl).exists_eq_measurable_comp
  have hB : 0 ≤ B := by
    obtain ⟨x, hx⟩ := hb.exists
    exact (abs_nonneg _).trans hx
  refine ⟨fun z u => max (-B) (min B (a (z, u))), fun z =>
    measurable_const.max (measurable_const.min (ha.comp (measurable_const.prodMk measurable_id))),
    fun z u => abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
  filter_upwards [hb] with x hx
  change f x = max (-B) (min B ((a ∘ V) x))
  rw [← he, min_eq_right (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]

omit [StandardBorelSpace Ω] in
/-- Covariances are unchanged by almost sure replacement of both variables. -/
private theorem cov_congr {ν : Measure Ω} {f g s t : Ω → ℝ}
    (hf : f =ᵐ[ν] g) (hs : s =ᵐ[ν] t) : cov[f, s; ν] = cov[g, t; ν] := by
  unfold covariance
  rw [integral_congr_ae hf, integral_congr_ae hs]
  apply integral_congr_ae
  filter_upwards [hf, hs] with y hy hsy
  rw [hy, hsy]

omit [StandardBorelSpace Ω] in
/-- Under the product batch law, the conditional mean and score covariance
are the smooth mean and its logarithmic derivative at the given positive radii. -/
private theorem batch_identities {ν : Measure Ω} {U : Ω → Point l}
    {r : Radii k} {t : Point l → ℝ} {f : Ω → ℝ} {S : Fin k → Ω → ℝ}
    (hU : Measurable U) (hl : ν.map U = SmoothExp.law l M r)
    (hM : ∀ i, 0 < M i) (hr : ∀ i, 0 < r i)
    (ht : Measurable t) (hb : ∀ u, |t u| ≤ B)
    (hf : f =ᵐ[ν] t ∘ U) (hs : ∀ i, S i =ᵐ[ν] SmoothExp.score l M r i ∘ U) :
    (∫ y, f y ∂ν) = SmoothExp.g M t r ∧
      ∀ i, cov[f, S i; ν] = D (SmoothExp.g M t) r i := by
  constructor
  · rw [SmoothExp.g, ← hl, integral_map hU.aemeasurable ht.aestronglyMeasurable]
    exact integral_congr_ae hf
  intro i
  have hscore : Measurable (SmoothExp.score l M r i) := by
    unfold SmoothExp.score
    fun_prop
  rw [SmoothExp.D_g_covariance hM ht hb hr, ← hl,
    covariance_map ht.aestronglyMeasurable hscore.aestronglyMeasurable hU.aemeasurable]
  exact cov_congr hf (hs i)

/-- Given the radius posterior at G, substitute the bounded prefix test in BL.
The square-integrable mean and integrable energy need agree with the smooth
expressions only almost surely under the original law. -/
private theorem conditional_variance {I : Type} [Countable I] {Z : Ω → I → ℝ}
    {r : Ω → Radii k} {Y W : Ω → ℝ} {q : Fin k → ℕ} {s : Ω → Radii k}
    {t : (I → ℝ) → Point l → ℝ}
    (hP : Admissible P) (hm : ∀ i, 2 ≤ m i) (hM : ∀ i, 0 < M i)
    (hG : G ≤ mΩ) (hZ : Measurable[G] Z) (hr : Measurable r)
    (hpost : ∀ᵐ x ∂μ, (condExpKernel μ G x).map r =
      Cutoff.law P (posteriorWeight m q (s x)))
    (ht : ∀ z, Measurable (t z)) (hb : ∀ z u, |t z u| ≤ B)
    (hY : MemLp Y 2 μ) (hW : Integrable W μ)
    (he : ∀ᵐ x ∂μ, Y x = SmoothExp.g M (t (Z x)) (r x) ∧
      W x = Tilt.energy (power m q) (D (SmoothExp.g M (t (Z x)))) (r x)) :
    Var[Y; μ | G] ≤ᵐ[μ] μ[W | G] := by
  filter_upwards [hpost, freeze (μ := μ) hG hZ, inside hG he,
    Retain.condVar_eq_kernel hG hY, condExp_ae_eq_integral_condExpKernel hG hW]
      with x hx hz heq hv hw
  let g := SmoothExp.g M (t (Z x))
  have hy : Y =ᵐ[condExpKernel μ G x] g ∘ r := by
    filter_upwards [hz, heq] with y hzy hye
    exact hye.1.trans (by rw [hzy]; rfl)
  have hu : W =ᵐ[condExpKernel μ G x] Tilt.energy (power m q) (D g) ∘ r := by
    filter_upwards [hz, heq] with y hzy hye
    exact hye.2.trans (by rw [hzy]; rfl)
  have h := batch_variance hP hm q (s x) hM (ht (Z x)) (hb (Z x))
  rw [← hx, variance_map (SmoothExp.measurable_g M (ht (Z x))).aemeasurable hr.aemeasurable,
    integral_map hr.aemeasurable (measurable_energy _ _).aestronglyMeasurable] at h
  rw [hv, hw, variance_congr hy, integral_congr_ae hu]
  exact h

/-- Given radii and a prefix known at R, identify the mean and energy by the
product law of U and the conditional score identities for the actual test f. -/
private theorem projected_identities {I : Type} [Countable I] {Z : Ω → I → ℝ}
    {r : Ω → Radii k} {U : Ω → Point l} {f : Ω → ℝ} {T : Fin k → Ω → ℝ}
    {t : (I → ℝ) → Point l → ℝ}
    (hm : ∀ i, 0 < m i) (j : ℕ) (hM : ∀ i, 0 < M i)
    (hR : R ≤ mΩ) (hZ : Measurable[R] Z) (hr : Measurable[R] r)
    (hp : ∀ᵐ x ∂μ, ∀ i, 0 < r x i)
    (hU : Measurable U)
    (hk : ∀ᵐ x ∂μ, (condExpKernel μ R x).map U = SmoothExp.law l M (r x))
    (ht : ∀ z, Measurable (t z)) (hb : ∀ z u, |t z u| ≤ B)
    (hf : MemLp f 2 μ) (he : ∀ᵐ x ∂μ, f x = t (Z x) (U x))
    (hs : Retain.ScoreSpec μ R l f (fun i y => SmoothExp.score l M (r y) i (U y)) T) :
    ∀ᵐ x ∂μ, μ[f | R] x = SmoothExp.g M (t (Z x)) (r x) ∧
      Retain.energy m l j T x =
        Tilt.energy (power m (fun i => j * l i)) (D (SmoothExp.g M (t (Z x)))) (r x) := by
  have hcov := ae_all_iff.mpr fun i => (hs.derivative i).trans
    (Retain.condCov_eq_kernel hR hf (hs.squareIntegrable i))
  filter_upwards [hp, hk, inside hR he, freeze (μ := μ) hR hZ, freeze (μ := μ) hR hr,
    condExp_ae_eq_integral_condExpKernel hR (hf.integrable one_le_two), hcov]
    with x hpx hkx hex hzx hrx hmean hcx
  have htest : f =ᵐ[condExpKernel μ R x] t (Z x) ∘ U := by
    filter_upwards [hex, hzx] with y hy hzy
    exact hy.trans (by rw [hzy]; rfl)
  have hscore (i : Fin k) :
      (fun y => SmoothExp.score l M (r y) i (U y)) =ᵐ[condExpKernel μ R x]
        SmoothExp.score l M (r x) i ∘ U := by
    filter_upwards [hrx] with y hy
    rw [hy]
    rfl
  obtain ⟨hg, hd⟩ := batch_identities hU hkx hM hpx (ht (Z x)) (hb (Z x)) htest hscore
  refine ⟨hmean.trans hg, ?_⟩
  rw [power_eq_denom hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hcx i).trans (hd i)]

end Conditioning

variable {j : ℕ}

/-- Admissibility and positive dimensions bound the scaled permitted width
and hence its projection on any completed batch. -/
private theorem projected_bound (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) (n : ℕ) :
    ∃ B : ℝ, ∀ᵐ x ∂law P m, |(law P m)[scaled P i | completed P m n] x| ≤ B := by
  let _ := law_probability hP hm
  obtain ⟨C, hC⟩ := hP.upper i
  refine ⟨C / meanWidth P m i, ae_bdd_abs_condExp_of_ae_bdd_abs ?_⟩
  filter_upwards [(fst_preserving P m).quasiMeasurePreserving.ae (hP.ae_body m)] with x hx
  have hr : radius x.1 ∈ P := hx
  have h0 := (radius_nonneg x.1 i).trans (hP.le_width hr i)
  have hw : width P i (radius x.1) ≤ C := by simpa using hC _ (hP.width_mem hr i)
  unfold scaled permitted
  rw [abs_of_nonneg (div_nonneg h0 (hP.meanWidth_pos hm i).le)]
  exact div_le_div_of_nonneg_right hw (hP.meanWidth_pos hm i).le

/-- Conditional on the completed prefix and radii, the current vector has
the product law used to smooth the batch test. -/
theorem current_map (hP : Admissible P) (hm : ∀ i, 0 < m i) (hj : j < batches m) :
    letI := law_probability hP hm
    ∀ᵐ x ∂law P m,
      (condExpKernel (law P m) (completed P m j ⊔ radiiInfo m) x).map (batchValues P j) =
        SmoothExp.law (lengths m) (meanWidth P m) (radius x.1) := by
  let _ := law_probability hP hm
  filter_upwards [current_kernel hP hm hj] with x hx
  have he := hx.2.map_fun_eq_pi_map (fun u => (hx.1 u).aemeasurable)
  have hu (u : Batch m) := (hx.1 u).map_eq
  simp_rw [hu] at he
  exact he

/-- For admissible P and dimensions at least two, the posterior identification
at the start of a scheduled batch suffices for the projected variance bound. -/
theorem projectedBL_of_posterior (hP : Admissible P) (hm : ∀ i, 2 ≤ m i)
    (i : Fin k) (hj : j < batches m)
    (hpost : letI := law_probability (m := m) hP (fun a => lt_of_lt_of_le zero_lt_two (hm a))
             ∀ᵐ x ∂law P m,
               (condExpKernel (law P m) (completed P m j) x).map (fun y => radius y.1) =
                 Cutoff.law P (posteriorWeight m (fun a => j * size (m a))
                   (fun a => priorSum P a j 0 x / meanWidth P m a))) :
    ProjectedBL (m := m) hP (fun a => lt_of_lt_of_le zero_lt_two (hm a)) i j := by
  have hmPos : ∀ a, 0 < m a := fun a => lt_of_lt_of_le zero_lt_two (hm a)
  let _ := law_probability hP hmPos
  let _ : Nonempty (Fin k) := ⟨i⟩
  let μ := law P m
  let G := completed P m
  let f := μ[scaled P i | G (j + 1)]
  have hR := sup_le (G.le j) (radiiInfo_le m)
  have hZ : Measurable[G j] (Bayes.data P hj.le) :=
    Measurable.of_comap_le (Bayes.completed_eq_comap P hj.le).ge
  have hf : MemLp f 2 μ := (scaled_memLp hP hmPos i).condExp one_le_two
  have hfm : Measurable[completed P m (j + 1)] f := stronglyMeasurable_condExp.measurable
  rw [completed_succ P hj] at hfm
  obtain ⟨B, hb⟩ := projected_bound hP hmPos i (j + 1)
  obtain ⟨t, ht, hbt, he⟩ := factor_test (Bayes.completed_eq_comap P hj.le).le hfm hb
  have hk := current_kernel hP hmPos hj
  have hs := Retain.ScoreSpec.of_exponentials (l := lengths m)
    (r := rate P) (U := current P j) hR hf
    (fun a => (measurable_rate P a).mono le_sup_right le_rfl) (rates_pos hP hmPos)
    (measurable_current P hj) (hk.mono fun _ hx => hx.1) (hk.mono fun _ hx => hx.2)
  have hr : Measurable[radiiInfo m] (fun y : Experiment m => radius y.1) :=
    Measurable.of_comap_le le_rfl
  have hp : ∀ᵐ x ∂μ, ∀ a, 0 < radius x.1 a :=
    ae_all_iff.mpr fun a => (fst_preserving P m).quasiMeasurePreserving.ae
      (Independent.ae_radius_pos hP (hmPos a))
  have hU : Measurable (batchValues (m := m) P j) := Measurable.of_eval (measurable_current P hj)
  have hid := projected_identities hmPos j (hP.meanWidth_pos hmPos) hR
    (hZ.mono le_sup_left le_rfl) (hr.mono le_sup_right le_rfl) hp hU
    (current_map hP hmPos hj) ht hbt hf he hs
  exact conditional_variance hP hm (hP.meanWidth_pos hmPos) (G.le j) hZ
    (hr.mono (radiiInfo_le m) le_rfl) hpost ht hbt (hf.condExp one_le_two)
    (hs.energy_integrable hR hf hmPos j) hid

/-- For admissible P and dimensions at least two, every scheduled batch
satisfies projected BL for the conditional mean of the scaled width of block i. -/
theorem projectedBL (hP : Admissible P) (hm : ∀ i, 2 ≤ m i) (i : Fin k)
    (hj : j < batches m) :
    ProjectedBL (m := m) hP (fun a => lt_of_lt_of_le zero_lt_two (hm a)) i j :=
  projectedBL_of_posterior hP hm i hj
    (Bayes.posterior_completed hP (fun a => lt_of_lt_of_le zero_lt_two (hm a)) hj.le)

/-- With admissible P and dimensions at least two, the projected bounds hold
through every block's own observation count, as required for prefix retention. -/
theorem projectedBL_prefixes (hP : Admissible P) (hm : ∀ i, 2 ≤ m i) :
    ∀ i, ∀ j < count (m i),
      ProjectedBL (m := m) hP (fun a => lt_of_lt_of_le zero_lt_two (hm a)) i j := by
  intro i j hj
  have hi : count (m i) ≤ batches m :=
    Finset.le_sup (f := fun a => count (m a)) (Finset.mem_univ i)
  exact projectedBL hP hm i (hj.trans_le hi)

end BlockMax.Projected
