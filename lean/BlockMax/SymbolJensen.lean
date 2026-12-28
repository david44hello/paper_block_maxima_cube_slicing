-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Symbols
public import BlockMax.StrongGap

@[expose] public section
noncomputable section
open MeasureTheory

namespace BlockMax.SymbolJensen

/-- The remainder after subtracting the tangent to `xlog` at a positive `y`. -/
def divergence (x y : ℝ) : ℝ :=
  Symbols.xlog x - x * Real.log y - (x - y)

private theorem sq_le_divergence {x y M : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxM : x ≤ M) (hyM : y ≤ M) :
    (x - y) ^ 2 / (2 * M) ≤ divergence x y := by
  have h := StrongGap.log_gap hx hy hxM hyM
  rw [Real.log_div hx.ne' hy.ne', mul_sub] at h
  unfold divergence Symbols.xlog
  linarith only [h]

/-- For positive arguments the tangent remainder is nonnegative. -/
theorem divergence_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ divergence x y := by
  have h := sq_le_divergence hx hy (le_max_left x y) (le_max_right x y)
  exact le_trans (by positivity) h

/-- For `0 < x ≤ M`, clipping the positive prediction `y` gives curvature `1 / M`. -/
theorem clipped_log_gap {x y M : ℝ} (hx : 0 < x) (hy : 0 < y) (hxM : x ≤ M) :
    (x - min M y) ^ 2 / (2 * M) ≤ divergence x y := by
  rcases le_total y M with hyM | hMy
  · rw [min_eq_right hyM]
    exact sq_le_divergence hx hy hxM hyM
  rw [min_eq_left hMy]
  have hM := hx.trans_le hxM
  refine (sq_le_divergence hx hM hxM le_rfl).trans ?_
  have hd := divergence_nonneg hM hy
  have hprod := mul_nonneg (sub_nonneg.mpr hxM) (sub_nonneg.mpr (Real.log_le_log hM hMy))
  unfold divergence Symbols.xlog at hd ⊢
  linarith only [hd, hprod]

variable {Ω : Type*} {F : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {p : Ω → ℝ} {ε M : ℝ} {N : Set Ω}

private theorem integrable_mul_log {f g : Ω → ℝ} (hf : Integrable f μ)
    (hg : Measurable g) (hε : 0 < ε) (hgI : ∀ᵐ ω ∂μ, ε ≤ g ω ∧ g ω ≤ 1) :
    Integrable (fun ω => f ω * Real.log (g ω)) μ := by
  refine hf.mul_bdd hg.log.aestronglyMeasurable (c := -Real.log ε) ?_
  filter_upwards [hgI] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (hε.le.trans hω.1) hω.2)]
  exact neg_le_neg (Real.log_le_log hε hω.1)

section Finite
variable [IsFiniteMeasure μ]

private theorem integrable_prob (hp : Measurable p) (hε : 0 < ε)
    (hpI : ∀ᵐ ω ∂μ, ε ≤ p ω ∧ p ω ≤ 1) : Integrable p μ := by
  refine Integrable.of_bound hp.aestronglyMeasurable 1 ?_
  filter_upwards [hpI] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (hε.le.trans hω.1)]
  exact hω.2

private theorem condExp_bounds (hF : F ≤ mΩ) (hp : Integrable p μ)
    (hpI : ∀ᵐ ω ∂μ, ε ≤ p ω ∧ p ω ≤ 1) :
    ∀ᵐ ω ∂μ, ε ≤ μ[p | F] ω ∧ μ[p | F] ω ≤ 1 := by
  have hlo := condExp_mono (m := F) (integrable_const ε) hp (hpI.mono fun _ h => h.1)
  have hhi := condExp_mono (m := F) hp (integrable_const (1 : ℝ)) (hpI.mono fun _ h => h.2)
  rw [condExp_const hF] at hlo hhi
  exact hlo.and hhi

/-- For measurable `p` in `[ε, 1]` almost everywhere, the conditional tangent
remainder is integrable and its integral equals the Jensen gap for `F`. -/
theorem integral_divergence (hF : F ≤ mΩ) (hp : Measurable p) (hε : 0 < ε)
    (hpI : ∀ᵐ ω ∂μ, ε ≤ p ω ∧ p ω ≤ 1) :
    Integrable (fun ω => divergence (p ω) (μ[p | F] ω)) μ ∧
    (∫ ω, divergence (p ω) (μ[p | F] ω) ∂μ) =
      ∫ ω, Symbols.xlog (p ω) - Symbols.xlog (μ[p | F] ω) ∂μ := by
  let q := μ[p | F]
  have hpi := integrable_prob hp hε hpI
  have hqi : Integrable q μ := integrable_condExp
  have hq : Measurable[F] q := stronglyMeasurable_condExp.measurable
  have hqI := condExp_bounds hF hpi hpI
  have hpp := integrable_mul_log hpi hp hε hpI
  have hpq := integrable_mul_log hpi (hq.mono hF le_rfl) hε hqI
  have hqq := integrable_mul_log hqi (hq.mono hF le_rfl) hε hqI
  have hpull : (∫ ω, p ω * Real.log (q ω) ∂μ) = ∫ ω, q ω * Real.log (q ω) ∂μ := by
    have h := condExp_mul_of_stronglyMeasurable_right hq.log.stronglyMeasurable hpq hpi
    exact (integral_condExp hF).symm.trans (integral_congr_ae h)
  refine ⟨(hpp.sub hpq).sub (hpi.sub hqi), ?_⟩
  unfold divergence Symbols.xlog
  rw [integral_sub (hpp.sub' hpq) (hpi.sub' hqi), integral_sub hpp hpq,
    integral_sub hpi hqi, integral_sub hpp hqq, hpull, integral_condExp hF, sub_self, sub_zero]

private theorem integrable_sq_error {T : Ω → ℝ} (hp : Measurable p) (hT : Measurable T)
    (hp0 : ∀ᵐ ω ∂μ, 0 ≤ p ω) (hpM : ∀ᵐ ω ∂μ.restrict N, p ω ≤ M)
    (hTM : ∀ ω, 0 ≤ T ω ∧ T ω ≤ M) :
    IntegrableOn (fun ω => (p ω - T ω) ^ 2) N μ := by
  refine Integrable.of_bound ((hp.sub hT).pow_const 2).aestronglyMeasurable (M ^ 2) ?_
  filter_upwards [ae_restrict_of_ae hp0, hpM] with ω hlo hhi
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (by linarith [(hTM ω).2]) (by linarith [(hTM ω).1])

/-- For positive `ε` and `M`, assume `ε ≤ p ≤ 1` almost everywhere and `p ≤ M`
on `N`. The Jensen gap controls the squared error on `N` of a past predictor
bounded by `M` everywhere. The event need not belong to the past σ-algebra `F`. -/
theorem exists_event_predictor (hF : F ≤ mΩ) (hp : Measurable p) (hε : 0 < ε)
    (hpI : ∀ᵐ ω ∂μ, ε ≤ p ω ∧ p ω ≤ 1) (hM : 0 < M)
    (hpM : ∀ᵐ ω ∂μ.restrict N, p ω ≤ M) :
    ∃ T : Ω → ℝ, Measurable[F] T ∧ (∀ ω, 0 ≤ T ω ∧ T ω ≤ M) ∧
      (∫ ω in N, (p ω - T ω) ^ 2 ∂μ) / (2 * M) ≤
        ∫ ω, Symbols.xlog (p ω) - Symbols.xlog (μ[p | F] ω) ∂μ := by
  let q := μ[p | F]
  let T := fun ω => min M (max 0 (min 1 (q ω)))
  have hq : Measurable[F] q := stronglyMeasurable_condExp.measurable
  have hT : Measurable[F] T :=
    measurable_const.min (measurable_const.max (measurable_const.min hq))
  have hTM (ω : Ω) : 0 ≤ T ω ∧ T ω ≤ M :=
    ⟨le_min hM.le (le_max_left _ _), min_le_left _ _⟩
  refine ⟨T, hT, hTM, ?_⟩
  have hqI := condExp_bounds hF (integrable_prob hp hε hpI) hpI
  obtain ⟨hi, heq⟩ := integral_divergence hF hp hε hpI
  have hd : 0 ≤ᵐ[μ] fun ω => divergence (p ω) (q ω) := by
    filter_upwards [hpI, hqI] with ω hpω hqω
    exact divergence_nonneg (hε.trans_le hpω.1) (hε.trans_le hqω.1)
  have hs := integrable_sq_error hp (hT.mono hF le_rfl)
    (hpI.mono fun _ h => hε.le.trans h.1) hpM hTM
  rw [← heq, ← integral_div]
  refine le_trans ?_ (setIntegral_le_integral (s := N) hi hd)
  refine integral_mono_ae (hs.div_const (2 * M)) hi.integrableOn ?_
  filter_upwards [ae_restrict_of_ae hpI, ae_restrict_of_ae hqI, hpM] with ω hpω hqω hMω
  have hqpos := hε.trans_le hqω.1
  change (p ω - min M (max 0 (min 1 (μ[p | F] ω)))) ^ 2 / (2 * M) ≤ _
  rw [min_eq_right hqω.2, max_eq_right hqpos.le]
  exact clipped_log_gap (hε.trans_le hpω.1) hqpos hMω

end Finite

variable {X err U : Ω → ℝ} {a b C : ℝ}

/-- Undo the affine map with intercept `a` and slope `b`, then clip to `[-C, C]`. -/
def affinePredictor (a b C : ℝ) (U : Ω → ℝ) (ω : Ω) : ℝ :=
  min C (max (-C) ((U ω - a) / b))

private theorem sq_clip_le {x : ℝ} (hx : |x| ≤ C) (t : ℝ) :
    (x - min C (max (-C) t)) ^ 2 ≤ (x - t) ^ 2 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  rcases le_total t (-C) with ht | ht
  · rw [max_eq_left ht, min_eq_right (hlo.trans hhi)]
    exact (sq_le_sq₀ (sub_nonneg.mpr hlo) (sub_nonneg.mpr (ht.trans hlo))).2
      (sub_le_sub_left ht x)
  rw [max_eq_right ht]
  rcases le_total t C with h | h
  · rw [min_eq_right h]
  rw [min_eq_left h, sub_sq_comm x C, sub_sq_comm x t]
  exact (sq_le_sq₀ (sub_nonneg.mpr hhi) (sub_nonneg.mpr (hhi.trans h))).2
    (sub_le_sub h le_rfl)

private theorem affine_sq_le {x y u e : ℝ} (hb : 0 < b)
    (hx : |x| ≤ C) (hy : y = a + b * x + e) :
    b ^ 2 / 2 * (x - min C (max (-C) ((u - a) / b))) ^ 2 ≤ (y - u) ^ 2 + e ^ 2 := by
  have hmul : b * (x - (u - a) / b) = y - u - e := by
    rw [mul_sub, mul_div_cancel₀ _ hb.ne', hy]
    ring
  calc
    _ ≤ b ^ 2 / 2 * (x - (u - a) / b) ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_clip_le hx _) (by positivity)
    _ = (b * (x - (u - a) / b)) ^ 2 / 2 := by ring
    _ ≤ _ := by
      rw [hmul]
      nlinarith only [sq_nonneg (y - u + e)]

/-- Any past predictor `U` with square-integrable residual on `N` gives a bounded
past predictor of `X` when `p = a + b X + err`, `b > 0` and `|X| ≤ C` there. -/
theorem affine_predictor_cost (hU : Measurable[F] U)
    (hcost : IntegrableOn (fun ω => (p ω - U ω) ^ 2) N μ)
    (hb : 0 < b) (hC : 0 ≤ C) (hX : ∀ᵐ ω ∂μ.restrict N, |X ω| ≤ C)
    (hexp : ∀ᵐ ω ∂μ.restrict N, p ω = a + b * X ω + err ω)
    (herr : IntegrableOn (fun ω => err ω ^ 2) N μ) :
    Measurable[F] (affinePredictor a b C U) ∧
    (∀ ω, |affinePredictor a b C U ω| ≤ C) ∧
    b ^ 2 / 2 * (∫ ω in N, (X ω - affinePredictor a b C U ω) ^ 2 ∂μ) -
        (∫ ω in N, err ω ^ 2 ∂μ) ≤ ∫ ω in N, (p ω - U ω) ^ 2 ∂μ := by
  refine ⟨measurable_const.min (measurable_const.max ((hU.sub measurable_const).div_const b)),
    fun ω => abs_le.mpr ⟨le_min (neg_le_self hC) (le_max_left _ _), min_le_left _ _⟩, ?_⟩
  rw [sub_le_iff_le_add, ← integral_add hcost herr, ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hcost.add herr) ?_
  · exact ae_of_all _ fun ω => mul_nonneg (by positivity) (sq_nonneg _)
  filter_upwards [hX, hexp] with ω hx hy
  exact affine_sq_le hb hx hy

variable [IsFiniteMeasure μ]

/-- For probabilities in `[ε, 1]` with `p ≤ M` on `N`, an affine expansion on
`N` with positive slope and square-integrable error yields a past predictor
of `X` bounded everywhere by its event bound `C`. -/
theorem exists_affine_predictor (hF : F ≤ mΩ) (hp : Measurable p) (hε : 0 < ε)
    (hpI : ∀ᵐ ω ∂μ, ε ≤ p ω ∧ p ω ≤ 1) (hM : 0 < M)
    (hpM : ∀ᵐ ω ∂μ.restrict N, p ω ≤ M)
    (hb : 0 < b) (hC : 0 ≤ C) (hX : ∀ᵐ ω ∂μ.restrict N, |X ω| ≤ C)
    (hexp : ∀ᵐ ω ∂μ.restrict N, p ω = a + b * X ω + err ω)
    (herr : IntegrableOn (fun ω => err ω ^ 2) N μ) :
    ∃ T' : Ω → ℝ, Measurable[F] T' ∧ (∀ ω, |T' ω| ≤ C) ∧
      b ^ 2 / 2 * (∫ ω in N, (X ω - T' ω) ^ 2 ∂μ) - (∫ ω in N, err ω ^ 2 ∂μ) ≤
        2 * M * (∫ ω, Symbols.xlog (p ω) - Symbols.xlog (μ[p | F] ω) ∂μ) := by
  obtain ⟨T, hT, hTM, hgain⟩ := exists_event_predictor hF hp hε hpI hM hpM
  have hs := integrable_sq_error hp (hT.mono hF le_rfl)
    (hpI.mono fun _ h => hε.le.trans h.1) hpM hTM
  obtain ⟨hm, hbound, hcost⟩ := affine_predictor_cost hT hs hb hC hX hexp herr
  refine ⟨affinePredictor a b C T, hm, hbound, hcost.trans ?_⟩
  rw [mul_comm (2 * M)]
  exact (div_le_iff₀ (by positivity)).mp hgain

/-- If every past predictor bounded by `C` has event loss at least `L`, the
affine expansion gives a Jensen gain of at least `b² L / 2` minus the error
cost, after multiplying the gain by `2 M`. -/
theorem affine_gain_of_prediction_lower_bound {L : ℝ}
    (hF : F ≤ mΩ) (hp : Measurable p) (hε : 0 < ε)
    (hpI : ∀ᵐ ω ∂μ, ε ≤ p ω ∧ p ω ≤ 1) (hM : 0 < M)
    (hpM : ∀ᵐ ω ∂μ.restrict N, p ω ≤ M)
    (hb : 0 < b) (hC : 0 ≤ C) (hX : ∀ᵐ ω ∂μ.restrict N, |X ω| ≤ C)
    (hexp : ∀ᵐ ω ∂μ.restrict N, p ω = a + b * X ω + err ω)
    (herr : IntegrableOn (fun ω => err ω ^ 2) N μ)
    (hloss : ∀ V : Ω → ℝ, Measurable[F] V → (∀ ω, |V ω| ≤ C) →
      L ≤ ∫ ω in N, (X ω - V ω) ^ 2 ∂μ) :
    b ^ 2 / 2 * L - (∫ ω in N, err ω ^ 2 ∂μ) ≤
      2 * M * (∫ ω, Symbols.xlog (p ω) - Symbols.xlog (μ[p | F] ω) ∂μ) := by
  obtain ⟨V, hV, hVC, hgain⟩ :=
    exists_affine_predictor hF hp hε hpI hM hpM hb hC hX hexp herr
  exact (sub_le_sub (mul_le_mul_of_nonneg_left (hloss V hV hVC) (by positivity)) le_rfl).trans
    hgain

end BlockMax.SymbolJensen
