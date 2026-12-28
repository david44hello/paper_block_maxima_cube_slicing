-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Symbols
public import BlockMax.ConditionalCube
public import BlockMax.LogWidth
public import BlockMax.PairSlice

/-! # A single scalar midpoint
Version 1.00. Resample one block in each sample and average the two logarithmic tests.
-/

@[expose] public section
noncomputable section
namespace BlockMax.ScalarMean

open MeasureTheory ProbabilityTheory ConditionalCube
open scoped ENNReal

variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

local notation "μ" => uniform (body P m)

/-- The scalar coordinate of the midpoint of the two samples. -/
def mid (i : Fin k) (c : Fin (m i)) (p : Point m × Point m) : ℝ :=
  (2 : ℝ)⁻¹ * (p.1 ⟨i, c⟩ + p.2 ⟨i, c⟩)

private theorem measurable_sample (hP : Admissible P) (i : Fin k) (c : Fin (m i)) :
    Measurable fun p : Point m × Point m =>
      (permitted P i p.1, permitted P i p.2, mid i c p) := by
  have hw := Independent.measurable_permitted (m := m) hP i
  exact (hw.comp measurable_fst).prodMk ((hw.comp measurable_snd).prodMk (by unfold mid; fun_prop))

/-- Resample one block of each independent uniform point of an admissible body.
Swapping the first cube integral past the second sample keeps its width fixed. -/
private theorem lintegral_pair_cubes (hP : Admissible P) (hm : ∀ j, 0 < m j)
    (i : Fin k) (c : Fin (m i)) {g : ℝ × ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, g (permitted P i p.1, permitted P i p.2, mid i c p) ∂(μ).prod μ) =
      ∫⁻ x, ∫⁻ y, ∫⁻ q, g (permitted P i x, permitted P i y, (2 : ℝ)⁻¹ * (q.1 c + q.2 c))
        ∂(uniform (cube (m i) (permitted P i x))).prod (uniform (cube (m i) (permitted P i y)))
        ∂μ ∂μ := by
  let _ := hP.uniform_probability hm
  have hν (b : ℝ) : SFinite (uniform (cube (m i) b)) := by unfold uniform; infer_instance
  have hw := Independent.measurable_permitted (m := m) hP i
  have hF : Measurable (fun p : Point m × Point m =>
      g (permitted P i p.1, permitted P i p.2, mid i c p)) := hg.comp (measurable_sample hP i c)
  rw [lintegral_prod _ hF.aemeasurable, lintegral_cube hP i hF.lintegral_prod_right']
  refine lintegral_congr fun x => ?_
  simp only [mid, permitted_assemble_rest, assemble_same]
  have hG : Measurable (fun p : Block m i × Point m =>
      g (permitted P i x, permitted P i p.2, (2 : ℝ)⁻¹ * (p.1 c + p.2 ⟨i, c⟩))) :=
    hg.comp (measurable_const.prodMk ((hw.comp measurable_snd).prodMk (by fun_prop)))
  rw [lintegral_lintegral_swap (f := fun (u : Block m i) (y : Point m) =>
      g (permitted P i x, permitted P i y, (2 : ℝ)⁻¹ * (u c + y ⟨i, c⟩))) hG.aemeasurable,
    lintegral_cube hP i hG.lintegral_prod_left']
  refine lintegral_congr fun y => ?_
  simp only [permitted_assemble_rest, assemble_same]
  have hQ : Measurable (fun q : Block m i × Block m i =>
      g (permitted P i x, permitted P i y, (2 : ℝ)⁻¹ * (q.1 c + q.2 c))) := by fun_prop
  exact (lintegral_prod_symm _ hQ.aemeasurable).symm

private theorem measurable_length :
    Measurable fun z : ℝ × ℝ × ℝ => Scalar.ℓ z.1 z.2.1 z.2.2 := by
  unfold Scalar.ℓ Scalar.R Scalar.H
  fun_prop

private theorem measurable_density :
    Measurable fun z : ℝ × ℝ × ℝ => Scalar.f z.1 z.2.1 z.2.2 :=
  measurable_length.div (measurable_fst.mul (measurable_fst.comp measurable_snd))

/-- For admissible `P` with positive block sizes, a nonnegative measurable test of
the widths and one midpoint coordinate averages against the scalar trapezoid. -/
theorem lintegral_midpoint (hP : Admissible P) (hm : ∀ j, 0 < m j)
    (i : Fin k) (c : Fin (m i)) {g : ℝ × ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, g (permitted P i p.1, permitted P i p.2, mid i c p) ∂(μ).prod μ) =
      ∫⁻ p, ∫⁻ u, ENNReal.ofReal (Scalar.f (permitted P i p.1) (permitted P i p.2) u) *
        g (permitted P i p.1, permitted P i p.2, u) ∂volume ∂(μ).prod μ := by
  let _ := hP.uniform_probability hm
  have hw := Independent.measurable_permitted (m := m) hP i
  have harg : Measurable (fun z : (Point m × Point m) × ℝ =>
      (permitted P i z.1.1, permitted P i z.1.2, z.2)) :=
    (hw.comp (measurable_fst.comp measurable_fst)).prodMk
      ((hw.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hQ : Measurable (fun z : (Point m × Point m) × ℝ =>
      ENNReal.ofReal (Scalar.f (permitted P i z.1.1) (permitted P i z.1.2) z.2) *
        g (permitted P i z.1.1, permitted P i z.1.2, z.2)) :=
    (measurable_density.comp harg).ennreal_ofReal.mul (hg.comp harg)
  rw [lintegral_pair_cubes hP hm i c hg, lintegral_prod _ hQ.lintegral_prod_right'.aemeasurable]
  have hp := Independent.ae_permitted_pos hP (hm i)
  refine lintegral_congr_ae ?_
  filter_upwards [hp] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [hp] with y hy
  have ht : Measurable (fun u : ℝ => g (permitted P i x, permitted P i y, u)) := by fun_prop
  simpa only [cube, div_eq_inv_mul] using PairSlice.lintegral_midpoint_coord
    (a := fun _ : Fin (m i) => permitted P i x) (b := fun _ => permitted P i y)
    (fun _ => hx) (fun _ => hy) c ht

private theorem widths_pos (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k) :
    ∀ᵐ p ∂(μ).prod μ, 0 < permitted P i p.1 ∧ 0 < permitted P i p.2 := by
  have hp := Independent.ae_permitted_pos hP (hm i)
  exact (Measure.quasiMeasurePreserving_fst.ae hp).and
    (Measure.quasiMeasurePreserving_snd.ae hp)

/-- For positive widths, subtract an integrable scalar test from an upper bound
to obtain a nonnegative test with explicitly known integral. -/
private theorem shift_test {b b' C : ℝ} (hb : 0 < b) (hb' : 0 < b') {g : ℝ → ℝ}
    (hi : Integrable (fun u => Scalar.f b b' u * g u)) (hle : ∀ u, g u ≤ C) :
    0 ≤ C - (∫ u, Scalar.f b b' u * g u) ∧
    (∫⁻ u, ENNReal.ofReal (Scalar.f b b' u) * ENNReal.ofReal (C - g u)) =
      ENNReal.ofReal (C - (∫ u, Scalar.f b b' u * g u)) := by
  have hf := (Scalar.integrable_trapezoid hb hb').1.mul_const C
  have hn : 0 ≤ᵐ[volume] (fun u => Scalar.f b b' u * C - Scalar.f b b' u * g u) :=
    ae_of_all _ fun u => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hle u) (Scalar.f_nonneg hb hb' u))
  have he : (∫ u, Scalar.f b b' u * C - Scalar.f b b' u * g u) =
      C - (∫ u, Scalar.f b b' u * g u) := by
    rw [integral_sub hf hi, integral_mul_const, (Scalar.trapezoid hb hb').1, one_mul]
  rw [← he]
  refine ⟨integral_nonneg_of_ae hn, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal
    (f := fun u => Scalar.f b b' u * C - Scalar.f b b' u * g u) (hf.sub hi) hn]
  refine lintegral_congr fun u => ?_
  simp only [← mul_sub, ENNReal.ofReal_mul (Scalar.f_nonneg hb hb' u)]

/-- For admissible `P` and positive block sizes, lift an upper-bounded signed
test whose trapezoid means are integrable. The shift controls both logarithms. -/
private theorem signed_midpoint (hP : Admissible P) (hm : ∀ j, 0 < m j)
    (i : Fin k) (c : Fin (m i)) {g : ℝ × ℝ × ℝ → ℝ} (hg : Measurable g)
    (hi : ∀ {b b' : ℝ}, 0 < b → 0 < b' → Integrable (fun u => Scalar.f b b' u * g (b, b', u)))
    (hle : ∀ {b b' : ℝ}, 0 < b → 0 < b' → ∀ u, g (b, b', u) ≤ 2 * |Real.log b|)
    (ha : Integrable (fun p => ∫ u, Scalar.f (permitted P i p.1) (permitted P i p.2) u *
      g (permitted P i p.1, permitted P i p.2, u)) ((μ).prod μ)) :
    Integrable (fun p => g (permitted P i p.1, permitted P i p.2, mid i c p)) ((μ).prod μ) ∧
    (∫ p, g (permitted P i p.1, permitted P i p.2, mid i c p) ∂(μ).prod μ) =
      ∫ p, ∫ u, Scalar.f (permitted P i p.1) (permitted P i p.2) u *
        g (permitted P i p.1, permitted P i p.2, u) ∂volume ∂(μ).prod μ := by
  let _ := hP.uniform_probability hm
  let X := fun p : Point m × Point m => g (permitted P i p.1, permitted P i p.2, mid i c p)
  let A := fun p : Point m × Point m => ∫ u, Scalar.f (permitted P i p.1) (permitted P i p.2) u *
    g (permitted P i p.1, permitted P i p.2, u)
  let W := fun p : Point m × Point m => 2 * |Real.log (permitted P i p.1)|
  change Integrable A ((μ).prod μ) at ha
  have hw : Integrable W ((μ).prod μ) :=
    ((LogWidth.integrable_log_permitted hP hm i).abs.comp_fst μ).const_mul 2
  have hx : Measurable X := hg.comp (measurable_sample hP i c)
  have hp := widths_pos hP hm i
  have hn : 0 ≤ᵐ[(μ).prod μ] W - X := by
    filter_upwards [hp] with p h
    exact sub_nonneg.mpr (hle h.1 h.2 _)
  have hn' : 0 ≤ᵐ[(μ).prod μ] W - A := by
    filter_upwards [hp] with p h
    exact (shift_test h.1 h.2 (hi h.1 h.2) (hle h.1 h.2)).1
  let G := fun z : ℝ × ℝ × ℝ => ENNReal.ofReal (2 * |Real.log z.1| - g z)
  have hG : Measurable G := by unfold G; fun_prop
  have he : (∫⁻ p, ENNReal.ofReal ((W - X) p) ∂(μ).prod μ) =
      ENNReal.ofReal (∫ p, (W - A) p ∂(μ).prod μ) := by
    refine (lintegral_midpoint hP hm i c hG).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hw.sub ha) hn']
    refine lintegral_congr_ae ?_
    filter_upwards [hp] with p h
    exact (shift_test h.1 h.2 (hi h.1 h.2) (hle h.1 h.2)).2
  have hd : Integrable (W - X) ((μ).prod μ) := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (hw.aestronglyMeasurable.sub hx.aestronglyMeasurable) hn).mp
    rw [he]
    exact ENNReal.ofReal_ne_top
  have hX : Integrable X ((μ).prod μ) := by simpa using hw.sub hd
  rw [← ofReal_integral_eq_lintegral_ofReal hd hn,
    ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hn) (integral_nonneg_of_ae hn')] at he
  simp only [Pi.sub_apply] at he
  rw [integral_sub hw hX, integral_sub hw ha] at he
  exact ⟨hX, sub_right_inj.mp he⟩

/-- At positive widths both logarithms have an integrable upper bound in the
first log width, including the two ends where the trapezoid vanishes. -/
private theorem log_bounds {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b') (u : ℝ) :
    Real.log (Scalar.ℓ b b' u ^ 2) ≤ 2 * |Real.log b| ∧
    Real.log (Scalar.f b b' u) ≤ 2 * |Real.log b| := by
  have h : Scalar.ℓ b b' u ≤ min b b' := by
    change max (Scalar.R b b' - max |u| |Scalar.H b b'|) 0 ≤ _
    exact max_le ((sub_le_sub_left (le_max_right _ _) _).trans_eq (Scalar.R_sub_abs_H b b'))
      (le_min hb.le hb'.le)
  rcases (show 0 ≤ Scalar.ℓ b b' u from posPart_nonneg _).eq_or_lt with hz | hp
  · have h0 : 0 ≤ 2 * |Real.log b| := by positivity
    simp [Scalar.f, ← hz, h0]
  constructor
  · rw [Real.log_pow]
    push_cast
    exact mul_le_mul_of_nonneg_left
      ((Real.log_le_log hp (h.trans (min_le_left _ _))).trans (le_abs_self _)) (by norm_num)
  · rw [Scalar.f, Real.log_div hp.ne' (mul_pos hb hb').ne', Real.log_mul hb.ne' hb'.ne']
    linarith only [Real.log_le_log hp (h.trans (min_le_right _ _)),
      neg_le_abs (Real.log b), abs_nonneg (Real.log b)]

/-- Admissibility and positive block sizes give finite mean correction even
without normalization of the widths. -/
private theorem integrable_correction (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k) :
    Integrable (fun p => Scalar.phi (Scalar.q (permitted P i p.1) (permitted P i p.2)))
      ((μ).prod μ) := by
  let _ := hP.uniform_probability hm
  have hphi : Integrable (fun x => Scalar.phi (permitted P i x ^ 2)) μ := by
    unfold Scalar.phi
    simp_rw [Real.log_pow]
    exact ((hP.permitted_memLp hm i).integrable_sq.sub (integrable_const 1)).sub
      ((LogWidth.integrable_log_permitted hP hm i).const_mul _)
  have hw := Independent.measurable_permitted (m := m) hP i
  refine (((hphi.comp_fst μ).add (hphi.comp_snd μ)).const_mul 2).mono' ?_ ?_
  · unfold Scalar.phi Scalar.q
    fun_prop
  · filter_upwards [widths_pos hP hm i] with p hp
    obtain ⟨hn, hle⟩ := Scalar.phi_q_bounds hp.1 hp.2
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact hle

/-- For admissible `P` with positive block sizes, average the fixed-width
formulas using the identical marginal laws of the two samples. -/
private theorem trapezoid_means (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k) :
    let E := fun p : Point m × Point m =>
      Scalar.h (Scalar.f (permitted P i p.1) (permitted P i p.2))
    let L := fun p : Point m × Point m =>
      ∫ u, Scalar.f (permitted P i p.1) (permitted P i p.2) u *
        Real.log (Scalar.ℓ (permitted P i p.1) (permitted P i p.2) u ^ 2)
    (Integrable L ((μ).prod μ) ∧ (∫ p, L p ∂(μ).prod μ) = Symbols.avgLogLength P m i) ∧
    (Integrable E ((μ).prod μ) ∧ (∫ p, E p ∂(μ).prod μ) = Symbols.avgEntropy P m i) := by
  intro E L
  let _ := hP.uniform_probability hm
  have hid : IdentDistrib Prod.fst Prod.snd ((μ).prod μ) ((μ).prod μ) :=
    ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, by
      rw [Measure.map_fst_prod, Measure.map_snd_prod]⟩
  have hw := Independent.measurable_permitted (m := m) hP i
  have hp := (widths_pos hP hm i).mono fun _ h => h.1
  obtain ⟨he, hl, ha, hb⟩ := Scalar.averaged_trapezoid (hid.comp hw) hp
    ((LogWidth.integrable_log_permitted hP hm i).comp_fst μ) (integrable_correction hP hm i)
  have heq : (∫ p, Real.log (permitted P i p.1) ∂(μ).prod μ) = logMean P m i := by
    rw [integral_fun_fst (fun x => Real.log (permitted P i x))]
    simp [logMean]
  simp only [Function.comp_apply, heq] at ha hb
  change 2 * (∫ p, E p ∂(μ).prod μ) - 1 =
    2 * logMean P m i + Symbols.correction P m i at ha
  change (∫ p, L p ∂(μ).prod μ) + 1 =
    2 * logMean P m i - Symbols.correction P m i at hb
  refine ⟨⟨hl, ?_⟩, ⟨he, ?_⟩⟩
  · unfold Symbols.avgLogLength
    linarith only [hb]
  · unfold Symbols.avgEntropy
    linarith only [ha]

/-- For admissible `P` and positive block sizes, the log squared half-length
at one midpoint of two independent uniform samples has mean `Symbols.avgLogLength`. -/
theorem logLength_mean (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k) (c : Fin (m i)) :
    Integrable (fun p => Real.log
      (Scalar.ℓ (permitted P i p.1) (permitted P i p.2) (mid i c p) ^ 2)) ((μ).prod μ) ∧
    (∫ p, Real.log (Scalar.ℓ (permitted P i p.1) (permitted P i p.2) (mid i c p) ^ 2)
      ∂(μ).prod μ) = Symbols.avgLogLength P m i := by
  obtain ⟨hi, he⟩ := (trapezoid_means hP hm i).1
  obtain ⟨hx, hx'⟩ := signed_midpoint hP hm i c (measurable_length.pow_const 2).log
    (fun hb hb' => (Scalar.integrable_trapezoid hb hb').2.2)
    (fun hb hb' u => (log_bounds hb hb' u).1) hi
  exact ⟨hx, hx'.trans he⟩

/-- For admissible `P` and positive block sizes, the log trapezoid density
at one midpoint of two independent uniform samples has mean minus the average entropy. -/
theorem logDensity_mean (hP : Admissible P) (hm : ∀ j, 0 < m j) (i : Fin k) (c : Fin (m i)) :
    Integrable (fun p => Real.log
      (Scalar.f (permitted P i p.1) (permitted P i p.2) (mid i c p))) ((μ).prod μ) ∧
    (∫ p, Real.log (Scalar.f (permitted P i p.1) (permitted P i p.2) (mid i c p))
      ∂(μ).prod μ) = -Symbols.avgEntropy P m i := by
  obtain ⟨hi, he⟩ := (trapezoid_means hP hm i).2
  obtain ⟨hx, hx'⟩ := signed_midpoint hP hm i c measurable_density.log
    (fun hb hb' => (Scalar.integrable_trapezoid hb hb').2.1)
    (fun hb hb' u => (log_bounds hb hb' u).2)
    (hi.neg.congr (ae_of_all _ fun _ => neg_neg _))
  refine ⟨hx, hx'.trans ?_⟩
  unfold Scalar.h at he
  rw [integral_neg] at he
  exact neg_eq_iff_eq_neg.mp he

end BlockMax.ScalarMean
