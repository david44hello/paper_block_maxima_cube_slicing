-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Projection
public import BlockMax.Leverage

/-!
# Lower-tail translation for one block

Version 1.00. Two interval masses for the actual radius give a secant of the
log density. Its slope controls translations to the left of both intervals.
-/

@[expose] public section
noncomputable section
namespace BlockMax.CommonRatio

open MeasureTheory ProbabilityTheory Set Projection

/-- Multiplicative log-concavity gives concavity of the logarithm on the positive set. -/
private theorem concave_log {f : ℝ → ℝ} (hf : Survival.LogConcave f) :
    ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x)) := by
  constructor
  · intro x hx y hy a b ha hb hab
    exact (mul_pos (Real.rpow_pos_of_pos hx a) (Real.rpow_pos_of_pos hy b)).trans_le
      (hf x y ha hb hab)
  · intro x hx y hy a b ha hb hab
    have hx' := Real.rpow_pos_of_pos (show 0 < f x from hx) a
    have hy' := Real.rpow_pos_of_pos (show 0 < f y from hy) b
    have h := Real.log_le_log (mul_pos hx' hy') (hf x y ha hb hab)
    rw [Real.log_mul hx'.ne' hy'.ne', Real.log_rpow hx, Real.log_rpow hy] at h
    exact h

/-- A threefold rise in at most twelve scale units controls every earlier secant. -/
private theorem secant_shift {f : ℝ → ℝ} (hf : Survival.LogConcave f) (hn : ∀ t, 0 ≤ f t)
    {x y u v σ A : ℝ} (hs : 0 < σ) (hxy : x < y) (hyu : y < u) (huv : u < v)
    (hlen : v - u ≤ 12 * σ) (hstep : y - x = A * σ / 2)
    (hv : 0 < f v) (hrise : 3 * f u ≤ f v) :
    f x ≤ Real.exp (-(1 / 24) * A) * f y := by
  by_cases hx : 0 < f x
  case neg => exact (not_lt.mp hx).trans (mul_nonneg (Real.exp_pos _).le (hn _))
  have hc := concave_log hf
  have hpos : Icc x v ⊆ {t | 0 < f t} := hc.1.ordConnected.out hx hv
  have hy : 0 < f y := hpos ⟨hxy.le, (hyu.trans huv).le⟩
  have hu : 0 < f u := hpos ⟨(hxy.trans hyu).le, huv.le⟩
  have hlog : 1 ≤ Real.log (f v) - Real.log (f u) := by
    rw [le_sub_iff_add_le, ← Real.exp_le_exp, Real.exp_add, Real.exp_log hu, Real.exp_log hv]
    exact (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hu.le).trans hrise
  have hsec : 1 / (12 * σ) ≤ (Real.log (f y) - Real.log (f x)) / (y - x) :=
    calc
      _ ≤ (Real.log (f v) - Real.log (f u)) / (v - u) :=
        div_le_div₀ (zero_le_one.trans hlog) hlog (sub_pos.mpr huv) hlen
      _ ≤ (Real.log (f u) - Real.log (f y)) / (u - y) :=
        hc.slope_anti_adjacent hy hv hyu huv
      _ ≤ _ := hc.slope_anti_adjacent hx hu hxy hyu
  have h := (le_div_iff₀ (sub_pos.mpr hxy)).mp hsec
  rw [hstep, show 1 / (12 * σ) * (A * σ / 2) = A / 24 by field_simp; ring] at h
  calc
    _ = Real.exp (Real.log (f x)) := (Real.exp_log hx).symm
    _ ≤ Real.exp (-(1 / 24) * A + Real.log (f y)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log hy]

/-- Chebyshev for a positive upper bound on the standard deviation. -/
private theorem chebyshev_scaled {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {R : Ω → ℝ} (hR : MemLp R 2 μ)
    {σ : ℝ} (hs : 0 < σ) (hvar : Var[R; μ] ≤ σ ^ 2) {b : ℝ} (hb : 0 < b) :
    μ.real {x | b * σ ≤ |R x - μ[R]|} ≤ 1 / b ^ 2 := by
  have h := meas_ge_le_variance_div_sq hR (mul_pos hb hs)
  have hn : 0 ≤ Var[R; μ] / (b * σ) ^ 2 :=
    div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  refine (ENNReal.toReal_le_of_le_ofReal hn h).trans ?_
  rw [mul_pow]
  exact (div_le_div_of_nonneg_right hvar (by positivity : 0 ≤ b ^ 2 * σ ^ 2)).trans_eq
    (by field_simp)

variable {k d : ℕ} {P : Set (Radii k)}

local notation "ν" => uniform (body P (equal k d))
local notation "σ" => sigma P d

/-- Integrating the radius density on an interval gives its probability under the body law. -/
private theorem radius_interval (hP : Admissible P) (hd : 0 < d) (i : Fin k) (a b : ℝ) :
    (∫ t in Icc a b, radiusPDF P (equal k d) i t) =
      (ν).real {x | radius x i ∈ Icc a b} := by
  have hm : Measurable (fun x : Point (equal k d) => radius x i) :=
    ((continuous_apply i).comp continuous_radius).measurable
  change _ = (ν).real ((fun x => radius x i) ⁻¹' Icc a b)
  rw [← map_measureReal_apply hm measurableSet_Icc,
    map_radius_pdf hP (show 0 < equal k d i from hd), Measure.real,
    withDensity_apply _ measurableSet_Icc]
  exact integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (radiusPDF_nonneg hP _ _))
    (measurable_radiusPDF hP _ _).aestronglyMeasurable

/-- For equal positive block sizes, the central interval carries at least three quarters
of the radius mass and the interval nine to ten scales below the mean at most 1/81. -/
private theorem interval_masses (hP : Admissible P) (hk : 1 ≤ k) (hd : 0 < d) (i : Fin k) :
    let r := ∫ x, radius x i ∂ν
    let f := radiusPDF P (equal k d) i
    3 / 4 ≤ (∫ t in Icc (r - 2 * σ) (r + 2 * σ), f t) ∧
      (∫ t in Icc (r - 10 * σ) (r - 9 * σ), f t) ≤ 1 / 81 := by
  let _ := Independent.uniform_probability hP (equal k d)
  let R := fun x : Point (equal k d) => radius x i
  let r := ∫ x, R x ∂ν
  have hR : MemLp R 2 ν :=
    hP.continuous_l2 (fun _ => hd) ((continuous_apply i).comp continuous_radius)
  have hs := (sigma_spec hk hP hd).1
  have htail {b : ℝ} (hb : 0 < b) :=
    chebyshev_scaled hR hs (Leverage.variance_radius_le hP hk hd i) hb
  dsimp only
  rw [radius_interval hP hd, radius_interval hP hd]
  constructor
  · let E := {x | 2 * σ ≤ |R x - r|}
    let F := {x | R x ∈ Icc (r - 2 * σ) (r + 2 * σ)}
    have hcov : univ ⊆ E ∪ F := by
      intro x _
      by_cases hx : 2 * σ ≤ |R x - r|
      · exact Or.inl hx
      have h := abs_lt.mp (not_le.mp hx)
      exact Or.inr ⟨by linarith, by linarith⟩
    have ha := (measureReal_mono (μ := ν) hcov).trans (measureReal_union_le E F)
    rw [probReal_univ] at ha
    have hb : (ν).real E ≤ 1 / (2 : ℝ) ^ 2 := htail (by norm_num)
    change 3 / 4 ≤ (ν).real F
    linarith only [ha, hb]
  · have hb := htail (show (0 : ℝ) < 9 by norm_num)
    refine (measureReal_mono ?_).trans (hb.trans_eq (by norm_num))
    intro x hx
    change R x ∈ Icc (r - 10 * σ) (r - 9 * σ) at hx
    change 9 * σ ≤ |R x - r|
    exact le_trans (by linarith only [hx.2]) (neg_le_abs (R x - r))

/-- Under the variance bound for equal blocks the radius density triples
between two ordered points at most twelve scales apart. -/
private theorem density_points (hP : Admissible P) (hk : 1 ≤ k) (hd : 0 < d) (i : Fin k) :
    let r := ∫ x, radius x i ∂ν
    let f := radiusPDF P (equal k d) i
    ∃ u v, r - 10 * σ ≤ u ∧ u < v ∧ v - u ≤ 12 * σ ∧ 0 < f v ∧ 3 * f u ≤ f v := by
  let r := ∫ x, radius x i ∂ν
  let f := radiusPDF P (equal k d) i
  have hs := (sigma_spec hk hP hd).1
  have hi : Integrable f := integrable_radiusPDF hP (show 0 < equal k d i from hd)
  obtain ⟨hcentral, hleft⟩ := interval_masses hP hk hd i
  let c := 1 / (32 * σ)
  have hc : 0 < c := by unfold c; positivity
  have he : σ * c = 1 / 32 := by unfold c; field_simp
  have hlow : ∃ u ∈ Icc (r - 10 * σ) (r - 9 * σ), f u ≤ c := by
    by_contra! h
    have hb := setIntegral_mono_on (μ := volume) (f := fun _ => c) (g := f)
      (integrableOn_const (isCompact_Icc.measure_lt_top.ne)) hi.integrableOn
      measurableSet_Icc (fun t ht => (h t ht).le)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith),
      show r - 9 * σ - (r - 10 * σ) = σ by ring, he] at hb
    exact (by norm_num : ¬ (1 / 32 : ℝ) ≤ 1 / 81) (hb.trans hleft)
  have hhigh : ∃ v ∈ Icc (r - 2 * σ) (r + 2 * σ), 3 * c ≤ f v := by
    by_contra! h
    have hb := setIntegral_mono_on (μ := volume) (f := f) (g := fun _ => 3 * c)
      hi.integrableOn (integrableOn_const (isCompact_Icc.measure_lt_top.ne))
      measurableSet_Icc (fun t ht => (h t ht).le)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith),
      show (r + 2 * σ - (r - 2 * σ)) * (3 * c) = 12 * (σ * c) by ring, he] at hb
    exact (by norm_num : ¬ (3 / 4 : ℝ) ≤ 12 * (1 / 32)) (hcentral.trans hb)
  obtain ⟨u, hu, hfu⟩ := hlow
  obtain ⟨v, hv, hfv⟩ := hhigh
  exact ⟨u, v, hu.1, by linarith only [hs, hu.2, hv.1], by linarith only [hu.1, hv.2],
    (by positivity : 0 < 3 * c).trans_le hfv, by linarith only [hfu, hfv]⟩

/-- A sufficient lower bound on the translation parameter, depending only on the block count. -/
def threshold (k : ℕ) : ℝ :=
  2 * (2 * Leverage.C k + k / Leverage.c k + 11)

/-- The block-count threshold is positive for every natural number. -/
theorem threshold_pos (k : ℕ) : 0 < threshold k := by
  have hC := Leverage.C_pos k
  have hc := Leverage.c_pos k
  unfold threshold
  positivity

variable {A x : ℝ}

/-- For a normalized admissible body above the threshold, the translated cutoff
is strictly to the left of the low-density interval. -/
private theorem shifted_cutoff_lt (hP : Admissible P) (h1 : AtOne P) (hk : 1 ≤ k)
    (hd : 2 ≤ d) (i : Fin k) (hA : threshold k ≤ A) :
    meanWidth P (equal k d) i - A * σ / 2 < (∫ x, radius x i ∂ν) - 10 * σ := by
  let _ := Independent.uniform_probability hP (equal k d)
  obtain ⟨hscale, hr⟩ := Leverage.relinput hP h1 hk hd
  have hw := (Independent.blockData_atOne hP h1 (equal k d)).width_mean_le
    (Nat.cast_pos.mpr hk) (Leverage.c_pos k) hscale
    (fun j t ht => (Independent.cdf hP (equal k d) j t ht).le) hr i
  have hs := (sigma_spec hk hP (show 0 < d by omega)).1
  have ha := mul_le_mul_of_nonneg_right hA hs.le
  unfold threshold at ha
  unfold meanWidth
  linarith only [hs, ha, (abs_le.mp hw).2, (abs_le.mp (hr i)).1]

/-- For normalized admissible equal blocks and large A, projection survival
is positive at the translated cutoff, even if the original cutoff is nonpositive. -/
theorem S_pos (hP : Admissible P) (h1 : AtOne P) (hk : 1 ≤ k) (hd : 2 ≤ d)
    (i : Fin k) (hA : threshold k ≤ A) :
    0 < S P (equal k d) i (meanWidth P (equal k d) i - A * σ / 2) := by
  obtain ⟨u, v, hu, huv, _, hv, _⟩ := density_points hP hk (show 0 < d by omega) i
  have hlt := ((shifted_cutoff_lt hP h1 hk hd i hA).trans_le hu).trans huv
  refine lt_of_lt_of_le ?_ (S_antitone hP _ i hlt.le)
  rcases le_or_gt v 0 with h | h
  · rw [S_eq_one hP _ _ h]
    exact zero_lt_one
  by_contra! hn
  rw [radiusPDF_of_pos _ _ _ h, le_antisymm hn (S_nonneg _ _ _ _), mul_zero] at hv
  exact lt_irrefl _ hv

/-- For normalized admissible equal blocks and large A, the actual radius density
gains a factor of at least exp(A/24) on translating by half the lower-tail distance. -/
theorem radiusPDF_shift (hP : Admissible P) (h1 : AtOne P) (hk : 1 ≤ k) (hd : 2 ≤ d)
    (i : Fin k) (hA : threshold k ≤ A) (hx : x ≤ meanWidth P (equal k d) i - A * σ) :
    radiusPDF P (equal k d) i x ≤
      Real.exp (-(1 / 24) * A) * radiusPDF P (equal k d) i (x + A * σ / 2) := by
  have hd' : 0 < d := by omega
  have hs := (sigma_spec hk hP hd').1
  have ha := (threshold_pos k).trans_le hA
  obtain ⟨u, v, hu, huv, hlen, hv, hrise⟩ := density_points hP hk hd' i
  have hyu : x + A * σ / 2 < u :=
    lt_of_le_of_lt (by linarith only [hx]) ((shifted_cutoff_lt hP h1 hk hd i hA).trans_le hu)
  exact secant_shift (radiusPDF_logConcave hP _ _) (radiusPDF_nonneg hP _ _) hs
    (lt_add_of_pos_right _ (by positivity)) hyu huv hlen (by ring) hv hrise

/-- For a positive radius and positive block dimension, multiplying the density by
the radius restores the full power appearing in the projected width law. -/
private theorem mul_radiusPDF (P : Set (Radii k)) (hd : 0 < d) (i : Fin k) {t : ℝ}
    (ht : 0 < t) :
    t * radiusPDF P (equal k d) i t =
      ((d : ℝ) / mass P (equal k d) i) * (t ^ d * S P (equal k d) i t) := by
  rw [radiusPDF_of_pos _ _ _ ht]
  have he : t ^ d = t ^ (d - 1) * t := by rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [he]
  unfold equal
  ring

/-- In a normalized admissible body with k ≥ 1 equal blocks of dimension d ≥ 2,
every positive x at or below the lower cutoff satisfies the translation comparison
with absolute rate 1/24 as soon as A reaches the block-count threshold. -/
theorem translation (hP : Admissible P) (h1 : AtOne P) (hk : 1 ≤ k) (hd : 2 ≤ d)
    (i : Fin k) (hA : threshold k ≤ A) (hx : 0 < x)
    (hcut : x ≤ meanWidth P (equal k d) i - A * σ) :
    let y := x + A * σ / 2
    x ^ d * S P (equal k d) i x ≤ Real.exp (-(1 / 24) * A) * (y ^ d * S P (equal k d) i y) := by
  let y := x + A * σ / 2
  have hd' : 0 < d := by omega
  have hs := (sigma_spec hk hP hd').1
  have ha := (threshold_pos k).trans_le hA
  have hxy : x < y := lt_add_of_pos_right _ (by positivity)
  have hy := hx.trans hxy
  have hc : 0 < (d : ℝ) / mass P (equal k d) i :=
    div_pos (Nat.cast_pos.mpr hd') (mass_pos hP _ _)
  apply le_of_mul_le_mul_left _ hc
  calc
    _ = x * radiusPDF P (equal k d) i x := (mul_radiusPDF P hd' i hx).symm
    _ ≤ y * (Real.exp (-(1 / 24) * A) * radiusPDF P (equal k d) i y) :=
      mul_le_mul hxy.le (radiusPDF_shift hP h1 hk hd i hA hcut)
        (radiusPDF_nonneg hP _ _ _) hy.le
    _ = _ := by rw [mul_left_comm y, mul_radiusPDF P hd' i hy, mul_left_comm]

end BlockMax.CommonRatio
