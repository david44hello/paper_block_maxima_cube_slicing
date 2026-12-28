-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Reductions
public import BlockMax.CommonRatio
public import BlockMax.WeightedShift
public import BlockMax.Prior

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace BlockMax
variable {k : ℕ} {d : ℕ} {P : Set (Radii k)}
local notation "m" => equal k d
local notation "μ" => uniform (body P m)
local notation "σ" => sigma P d

theorem width_le_sigma (hP : Admissible P) (hk : 1 ≤ k) (hd : 2 ≤ d) (i : Fin k) :
    Real.sqrt (widthVar P m i) ≤ 2 * σ := by
  have hd' : 0 < d := by omega
  have he := (Prior.widthVar_mul_le_variance_radius («m» := m) hP (fun _ => hd) i).trans
    (Leverage.variance_radius_le hP hk hd' i)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd'
  have hl : (1/2:ℝ) ≤ (d:ℝ) / (d+1:ℝ) := by
    rw [le_div_iff₀ (by linarith : (0:ℝ) < d+1)]
    linarith
  have hs := (sigma_spec hk hP hd').1
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hl 2)
    (Admissible.widthVar_nonneg P m i)
  change widthVar P m i * ((d:ℝ)/(d+1:ℝ))^2 ≤ σ^2 at he
  linarith

theorem relative_lower_shift (hP : Admissible P) (h1 : AtOne P) (hk : 1 ≤ k) (hd : 2 ≤ d)
    (i : Fin k) {A : ℝ} (hA : CommonRatio.threshold k ≤ A) :
    (∫ x in permitted P i ⁻¹' Ico 0 (meanWidth P m i - A * σ),
      (permitted P i x - meanWidth P m i)^2 ∂μ) ≤
    4 * Real.exp (-(1/24) * A) * widthVar P m i := by
  let M := meanWidth P m i
  let t := M - A * σ
  let b := A * σ / 2
  let C := 4 * Real.exp (-(1/24) * A)
  have hC : 0 ≤ C := by unfold C; positivity
  have hd' : 0 < d := by omega
  have hm : ∀ i, 0 < (m) i := fun _ => hd'
  have hs := (sigma_spec hk hP hd').1
  have ha := (CommonRatio.threshold_pos k).trans_le hA
  have hb : 0 < b := by unfold b; positivity
  have hu : 0 < Projection.S P m i (t+b) := by
    rw [show t+b = meanWidth P m i - A * σ/2 by unfold t M b; ring]
    exact CommonRatio.S_pos hP h1 hk hd i hA
  have h := Projection.width_shift hP (hm i) hb hu
    (f := fun x => (x-M)^2) (g := fun y => C * (y-M)^2)
    (by fun_prop) (by fun_prop) (fun _ => sq_nonneg _)
    (fun _ => mul_nonneg hC (sq_nonneg _))
  refine (h ?_).trans ?_
  · intro x hx
    let y := x+b
    have hxy := CommonRatio.translation hP h1 hk hd i hA hx.1 hx.2.le
    have hsq : (x - M)^2 ≤ 4 * (y - M)^2 := by
      have hxb : x - M ≤ -2*b := by unfold b; have hh : x < M - A * σ := hx.2; linarith
      unfold y
      nlinarith [mul_nonneg (show 0 ≤ M-x-2*b by linarith) (show 0 ≤ 3*(M-x)-2*b by linarith)]
    have hy : 0 < y := add_pos hx.1 hb
    have ht : 0 ≤ Real.exp (-(1/24) * A) * (y^d * Projection.S P m i y) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (pow_nonneg hy.le _) (Projection.S_nonneg _ _ _ _))
    refine (mul_le_mul hxy hsq (sq_nonneg _) ht).trans_eq ?_
    change Real.exp (-(1/24) * A) * (y^d * Projection.S P m i y) * (4 * (y-M)^2) =
      C * (y-M)^2 * y^d * Projection.S P m i y
    unfold C
    ring
  · rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ hC
    let _ := hP.uniform_probability hm
    have hi := ((hP.permitted_memLp hm i).sub (memLp_const M)).integrable_sq
    exact setIntegral_le_integral hi (ae_of_all _ (fun _ => sq_nonneg _))

theorem one_width_tail (hP : Admissible P) (h1 : AtOne P) (hk : 1 ≤ k) (hd : 2 ≤ d) :
    OneBlockTails P d (CommonRatio.threshold k) 1540 (1/32) := by
  intro i A hA
  let M := meanWidth P m i
  let b := permitted («m» := m) P i
  let s := b ⁻¹' Ico 0 (M-A*σ)
  let u := {x | M + A*σ < b x}
  have hd' : 0 < d := by omega
  have hm : ∀ i, 0 < (m) i := fun _ => hd'
  have hs := (sigma_spec hk hP hd').1
  have ha := (CommonRatio.threshold_pos k).trans_le hA
  have hmul := mul_pos ha hs
  have he : Relative.tailSet μ b (A*σ) =ᵐ[μ] s ∪ u := by
    filter_upwards [Independent.ae_permitted_pos hP (hm i)] with x hx
    change A*σ < |b x-M| ↔ (0 ≤ b x ∧ b x < M-A*σ) ∨ M + A*σ < b x
    have hx' : 0 < b x := hx
    rw [lt_abs]
    constructor
    · rintro (h|h)
      · exact Or.inr (by linarith)
      · exact Or.inl ⟨hx'.le,by linarith⟩
    · rintro (h|h)
      · exact Or.inr (by linarith [h.2])
      · exact Or.inl (by linarith)
  have hdis : Disjoint s u := Set.disjoint_left.mpr fun x hx hu =>
    (show M + A * σ < b x from hu).not_ge
      ((show b x < M - A * σ from hx.2).le.trans (by linarith))
  have hmeas : MeasurableSet u :=
    measurableSet_lt measurable_const (Independent.measurable_permitted hP i)
  let _ := hP.uniform_probability hm
  have hi : Integrable (Relative.sqDev μ b) μ :=
    ((hP.permitted_memLp hm i).sub (memLp_const M)).integrable_sq
  have hlow := relative_lower_shift hP h1 hk hd i hA
  have hup := Survival.upper_second_moment hP hm i (x := A/2) hmul.le
    (by nlinarith [mul_le_mul_of_nonneg_left (width_le_sigma hP hk hd i) ha.le])
  rw [setIntegral_congr_set he, setIntegral_union hdis hmeas hi.integrableOn hi.integrableOn]
  refine (add_le_add hlow hup).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Admissible.widthVar_nonneg _ _ _)
  rw [show -(A/2)/16 = -(1/32)*A by ring]
  have h := Real.exp_le_exp.mpr (show -(1/24)*A ≤ -(1/32)*A by linarith)
  linarith

/-- Lemma 3.1. For fixed block count the exceptional second moment is uniformly small
relative to the maximum width variance for every sufficiently large equal size. -/
theorem common_variance : RelativeClaim := by
  apply relative
  intro k hk
  refine ⟨CommonRatio.threshold k,1540,1/32,by norm_num,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd
  exact fun _ hP h1 => one_width_tail hP h1 hk hd

end BlockMax
