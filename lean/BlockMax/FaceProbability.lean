-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.FaceDensity
public import BlockMax.FixedMoments
public import BlockMax.FixedRate
public import BlockMax.Ridge
import all BlockMax.AdaptedDet

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
namespace BlockMax.EntropyTest
open FaceDensity PrefixLaw
variable {k d : ℕ} {P : Set (Radii k)}

theorem prob_distinct (k : ℕ) (hd : 0 < d) :
    1 - (k:ℝ)/d ≤ (labelsLaw (equal k d)).real {A | distinct A} := by
  rw [labelsLaw_real_distinct (m := equal k d) (fun _ => hd)]
  simp only [equal,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hn : 0 ≤ 1 - 1/(d:ℝ) := sub_nonneg.mpr ((div_le_one (by linarith : 0 < (d:ℝ))).mpr hd')
  refine le_trans (le_of_eq ?_) (one_add_mul_sub_le_pow (show (-1:ℝ) ≤ 1 - 1/(d:ℝ) by linarith only [hn]) k)
  ring

theorem density_at_most_one (hP : Admissible P) (h1 : AtOne P)
    {m : Fin k → ℕ} (hm : ∀ i, 0 < m i) (s : Point m) :
    midDensity (body P m) s ≤ 1 := by
  have hu : Icc (fun _ : Coord m => (-1:ℝ)) (fun _ => 1) ⊆ body P m := by
    have he := RadialLaw.preimage_Iic hm (1:Radii k)
    simp only [Pi.one_apply] at he
    rw [← he]
    intro x hx
    exact hP.down 1 h1.1 _ (radius_nonneg _) hx
  have hk := hP.body_compact m
  have hv := hP.volume_pos hm
  refine (MidpointLaw.midDensity_le hk hv s).trans ((div_le_one
    (MidpointLaw.volumeReal_pos hk hv)).mpr ?_)
  refine le_trans (le_of_eq ?_) (measureReal_mono hu hk.measure_lt_top.ne)
  simp [measureReal_def,Real.volume_Icc_pi,← two_mul]

/-- A rough linear bound on the signal suffices to control the loss from
the discarded fraction of labels. -/
theorem rough_signal (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d) :
    signal P d ≤ 2 * k * (d * (k:ℝ)) := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have ht : 0 < FixedRate.rate d := mul_pos (by positivity) (Real.log_pos hd')
  have hm : ∀ i, 0 < equal k d i := fun _ => show 0 < d by omega
  let _ := hP.uniform_probability hm
  have hG := gamma_positive hP (show 0 < d by omega)
  have hv (i) : gamma P d i i ≤ (k:ℝ)^2 := by
    have he : Continuous (fun x : Point (equal k d) => radius x i) :=
      (continuous_apply i).comp continuous_radius
    have hi := hP.continuous_l2 hm he
    rw [gamma,of_apply,covariance_self he.aemeasurable,variance_eq_sub hi ]
    simp only [Pi.pow_apply]
    refine le_trans (sub_le_self _ (sq_nonneg _)) ?_
    refine le_trans (integral_mono_ae hi.integrable_sq (integrable_const ((k:ℝ)^2)) ?_) (by simp)
    filter_upwards [hP.ae_body (equal k d)] with x hx
    have h := FixedMoments.radius_bounds hP h1 i hx
    exact pow_le_pow_left₀ h.1 h.2 2
  have hle : signal P d ≤ ∑ _ : Fin k, Real.log ((1+d*(k:ℝ))^2) := by
    apply AdaptedDet.log_det_le_sum_log (Ridge.ridge_pos hG ht)
      (a := fun _ => (1+d*(k:ℝ))^2) (fun _ => by positivity)
    intro i
    rw [Matrix.add_apply,Matrix.one_apply_eq,Matrix.smul_apply,smul_eq_mul]
    have hh := mul_le_mul (FixedRate.rate_le d) (hv i) (show 0 ≤ gamma P d i i from hG.posSemidef.diag_nonneg)
      (sq_nonneg _)
    linarith only [hh,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) k)]
  refine hle.trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Real.log_pow,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by positivity : 0 < 1+d*(k:ℝ))) (Nat.cast_nonneg (α := ℝ) k)]

end BlockMax.EntropyTest
