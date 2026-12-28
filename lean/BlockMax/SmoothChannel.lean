-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Channel

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace BlockMax.Channel
open Symbols

private lemma positive_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max 0 y) ^ (n+2))
      ((n+2:ℕ) * (max 0 x) ^ (n+1)) x := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · rw [max_eq_left hx.le,zero_pow (by omega : n+1 ≠ 0),mul_zero]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [max_eq_left hy.le]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have ht : Continuous (fun t : ℝ => (max 0 t) ^ (n+1)) := by fun_prop
    have hv := ht.continuousAt (x := 0) |>.continuousWithinAt (s := {0}ᶜ)
    unfold ContinuousWithinAt at hv
    simp only [max_self,zero_pow (by omega : n+1 ≠ 0),mul_zero] at hv ⊢
    apply Tendsto.congr' _ hv
    filter_upwards with t
    simp only [zero_add,zero_pow (by omega : n+2 ≠ 0),sub_zero,smul_eq_mul]
    rcases le_or_gt t 0 with ht'|ht'
    · simp [max_eq_left ht']
    · rw [max_eq_right ht'.le, pow_succ _ (n+1),mul_comm _ t,inv_mul_cancel_left₀ ht'.ne']
  · rw [max_eq_right hx.le]
    have h := (hasDerivAt_id' x).pow (n+2)
    rw [show n+2-1 = n+1 by omega,mul_one] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [max_eq_right hy.le]

private lemma smooth_positive_cube : ContDiff ℝ 2 (fun x : ℝ => (max 0 x)^3) := by
  rw [show (2:WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv]
  refine ⟨fun x => (positive_pow 1 x).differentiableAt,by simp,?_⟩
  rw [show deriv (fun x : ℝ => (max 0 x)^3) = fun x => (↑(1+2:ℕ) : ℝ) * (max 0 x)^2
    from funext fun x => (positive_pow 1 x).deriv]
  refine contDiff_const.mul (contDiff_one_iff_deriv.mpr ⟨fun x =>
    (positive_pow 0 x).differentiableAt,?_⟩)
  rw [show deriv (fun x : ℝ => (max 0 x)^2) = fun x => (↑(0+2:ℕ) : ℝ) * (max 0 x)^1
    from funext fun x => (positive_pow 0 x).deriv]
  fun_prop

theorem smooth_bump : ContDiff ℝ 2 bump :=
  smooth_positive_cube.comp (f := fun x : ℝ => (x-1)*(2-x)) (by fun_prop)

theorem smooth_positiveMass (j : ℕ) : ContDiff ℝ 2 (positiveMass j) := by
  have h := smooth_bump.comp (f := fun x : ℝ => (1-x)/mesh j) (by fun_prop)
  exact (contDiff_const.add h).div_const _

theorem smooth_mass (d j : ℕ) : ContDiff ℝ 2 (symbolMass d j) := by
  change ContDiff ℝ 2 (fun x => symbolMass d j x)
  by_cases h : j = 0
  · subst j
    simp only [symbolMass,ite_true]
    exact contDiff_const.sub (ContDiff.sum (fun i _ => smooth_positiveMass (i+1)))
  simp only [symbolMass,ite_eq_right h]
  by_cases h' : j ≤ scales d
  · simp only [ite_eq_left h']; exact smooth_positiveMass _
  · simp only [ite_eq_right h']; exact contDiff_const

theorem deriv_bump (x : ℝ) :
    deriv bump x = 3 * (max 0 ((x-1)*(2-x)))^2 * (3-2*x) := by
  have h := ((hasDerivAt_id' x).sub_const 1).mul ((hasDerivAt_id' x).const_sub 2)
  have he := ((positive_pow 1 _).comp x h).deriv
  unfold bump
  simpa [Function.comp_def,show 2-x+(1-x) = 3-2*x by ring] using he

theorem bump_deriv_le (x : ℝ) : |deriv bump x| ≤ 3 := by
  rw [deriv_bump,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 3*(max 0 ((x-1)*(2-x)))^2)]
  by_cases hx : x ∈ Icc (1:ℝ) 2
  · have hu : (max 0 ((x-1)*(2-x)))^2 ≤ (1:ℝ)^2 := by
      apply pow_le_pow_left₀ (le_max_left _ _) (max_le zero_le_one _) 2
      nlinarith [sq_nonneg (x-3/2)]
    have ha : |3-2*x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩
    exact (mul_le_of_le_one_right (by positivity) ha).trans (by linarith only [hu])
  · have he : (x-1)*(2-x) ≤ 0 := by
      rcases not_and_or.mp hx with h|h
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    norm_num [max_eq_left he]

theorem positive_deriv_le (j : ℕ) (x : ℝ) :
    |deriv (positiveMass j) x| ≤ 1 / mesh j := by
  have hh := mesh_pos j
  have hd := ((hasDerivAt_id' x).const_sub 1).div_const (mesh j)
  have he := (((smooth_bump.differentiable (by norm_num) _).hasDerivAt.comp x hd).const_add
    ((mesh j)^2)).div_const 4
  rw [show deriv (positiveMass j) x = _ from he.deriv]
  rw [abs_div,abs_mul,abs_div,abs_of_pos hh]
  norm_num
  field_simp
  linarith [bump_deriv_le ((1-x)/mesh j)]

end BlockMax.Channel
