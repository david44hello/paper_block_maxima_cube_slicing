-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.FaceChannel

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
namespace BlockMax.FaceChannel
open Symbols Channel UniformAverage

private lemma outside {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : 1 < |x|) :
    deriv (positiveMass j) x = 0 := by
  refine ((hasDerivAt_const x (mesh j ^ 2 / 4)).congr_of_eventuallyEq
    (f₁ := positiveMass j) ?_).deriv
  filter_upwards [(isOpen_lt continuous_const continuous_id.abs).mem_nhds hx] with y hy
  change 1 < |y| at hy
  have he : bump ((1-y)/mesh j) = 0 := by
    by_contra hn
    obtain ⟨hp,hq⟩ := scaled_bump_mem hn
    exact (not_le.mpr hy) (abs_le.mpr ⟨by linarith [mesh_le_one_div_sixteen hj],
      by linarith [mesh_pos j]⟩)
  simp [positiveMass,he]

private lemma point_bound {j : ℕ} (hj : 1 ≤ j) {r s x y : ℝ}
    (hs : 0 ≤ s) (hy : |y| ≤ 1) :
    |r * deriv (fun t => positiveMass j ((t*x + s*y)/2)) r| ≤ (2+s)/mesh j := by
  let w := (r*x + s*y)/2
  have hd := (((hasDerivAt_id' r).mul_const x).add_const (s*y)).div_const 2
  have hh : HasDerivAt (positiveMass j) (deriv (positiveMass j) w) ((r*x+s*y)/2) :=
    ((smooth_positiveMass j).differentiable (by norm_num) w).hasDerivAt
  have he : deriv (fun t => positiveMass j ((t*x+s*y)/2)) r =
      deriv (positiveMass j) w * (1*x/2) :=
    (HasDerivAt.comp (h₂ := positiveMass j) (h₂' := deriv (positiveMass j) w)
      (h := fun t => (t*x+s*y)/2) (h' := 1*x/2) r hh hd).deriv
  rw [he]
  have hm := mesh_pos j
  by_cases hw : 1 < |w|
  · rw [outside hj hw,zero_mul,mul_zero,abs_zero]
    positivity
  have hxy : |r*x| ≤ 2+s := by
    have hsy : |s*y| ≤ s := by
      rw [abs_mul,abs_of_nonneg hs]
      exact mul_le_of_le_one_right hs hy
    obtain ⟨h₁,h₂⟩ := abs_le.mp (not_lt.mp hw)
    unfold w at *
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hsy).2],by linarith [(abs_le.mp hsy).1]⟩
  rw [show r * (deriv (positiveMass j) w * (1*x/2)) =
    r*x/2 * deriv (positiveMass j) w by ring,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul (by linarith : |r*x|/2 ≤ 2+s) (positive_deriv_le j w)
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- At an endpoint, the derivative may cost an inverse mesh. Its radius factor
is controlled by support, whether or not the other input is fixed. -/
theorem exceptional {d j : ℕ} (hj : j < scales d) (a b : Option Bool) (r : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    |velocity d (j+1) a b r s| ≤ (2+s)/mesh (j+1) := by
  let f := fun x z => positiveMass (j+1) (input a b x s z)
  have he : (fun t => mass d (j+1) a b t s) = fun t => ∫ z, f t z ∂U.prod U := by
    simp only [mass, symbolMass_succ hj, f]
  have hf : ContDiff ℝ 2 (Function.uncurry f) := by
    have ha := smooth_unit a
    have hb := smooth_unit b
    have hm := smooth_positiveMass (j+1)
    simp only [f,input]
    fun_prop
  have hd := (CompactMean.hasDeriv compact_block ae_block hf r).1
  rw [velocity,he,hd.deriv,← integral_const_mul,← Real.norm_eq_abs]
  have hu : ∀ᵐ z ∂U.prod U, ‖r * deriv (fun t => f t z) r‖ ≤ (2+s)/mesh (j+1) := by
    filter_upwards [ae_block] with z hz
    rw [Real.norm_eq_abs]
    exact point_bound (x := unit a z.1) (Nat.succ_pos _) hs (unit_le b hz.2)
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hu

end BlockMax.FaceChannel
