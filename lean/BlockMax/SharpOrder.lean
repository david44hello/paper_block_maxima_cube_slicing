-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Truncation
public import BlockMax.SharpMoments

@[expose] public section
noncomputable section

open MeasureTheory Filter
namespace BlockMax
open TwoBlockProof FixedMoments

/-- The example following Theorem 5.1. The same region works for all
large block sizes, and both variances have positive lower constants. -/
theorem sharp_order : SharpOrder := by
  intro δ hδ hδ'
  let P := twoBlocks δ
  have hP : Admissible P := Truncation.admissible hδ hδ'
  have h1 : AtOne P := Truncation.atOne hδ hδ'
  have hpoly : Polytope P := Truncation.polytope hδ hδ'
  have hface : faceDim P = 1 := Truncation.face_dim hδ hδ'
  obtain ⟨M,hM,hg⟩ := polytope_asymptotics 2 (by decide) P hP h1 hpoly
  let C := M + 8 + Real.sqrt (permittedFourthBound 2)
  have hC : 0 < C := by unfold C; positivity
  have hM' : M ≤ C := by unfold C; linarith [Real.sqrt_nonneg (permittedFourthBound 2)]
  refine ⟨hP,h1,hpoly,hface,mean_limit hP h1,δ^2/2048,C,by positivity,hC,?_⟩
  filter_upwards [hg,var_lower hP h1 hδ hδ',eventually_ge_atTop 4] with d hx hl hd
  simp only [hface,Nat.cast_one,one_mul,mul_one] at hx
  refine ⟨?_,hx.1.trans hM',hx.2.1.trans hM',hx.2.2.2.trans hM'⟩
  intro i
  have hm : ∀ i, 0 < equal 2 d i := fun _ => show 0 < d by omega
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hi : δ^2/512 ≤ (d:ℝ) * widthVar P (equal 2 d) i := hl i
  have hpos := hP.meanWidth_pos hm i
  have hu : meanWidth P (equal 2 d) i ≤ 2 := by
    let _ := hP.uniform_probability hm
    have hb := (hP.permitted_memLp hm i).integrable one_le_two
    refine le_trans (integral_mono_ae hb (integrable_const (2:ℝ)) ?_) ?_
    · filter_upwards [hP.ae_body (equal 2 d)] with x hxx
      simpa using (permitted_bounds hP h1 i hxx).2
    · simp
  have hu' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hu 2) (sq_nonneg δ)
  have hf := bounds_centered hP h1 (show 2 ≤ d by omega) i
  refine ⟨⟨by linarith only [hi,sq_nonneg δ],?_⟩,⟨?_,?_⟩⟩
  · unfold C
    linarith only [hf,hM,mul_nonneg hd'.le (sq_nonneg (meanWidth P (equal 2 d) i-1))]
  · rw [v,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hi,hu']
  · have hv : v P (equal 2 d) i ≤ 8/(d:ℝ) := Prior.v_le hP (m := equal 2 d) (fun _ => hd) i
    refine (mul_le_mul_of_nonneg_left hv hd'.le).trans ?_
    rw [mul_div_cancel₀ _ hd'.ne']
    unfold C
    linarith [Real.sqrt_nonneg (permittedFourthBound 2)]

end BlockMax
