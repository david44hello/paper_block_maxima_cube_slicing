-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Definitions
public import BlockMax.DTC
public import BlockMax.SmallComplete

@[expose] public section
noncomputable section

open MeasureTheory Filter
namespace BlockMax

/-- Logarithmic deficit and the isotropic constant agree for every
admissible body of positive dimension. -/
theorem gap_log {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ} (hk : 1 ≤ k)
    (hP : Admissible P) (hm : ∀ i, 0 < m i) :
    let K := body P m
    0 < isotropic K ∧ gap K = 2 * (Fintype.card (Coord m):ℝ) *
      (Real.log (1 / Real.sqrt 12) - Real.log (isotropic K)) := by
  intro K
  let j : Fin k := ⟨0,hk⟩
  let _ : Nonempty (Coord m) := ⟨⟨j,⟨0,hm j⟩⟩⟩
  have hn : 0 < (Fintype.card (Coord m):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hv : 0 < volume.real K := MidpointLaw.volumeReal_pos (hP.body_compact _) (hP.volume_pos hm)
  have hd : 0 < (cov K).det := (MidpointLaw.cov_posDef (hP.body_compact _) (hP.volume_pos hm)).det_pos
  unfold isotropic gap
  refine ⟨by positivity,?_⟩
  rw [Real.log_div (by positivity) (by positivity),Real.log_one,Real.log_sqrt (by norm_num),
    Real.log_div (by positivity) (by positivity),Real.log_rpow hd,Real.log_rpow hv]
  field_simp
  ring

/-- Theorem 2.1 expressed using the isotropic constant. -/
theorem isotropic_constant : CubeConstant := by
  obtain ⟨_,_,N,hN,h⟩ := sharp_cube
  refine ⟨N,hN,?_⟩
  intro k hk P hP m hm
  obtain ⟨_,hg,he⟩ := h k hk P hP m hm
  have hm' : ∀ i, 0 < m i := fun i => by have := hm i; omega
  obtain ⟨hp,hq⟩ := gap_log hk hP hm'
  let j : Fin k := ⟨0,hk⟩
  let _ : Nonempty (Coord m) := ⟨⟨j,⟨0,hm' j⟩⟩⟩
  have hn : 0 < 2*(Fintype.card (Coord m):ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)
  have ht : 0 < 1 / Real.sqrt 12 := by positivity
  rw [hq] at hg he
  refine ⟨(Real.log_le_log_iff hp ht).mp (sub_nonneg.mp
    (nonneg_of_mul_nonneg_right hg hn)),?_⟩
  rw [mul_eq_zero,or_iff_right hn.ne',sub_eq_zero,Real.log_injOn_pos.eq_iff
    (show (1 / Real.sqrt 12) ∈ Set.Ioi (0:ℝ) from ht)
    (show isotropic (body P m) ∈ Set.Ioi (0:ℝ) from hp),eq_comm] at he
  exact he

end BlockMax
