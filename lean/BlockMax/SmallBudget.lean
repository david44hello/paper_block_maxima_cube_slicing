-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.LabelAverage
public import BlockMax.CentralWidth

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
namespace BlockMax.PivotGain
open PairLaw FixedMoments
variable {k d : ℕ} {P : Set (Radii k)}
local notation "dim" => equal k d
local notation "ν" => uniform (body P (equal k d))

theorem half_mean (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ P : Set (Radii k), Admissible P → AtOne P →
      ∀ i, 1/2 ≤ meanWidth P (equal k d) i := by
  filter_upwards [eventually_ge_atTop (2:ℕ),(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (4 * Real.sqrt (permittedFourthBound k)))] with d hd hD
  intro P hP h1 i
  have hm : ∀ j, 0 < equal k d j := fun _ => show 0 < d by omega
  let _ := hP.uniform_probability hm
  have hb := (hP.permitted_memLp hm i).integrable one_le_two
  have hf := integrable_permitted_pow (d := d) hP h1 i 2
  have hl : (∫ _ : Point (equal k d), (3:ℝ)/4 ∂uniform (body P (equal k d))) ≤
      (∫ x, permitted P i x + (permitted P i x-1)^2 ∂uniform (body P (equal k d))) := by
    apply integral_mono (integrable_const _) (hb.add hf)
    intro x
    change 3/4 ≤ permitted P i x + (permitted P i x - 1)^2
    linarith only [sq_nonneg (permitted P i x - 1/2)]
  rw [integral_const,probReal_univ,one_smul,integral_add hb hf] at hl
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have he := permitted_sq_le hP h1 hd i
  unfold meanWidth
  apply le_of_mul_le_mul_left _ hd'
  linarith only [mul_le_mul_of_nonneg_left hl hd'.le,he,hD]

lemma max_var (hk : 1 ≤ k) (P : Set (Radii k)) (d : ℕ) :
    ∃ j, widthVar P (equal k d) j = maxVar P d := by
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (widthVar P (equal k d)) Finset.univ_nonempty
  refine ⟨j,le_antisymm (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self j)) ?_⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨i,rfl⟩
  exact hj i (Finset.mem_univ i)

lemma width_price (hm : ∀ i, (1:ℝ)/2 ≤ meanWidth P dim i) :
    BlockMax.price P dim ≤ k * (4*d * maxVar P d) := by
  refine le_trans (b := ∑ _ : Fin k, (4*d * maxVar P d)) ?_ (by simp)
  apply Finset.sum_le_sum
  intro i _
  have hv : widthVar P dim i ≤ maxVar P d :=
    le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)
  have hn := (Admissible.widthVar_nonneg _ _ _).trans hv
  have hh := hm i
  have hp : 0 < meanWidth P dim i := by linarith
  have h : v P dim i ≤ 4 * maxVar P d := by
    rw [v,div_le_iff₀ (by positivity)]
    linarith only [hv,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hh 2) hn]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) d)).trans_eq (by ring)

/-- Convert a gain on central faces to the desired covariance inequality,
paying the normalization and the scalar log costs at the width variance scale. -/
theorem pay (k : ℕ) (hk : 1 ≤ k) :
    ∃ D : ℝ, ∀ᶠ d : ℕ in atTop, ∀ P : Set (Radii k), Admissible P → AtOne P →
      (∑ a, ∫ p, error P a p ∂pairs (body P (equal k d))) - d * maxVar P d * D ≤
        covarianceGain (body P (equal k d)) := by
  obtain ⟨C,N,hcost⟩ := log_cost
  refine ⟨(5+10*|C|)*(k*4),?_⟩
  filter_upwards [eventually_ge_atTop N,half_mean k,eventually_gt_atTop 0] with d hn hhalf hd
  intro P hP h1
  have hm : ∀ i, 0 < equal k d i := fun _ => hd
  have hC := hcost k hk P hP (equal k d) (fun _ => hn)
  have hb := PivotCost.width_cost hP hm (C := |C|) (fun i => (hC i).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Admissible.v_nonneg _ _ _)))
  have hp := width_price (hhalf P hP h1)
  rw [normalized_B hP hm (ConditionalCube.covFormula hP hm)]
  linarith only [hb,pivot_gain hP hm,mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ 5+10*|C|)]

end BlockMax.PivotGain
