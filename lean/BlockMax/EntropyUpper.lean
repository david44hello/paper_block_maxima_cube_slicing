-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.GaussianShift
public import BlockMax.MeanTriangle

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Real
namespace BlockMax.MixedReference
open FixedRate FixedMoments
variable {k d : ℕ} {P : Set (Radii k)}
local notation "m" => equal k d
local notation "ν" => uniform (body P (equal k d))

def scalarConstant (k : ℕ) : ℝ :=
  k * (201 + 80 * Real.sqrt (permittedFourthBound k))

theorem expected_cost (hP : Admissible P) (h1 : AtOne P)
    (hd : 2 ≤ d) (a : ℝ) (i : Fin k) :
    (∫ x, unitCost a (permitted P i x) ∂ν) =
      (meanWidth P m i - 1)/2 + 40 * (∫ x, (permitted P i x-1)^2 ∂ν) +
        20 * a^2 * (1+Real.log (3/a)) := by
  have hm : ∀ i, 0 < m i := fun _ => by unfold equal; omega
  let _ := hP.uniform_probability hm
  have hi := (hP.permitted_memLp hm i).integrable one_le_two
  have hj : Integrable (fun x => (permitted P i x-1)/2) ν :=
    (hi.sub (integrable_const _)).div_const _
  have hs := (integrable_permitted_pow (d := d) hP h1 i 2).const_mul 40
  have hjs : Integrable (fun x => (permitted P i x-1)/2 + 40*(permitted P i x-1)^2) ν :=
    hj.add hs
  unfold unitCost
  rw [integral_add hjs (integrable_const _),integral_add hj hs,integral_const_mul,
    integral_div,integral_sub hi (integrable_const _),integral_const,integral_const,probReal_univ,
    one_smul,one_smul]
  rfl

theorem scalar_total (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4) (he : d*a^2*(1+Real.log (3/a)) ≤ 5) :
    (∑ t : Coord m, ∫ z, scalarScore P a t z ∂experiment P m) ≤
      (Fintype.card (Coord m):ℝ)/2 + scalarConstant k := by
  have hd' : 0 < d := by omega
  have hm : ∀ i, 0 < m i := fun _ => hd'
  let D := fun i => meanWidth P m i - 1
  have hu : (∑ i, (d:ℝ) * D i) ≤ k := by
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_meanWidth_sub_one_le hP h1 hd')
      (Nat.cast_nonneg d)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have hcard : (Fintype.card (Coord m):ℝ)/2 = ∑ _i : Fin k, (d:ℝ)/2 := by
    have h : Fintype.card (Coord m) = ∑ _ : Fin k, d := by
      rw [Fintype.card_sigma]
      exact Finset.sum_congr rfl fun _ _ => Fintype.card_fin d
    rw [h,Nat.cast_sum,Finset.sum_div]
  let B := 200 + 80 * Real.sqrt (permittedFourthBound k)
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ i, ((d:ℝ)/2 + d * D i + B) := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine le_trans (Finset.sum_le_sum fun c _ => scalar_bound_avg hP hm ha ha' i c) ?_
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,expected_cost hP h1 hd]
      unfold B D
      rw [show m i = d from rfl]
      linarith only [he,permitted_sq_le hP h1 hd i]
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,hcard]
      unfold scalarConstant B
      linarith only [hu]

def bound (k : ℕ) : ℝ :=
  2*((k:ℝ)*Real.log (Real.sqrt (2*π)) + (6*k+4*(k:ℝ)^3) + scalarConstant k)

/-- For a fixed block count, the upper entropy error is uniform in the
constraint set at one. No spectral gap or polytope assumption is used. -/
theorem entropy_upper (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ P : Set (Radii k), Admissible P → AtOne P →
      2 * midEntropy (body P (equal k d)) - (Fintype.card (Coord (equal k d)):ℝ) -
        signal P d ≤ bound k := by
  filter_upwards [eventually_rate] with d hh
  obtain ⟨hd,ht,ha,ha',he⟩ := hh
  intro P hP h1
  have hd' : 0 < d := by omega
  have hm : ∀ i, 0 < equal k d i := fun _ => hd'
  obtain ⟨hi,hg⟩ := gaussian_avg hP h1 hd' ht
  have hu := upper hP hm ha (Ridge.ridge_pos (gamma_positive hP hd') ht)
    (origin P d) hi (scalar_integrable hP hm ha)
  have hs := scalar_total hP h1 (show 2 ≤ d by omega) ha ha' he
  unfold baseline ridge at hg
  unfold bound
  linarith only [hu,hg,hs]

end BlockMax.MixedReference
