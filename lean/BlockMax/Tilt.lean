-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Definitions

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace BlockMax.Tilt

variable {k : ℕ}

/-- Midpoint curvature of minus the logarithm in relative coordinates. -/
lemma log_mid {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x + Real.log y - 2 * Real.log ((x+y)/2) ≤
      -((x-y)/(x+y))^2 := by
  have h : 0 < (x + y) / 2 := by positivity
  have hl := Real.log_le_sub_one_of_pos (div_pos (mul_pos hx hy) (sq_pos_of_pos h))
  rw [Real.log_div (mul_pos hx hy).ne' (sq_pos_of_pos h).ne',
    Real.log_mul hx.ne' hy.ne', Real.log_pow, Nat.cast_ofNat] at hl
  refine hl.trans_eq ?_
  field_simp
  ring

def center (x y : Radii k) := (1/2:ℝ) • (x + y)
def disp (x y : Radii k) (i : Fin k) := (x i - y i)/(x i + y i)
def penalty (α x y : Radii k) := ∑ i, α i * (disp x y i)^2
def energy (α : Radii k) (D : Radii k → Radii k) (x : Radii k) :=
  ∑ i, (D x i)^2 / α i

/-- Weighted powers times the exponential of an affine function, in log coordinates. -/
def profile (α l : Radii k) (c : ℝ) (x : Radii k) :=
  c + ∑ i, (α i * Real.log (x i) - l i * x i)

lemma profile_mid (α l : Radii k) (c : ℝ) {x y : Radii k} (hα : ∀ i, 0 < α i)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    profile α l c x + profile α l c y - 2 * profile α l c (center x y) ≤
      -penalty α x y := by
  unfold profile penalty
  rw [mul_add, add_add_add_comm, add_sub_add_comm, show c + c - 2*c = 0 by ring,
    zero_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (log_mid (hx i) (hy i)) (hα i).le
  have hm : center x y i = (x i + y i)/2 := by
    simp [center]; ring
  rw [hm]
  unfold disp
  linarith only [h]

lemma young (b u : ℝ) (α r d : Radii k) (hα : ∀ i, 0 < α i) :
    b * (2 * u * (∑ i, d i * r i) - b * (∑ i, α i * (r i)^2)) ≤
      u^2 * ∑ i, (d i)^2 / α i := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_div_assoc, le_div_iff₀ (hα i)]
  linarith only [sq_nonneg (u * d i - b * α i * r i)]

/-- The gradient in the linear term is the derivative with respect to log radius.
The remainder is controlled by a quadratic form on the entire domain. -/
def Secant (K : Set (Radii k)) (α : Radii k) (g : Radii k → ℝ)
    (D : Radii k → Radii k) (C : ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, g x - g y - 2 * (∑ i, D (center x y) i * disp x y i) ≤
    C * penalty α x y

/-- The midpoint test for Prékopa–Leindler at every small positive tilt. The
Hessian weights are exact in the limit, even with a nonzero quadratic remainder. -/
theorem product_tilt {K : Set (Radii k)} (hk : Convex ℝ K)
    (hp : ∀ x ∈ K, ∀ i, 0 < x i) {α : Radii k} (hα : ∀ i, 0 < α i)
    {g : Radii k → ℝ} {D : Radii k → Radii k} {C M : ℝ}
    (hsec : Secant K α g D C)
    (hM : ∀ z ∈ K, energy α D z ≤ M) (l : Radii k) (c : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ∀ y ∈ K,
      profile α l c x + profile α l c y + u * (g x - g y) ≤
        2 * profile α l c (center x y) + u^2 * (energy α D (center x y) + δ) := by
  have hu0' : Tendsto (fun u : ℝ => u) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun u : ℝ => 1 - u*C) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (hu0'.mul_const C)
  have hu : Tendsto (fun u : ℝ => u * C * (M + δ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hu0'.mul_const C).mul_const (M+δ))
  filter_upwards [self_mem_nhdsWithin, ht.eventually (lt_mem_nhds zero_lt_one),
    hu.eventually (gt_mem_nhds hδ)] with u hu0 hb hu'
  change 0 < u at hu0
  change 0 < 1 - u*C at hb
  change u * C * (M+δ) < δ at hu'
  intro x hx y hy
  let z := center x y
  have hz : z ∈ K := by
    unfold z center
    rw [smul_add]
    exact hk hx hy (by norm_num) (by norm_num) (by norm_num)
  have ha : energy α D z ≤ (1-u*C)*(energy α D z+δ) := by
    by_cases hs : 0 ≤ u*C
    · linarith only [mul_le_mul_of_nonneg_left (hM z hz) hs,hu']
    · have he : 0 ≤ energy α D z := Finset.sum_nonneg fun i _ =>
        div_nonneg (sq_nonneg _) (hα i).le
      nlinarith only [he,hδ,not_le.mp hs]
  have he := young (1-u*C) u α (disp x y) (D z) hα
  have haux : 2*u*(∑ i, D z i * disp x y i) - (1-u*C) * penalty α x y ≤
      u^2 * (energy α D z + δ) := by
    apply le_of_mul_le_mul_left _ hb
    exact he.trans ((mul_le_mul_of_nonneg_left ha (sq_nonneg u)).trans_eq (by ring))
  unfold z at haux
  linarith only [haux, mul_le_mul_of_nonneg_left (hsec x hx y hy) hu0.le,
    profile_mid α l c hα (hp x hx) (hp y hy)]

end BlockMax.Tilt
