-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# Product normalization in the nonnegative orthant

The right derivative of the product along a segment gives the supporting simplex.
The logarithmic deficit on this simplex controls squared distance to the maximizer.
-/

@[expose] public section

noncomputable section

namespace BlockMax.Level

open Set

variable {k : ℕ} {P : Set (Fin k → ℝ)} {a r : Fin k → ℝ}

/-- Every interior point of a set in the nonnegative orthant is strictly positive. -/
theorem pos_of_mem_interior (hnonneg : ∀ x ∈ P, ∀ i, 0 ≤ x i)
    (ha : a ∈ interior P) (i : Fin k) : 0 < a i := by
  have hsub : P ⊆ Set.pi univ (fun _ => Ici (0 : ℝ)) :=
    fun x hx j _ => hnonneg x hx j
  have h := interior_mono hsub ha
  rw [interior_pi_set finite_univ] at h
  simpa only [interior_Ici, mem_Ioi] using h i (mem_univ i)

/-- Nonnegative coordinates with positive product are all positive. -/
theorem pos_of_prod_pos (hnonneg : ∀ i, 0 ≤ a i) (hprod : 0 < ∏ i, a i)
    (i : Fin k) : 0 < a i :=
  (hnonneg i).lt_of_ne (Finset.prod_ne_zero_iff.mp hprod.ne' i (Finset.mem_univ i)).symm

/-- A compact subset of the orthant with nonempty interior has a positive product maximizer. -/
theorem exists_pos_prod_max (hcompact : IsCompact P) (hint : (interior P).Nonempty)
    (hnonneg : ∀ x ∈ P, ∀ i, 0 ≤ x i) :
    ∃ a ∈ P, (∀ i, 0 < a i) ∧ ∀ r ∈ P, (∏ i, r i) ≤ ∏ i, a i := by
  obtain ⟨x, hx⟩ := hint
  have hxP : x ∈ P := interior_subset hx
  have hprod : 0 < ∏ i, x i := Finset.prod_pos fun i _ => pos_of_mem_interior hnonneg hx i
  have hcont : Continuous (fun y : Fin k → ℝ => ∏ i, y i) :=
    continuous_finsetProd _ fun i _ => continuous_apply i
  obtain ⟨a, ha, hmax⟩ := hcompact.exists_isMaxOn ⟨x, hxP⟩ hcont.continuousOn
  exact ⟨a, ha, pos_of_prod_pos (hnonneg a ha) (hprod.trans_le (hmax hxP)), fun _ hr => hmax hr⟩

/-- First variation at a positive product maximizer on a convex set allows boundary endpoints. -/
theorem sum_div_le_of_prod_max (hconv : Convex ℝ P) (ha : a ∈ P) (hpos : ∀ i, 0 < a i)
    (hmax : ∀ x ∈ P, (∏ i, x i) ≤ ∏ i, a i) (hr : r ∈ P) :
    (∑ i, r i / a i) ≤ (k : ℝ) := by
  let f (i : Fin k) (t : ℝ) := 1 + t * (r i / a i - 1)
  have hd (i : Fin k) : HasDerivAt (f i) (r i / a i - 1) 0 := by
    simpa [f] using (((hasDerivAt_id' (0 : ℝ)).mul_const (r i / a i - 1)).const_add 1)
  have hderiv : HasDerivAt (fun t => ∏ i, f i t) ((∑ i, r i / a i) - k) 0 := by
    simpa [f, Finset.sum_sub_distrib] using
      (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => hd i)
  apply sub_nonpos.mp
  apply le_of_tendsto hderiv.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  rw [zero_add, smul_eq_mul]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (sub_nonpos.mpr ?_)
  have hmem := hconv ha hr (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  calc
    (∏ i, f i t) = ∏ i, (((1 - t) • a + t • r) i / a i) := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc,
        div_self (hpos i).ne']
      ring
    _ = (∏ i, ((1 - t) • a + t • r) i) / ∏ i, a i := Finset.prod_div_distrib _ _
    _ ≤ 1 := (div_le_one (Finset.prod_pos fun i _ => hpos i)).mpr (hmax _ hmem)
    _ = ∏ i, f i 0 := by simp [f]

/-- For `0 < x ≤ b`, the log tangent error is at least `(x - 1)² / (2 * (b + 1))`. -/
theorem log_le_sub_quadratic {x b : ℝ} (hx : 0 < x) (hxb : x ≤ b) :
    Real.log x ≤ x - 1 - (x - 1) ^ 2 / (2 * (b + 1)) := by
  have hs := Real.sq_sqrt hx.le
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at hlog
  have hbound : (Real.sqrt x + 1) ^ 2 ≤ 2 * (b + 1) := by
    nlinarith [sq_nonneg (Real.sqrt x - 1)]
  have hb : 0 < b := hx.trans_le hxb
  have hquad : (x - 1) ^ 2 / (2 * (b + 1)) ≤ (Real.sqrt x - 1) ^ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (b + 1))).mpr
    calc
      (x - 1) ^ 2 = ((Real.sqrt x - 1) * (Real.sqrt x + 1)) ^ 2 := by
        rw [mul_comm, ← sq_sub_sq, hs, one_pow]
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
  nlinarith

/-- On the positive part of the supporting simplex the sum of logs has a quadratic deficit. -/
theorem sum_log_le_sub_quadratic (hpos : ∀ i, 0 < r i) (hsum : ∑ i, r i ≤ (k : ℝ)) :
    ∑ i, Real.log (r i) ≤
      (∑ i, (r i - 1)) - (∑ i, (r i - 1) ^ 2) / (2 * ((k : ℝ) + 1)) := by
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hle := Finset.single_le_sum (f := r) (fun j _ => (hpos j).le) hi
  exact log_le_sub_quadratic (hpos i) (hle.trans hsum)

/-- The log product of positive coordinates in the simplex controls their squared deviations. -/
theorem log_prod_le_sub_quadratic (hpos : ∀ i, 0 < r i) (hsum : ∑ i, r i ≤ (k : ℝ)) :
    Real.log (∏ i, r i) ≤
      (∑ i, (r i - 1)) - (∑ i, (r i - 1) ^ 2) / (2 * ((k : ℝ) + 1)) := by
  rw [Real.log_prod (fun i _ => (hpos i).ne')]
  exact sum_log_le_sub_quadratic hpos hsum

/-- For positive radii satisfying the normalized sum bound, the log product loses at least
the simplex slack plus the squared relative error divided by `2 * (k + 1)`. -/
theorem log_prod_div_le_sub_quadratic (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 < r i)
    (hsum : (∑ i, r i / a i) ≤ (k : ℝ)) :
    Real.log ((∏ i, r i) / ∏ i, a i) ≤
      (∑ i, (r i / a i - 1)) - (∑ i, (r i / a i - 1) ^ 2) / (2 * ((k : ℝ) + 1)) := by
  rw [← Finset.prod_div_distrib]
  exact log_prod_le_sub_quadratic (fun i => div_pos (hr i) (ha i)) hsum

/-- On the supporting simplex, a nonnegative point matching the positive product is unique. -/
theorem eq_of_prod_eq_of_sum_div_le (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 ≤ r i)
    (hsum : (∑ i, r i / a i) ≤ (k : ℝ)) (heq : (∏ i, r i) = ∏ i, a i) : r = a := by
  have hpa : 0 < ∏ i, a i := Finset.prod_pos fun i _ => ha i
  have hpr := pos_of_prod_pos hr (heq.symm ▸ hpa)
  have hlog := log_prod_div_le_sub_quadratic ha hpr hsum
  rw [heq, div_self hpa.ne', Real.log_one] at hlog
  have hslack : (∑ i, (r i / a i - 1)) ≤ 0 := by
    simpa [Finset.sum_sub_distrib] using sub_nonpos.mpr hsum
  have hz : (∑ i, (r i / a i - 1) ^ 2) = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hden : 0 < 2 * ((k : ℝ) + 1) := by positivity
    simpa only [zero_mul] using (div_le_iff₀ hden).mp ((sub_nonneg.mp hlog).trans hslack)
  funext i
  exact (div_eq_one_iff_eq (ha i).ne').mp
    (sub_eq_zero.mp ((Finset.sum_sq_eq_zero_iff _ _).mp hz i (Finset.mem_univ i)))

/-- On the nonnegative simplex the product is at most one, with equality only at one. -/
theorem prod_le_one_and_eq_iff (hnonneg : 0 ≤ r) (hsum : ∑ i, r i ≤ (k : ℝ)) :
    (∏ i, r i) ≤ 1 ∧ ((∏ i, r i) = 1 ↔ r = 1) := by
  constructor
  · rcases le_or_gt (∏ i, r i) 0 with h | h
    · exact h.trans zero_le_one
    apply (Real.log_nonpos_iff h.le).mp
    apply (log_prod_le_sub_quadratic (pos_of_prod_pos hnonneg h) hsum).trans
    have hslack : (∑ i, (r i - 1)) ≤ 0 := by
      simpa [Finset.sum_sub_distrib] using sub_nonpos.mpr hsum
    exact sub_nonpos.mpr (hslack.trans (by positivity))
  · constructor
    · intro heq
      apply eq_of_prod_eq_of_sum_div_le (a := 1) (fun _ => one_pos) hnonneg
      · simpa using hsum
      · simpa using heq
    · rintro rfl
      simp

/-- Compactness, convexity and nonempty interior in the orthant give a unique maximizer
among all points, including those on coordinate hyperplanes. -/
theorem existsUnique_prod_max (hcompact : IsCompact P) (hconv : Convex ℝ P)
    (hint : (interior P).Nonempty) (hnonneg : ∀ x ∈ P, ∀ i, 0 ≤ x i) :
    ∃! a, a ∈ P ∧ ∀ r ∈ P, (∏ i, r i) ≤ ∏ i, a i := by
  obtain ⟨a, ha, hpos, hmax⟩ := exists_pos_prod_max hcompact hint hnonneg
  refine ⟨a, ⟨ha, hmax⟩, ?_⟩
  rintro r ⟨hr, hrmax⟩
  exact eq_of_prod_eq_of_sum_div_le hpos (hnonneg r hr)
    (sum_div_le_of_prod_max hconv ha hpos hmax hr) (le_antisymm (hmax r hr) (hrmax a ha))

/-- For positive scales, membership after division is tested by multiplying back. -/
theorem div_image_eq_preimage_mul (hpos : ∀ i, 0 < a i) :
    (fun x => x / a) '' P = (fun y => y * a) ⁻¹' P := by
  apply congrFun _ P
  apply image_eq_preimage_of_inverse
  · exact fun x => funext fun i => div_mul_cancel₀ (x i) (hpos i).ne'
  · exact fun y => funext fun i => mul_div_cancel_right₀ (y i) (hpos i).ne'

/-- Positive coordinate scaling preserves compactness, convexity, nonempty interior,
nonnegativity and downward closure in the orthant. -/
theorem div_image_properties (hcompact : IsCompact P) (hconv : Convex ℝ P)
    (hint : (interior P).Nonempty) (hnonneg : ∀ x ∈ P, ∀ i, 0 ≤ x i)
    (hdown : ∀ x ∈ P, ∀ y, 0 ≤ y → y ≤ x → y ∈ P) (hpos : ∀ i, 0 < a i) :
    let Q := (fun x => x / a) '' P
    IsCompact Q ∧ Convex ℝ Q ∧ (interior Q).Nonempty ∧
      (∀ x ∈ Q, ∀ i, 0 ≤ x i) ∧ (∀ x ∈ Q, ∀ y, 0 ≤ y → y ≤ x → y ∈ Q) := by
  have hdiv : Continuous (fun x => x / a) := by
    apply continuous_pi
    intro i
    change Continuous (fun x : Fin k → ℝ => x i / a i)
    fun_prop
  refine ⟨hcompact.image hdiv, ?_, ?_, ?_, ?_⟩
  · rw [div_image_eq_preimage_mul hpos]
    exact hconv.linear_preimage (LinearMap.mulRight ℝ a)
  · obtain ⟨x, hx⟩ := hint
    rw [div_image_eq_preimage_mul hpos]
    have hmul : Continuous (fun y => y * a) := continuous_id.mul continuous_const
    refine ⟨x / a, preimage_interior_subset_interior_preimage hmul ?_⟩
    rw [← div_image_eq_preimage_mul hpos]
    exact mem_image_of_mem _ hx
  · rintro _ ⟨x, hx, rfl⟩ i
    exact div_nonneg (hnonneg x hx i) (hpos i).le
  · rw [div_image_eq_preimage_mul hpos]
    intro x hx y hy hyx
    exact hdown (x * a) hx (y * a) (fun i => mul_nonneg (hy i) (hpos i).le)
      (fun i => mul_le_mul_of_nonneg_right (hyx i) (hpos i).le)

/-- Downward closure below a positive point gives the unit cube after coordinatewise division. -/
theorem unitCube_subset_div_image (hdown : ∀ x ∈ P, ∀ y, 0 ≤ y → y ≤ x → y ∈ P)
    (ha : a ∈ P) (hpos : ∀ i, 0 < a i) :
    Icc 0 1 ⊆ (fun x => x / a) '' P := by
  rw [div_image_eq_preimage_mul hpos]
  intro y hy
  exact hdown a ha (y * a) (fun i => mul_nonneg (hy.1 i) (hpos i).le)
    (fun i => mul_le_of_le_one_left (hpos i).le (hy.2 i))

/-- A compact convex down-set in the orthant with nonempty interior admits a positive
unique product maximizer. Scaling by it places the set between the cube and the simplex. -/
theorem exists_prod_normalization (hcompact : IsCompact P) (hconv : Convex ℝ P)
    (hint : (interior P).Nonempty) (hnonneg : ∀ x ∈ P, ∀ i, 0 ≤ x i)
    (hdown : ∀ x ∈ P, ∀ y, 0 ≤ y → y ≤ x → y ∈ P) :
    ∃ a ∈ P, (∀ i, 0 < a i) ∧
      (∀ r ∈ P, (∏ i, r i) ≤ ∏ i, a i) ∧
      (∀ r ∈ P, (∏ i, r i) = ∏ i, a i → r = a) ∧
      (∀ r ∈ P, (∑ i, r i / a i) ≤ (k : ℝ)) ∧
      Icc 0 1 ⊆ (fun x => x / a) '' P ∧
      (fun x => x / a) '' P ⊆ {y | 0 ≤ y ∧ ∑ i, y i ≤ (k : ℝ)} := by
  obtain ⟨a, ha, hpos, hmax⟩ := exists_pos_prod_max hcompact hint hnonneg
  have hsum (r) (hr : r ∈ P) := sum_div_le_of_prod_max hconv ha hpos hmax hr
  refine ⟨a, ha, hpos, hmax, ?_, hsum, unitCube_subset_div_image hdown ha hpos, ?_⟩
  · exact fun r hr => eq_of_prod_eq_of_sum_div_le hpos (hnonneg r hr) (hsum r hr)
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨fun i => div_nonneg (hnonneg r hr i) (hpos i).le, hsum r hr⟩

/-! ## The level at one over e of the maximum density -/

variable {m : ℕ}

/-- In the nonnegative simplex, the level for block size `m ≥ 2` lies in a ball
of squared radius `4 * (k + 1) / m` about one. -/
theorem sum_sq_le_of_mem_level (hm : 2 ≤ m) (hnonneg : 0 ≤ r)
    (hsum : ∑ i, r i ≤ (k : ℝ)) (hlevel : Real.exp (-1) ≤ ∏ i, r i ^ (m - 1)) :
    (∑ i, (r i - 1) ^ 2) ≤ 4 * ((k : ℝ) + 1) / m := by
  rw [Finset.prod_pow] at hlevel
  have hprod : 0 < ∏ i, r i := by
    refine lt_of_le_of_ne (Finset.prod_nonneg fun i _ => hnonneg i) ?_
    intro hzero
    rw [← hzero, zero_pow (by omega : m - 1 ≠ 0)] at hlevel
    exact (Real.exp_pos _).not_ge hlevel
  have hlog := Real.log_le_log (Real.exp_pos _) hlevel
  rw [Real.log_exp, Real.log_pow, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hlog
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hneg : -Real.log (∏ i, r i) ≤ 1 / ((m : ℝ) - 1) := by
    apply (le_div_iff₀ (by linarith : 0 < (m : ℝ) - 1)).mpr
    linarith
  have hupper := log_prod_le_sub_quadratic (pos_of_prod_pos hnonneg hprod) hsum
  have hslack : (∑ i, (r i - 1)) ≤ 0 := by
    simpa [Finset.sum_sub_distrib] using sub_nonpos.mpr hsum
  calc
    (∑ i, (r i - 1) ^ 2) ≤ 1 / ((m : ℝ) - 1) * (2 * ((k : ℝ) + 1)) := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * ((k : ℝ) + 1))).mp
      linarith
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, one_mul]
      apply (div_le_div_iff₀ (by linarith : 0 < (m : ℝ) - 1) (by linarith : (0 : ℝ) < m)).mpr
      nlinarith [mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α := ℝ) k)]

/-- If the unit cube is feasible and `m ≥ 1`, the level contains the box ending at one
with side length `1 / (2 * (k + 1) * m)`. -/
theorem box_subset_level (hm : 1 ≤ m) (hcube : Icc 0 1 ⊆ P) :
    Icc (fun _ => 1 - 1 / (2 * ((k : ℝ) + 1) * m)) 1 ⊆
      {r ∈ P | Real.exp (-1) ≤ ∏ i, r i ^ (m - 1)} := by
  let d := 2 * ((k : ℝ) + 1) * m
  let b := 1 - 1 / d
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : 1 ≤ d := by
    dsimp [d]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) m)]
  have hdpos := zero_lt_one.trans_le hd
  have hb : 0 ≤ b := sub_nonneg.mpr ((div_le_one hdpos).mpr hd)
  intro r hr
  have hbr (i : Fin k) : b ≤ r i := hr.1 i
  refine ⟨hcube ⟨fun i => hb.trans (hbr i), hr.2⟩, ?_⟩
  have hprod : b ^ k ≤ ∏ i, r i := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ => b) (g := r)
      (fun _ _ => hb) (fun i _ => hbr i)
  have hfrac : (↑(k * (m - 1)) : ℝ) / d ≤ 1 / 2 := by
    apply (div_le_iff₀ hdpos).mpr
    have hle : (↑(m - 1) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
    rw [Nat.cast_mul]
    dsimp [d]
    nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) k)]
  calc
    Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
    _ ≤ 1 + (↑(k * (m - 1)) : ℝ) * (b - 1) := by
      rw [show b - 1 = -(1 / d) by dsimp [b]; ring, mul_neg, mul_one_div]
      linarith
    _ ≤ b ^ (k * (m - 1)) := one_add_mul_sub_le_pow (by linarith) _
    _ ≤ ∏ i, r i ^ (m - 1) := by
      rw [Finset.prod_pow, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hb _) hprod _

end BlockMax.Level

end
