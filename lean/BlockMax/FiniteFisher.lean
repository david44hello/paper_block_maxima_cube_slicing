-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

open Finset
namespace BlockMax.FiniteFisher

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {κ : ι → Type} [∀ i, Fintype (κ i)]

def joint (p : ∀ i, κ i → ℝ) (x : ∀ i, κ i) := ∏ i, p i (x i)

def mean (p : ∀ i, κ i → ℝ) (f : (∀ i, κ i) → ℝ) :=
  ∑ x, joint p x * f x

theorem total {p : ∀ i, κ i → ℝ} (h : ∀ i, ∑ j, p i j = 1) :
    ∑ x, joint p x = 1 := by
  unfold joint
  rw [← Fintype.prod_sum]
  simp [h]

variable {p s : ∀ i, κ i → ℝ}

private def liftOne (i : ι) (s : ∀ i, κ i → ℝ) (j : ι) (u : κ j) :=
  if j = i then s j u else 1

omit [∀ i, Fintype (κ i)] in
private lemma prod_lift (i : ι) (s : ∀ i, κ i → ℝ) (x : ∀ i, κ i) :
    ∏ j, liftOne i s j (x j) = s i (x i) := by
  simp [liftOne]

private lemma marginal (hp : ∀ i, ∑ j, p i j = 1) (s : ∀ i, κ i → ℝ) (i : ι) :
    (∑ x, joint p x * s i (x i)) = ∑ j, p i j * s i j := by
  calc
    _ = ∏ j, ∑ u, p j u * liftOne i s j u := by
      rw [Fintype.prod_sum]
      simp only [Finset.prod_mul_distrib, prod_lift,joint]
    _ = _ := by
      rw [prod_eq_single_of_mem i (mem_univ i)]
      · simp [liftOne]
      · intro j _ hji
        simp [liftOne,hji,hp]

private lemma cross (hs : ∀ i, ∑ j, p i j * s i j = 0) (i j : ι) (h : i ≠ j) :
    ∑ x, joint p x * s i (x i) * s j (x j) = 0 := by
  calc
    _ = ∏ l, ∑ u, p l u * liftOne i s l u * liftOne j s l u := by
      rw [Fintype.prod_sum]
      simp only [Finset.prod_mul_distrib, prod_lift,joint]
    _ = 0 := prod_eq_zero (mem_univ i) (by simp [liftOne,h,hs])

/-- The log derivatives of independent finite coordinates are orthogonal
whenever each has mean zero. -/
theorem second (hp : ∀ i, ∑ j, p i j = 1) (hs : ∀ i, ∑ j, p i j * s i j = 0) :
    (∑ x, joint p x * (∑ i, s i (x i))^2) = ∑ i, ∑ j, p i j * s i j ^ 2 := by
  simp only [sq,← mul_assoc,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem i (mem_univ i)]
  · simpa only [mul_assoc] using marginal hp (fun i u => s i u * s i u) i
  · exact fun j _ hji => cross hs j i hji

variable {P : ∀ i, κ i → ℝ → ℝ}

private lemma derivative {q : ∀ i, κ i → ℝ}
    (hd : ∀ i j, HasDerivAt (P i j) (q i j) 0)
    (he : ∀ i j, P i j 0 = p i j)
    (hs : ∀ i j, p i j * s i j = q i j) (f : (∀ i, κ i) → ℝ) :
    HasDerivAt (fun t => mean (fun i j => P i j t) f)
      (∑ x, joint p x * (∑ i, s i (x i)) * f x) 0 := by
  refine HasDerivAt.fun_sum fun x _ => HasDerivAt.mul_const ?_ _
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hd i (x i))
  simp only [he,smul_eq_mul] at h
  unfold joint
  rw [Finset.mul_sum]
  convert h using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hs, ← prod_erase_mul _ (fun j => p j (x j)) (mem_univ i),mul_assoc]

/-- Control the derivative of an expectation under an independent finite
channel by prediction error to an arbitrary constant and the sum of the
one-coordinate Fisher informations along the chosen parameter line. -/
theorem test {q : ∀ i, κ i → ℝ} (hd : ∀ i j, HasDerivAt (P i j) (q i j) 0)
    (he : ∀ i j, P i j 0 = p i j)
    (hpos : ∀ i j, 0 < p i j)
    (hmass : ∀ i t, ∑ j, P i j t = 1)
    (f : (∀ i, κ i) → ℝ) (b C : ℝ) :
    2*C * deriv (fun t => mean (fun i j => P i j t) f) 0 ≤
      C^2 * mean p (fun x => (f x - b)^2) + ∑ i, ∑ j, q i j ^ 2 / p i j := by
  let s (i : ι) (j : κ i) := q i j / p i j
  have hs (i j) : p i j * s i j = q i j := mul_div_cancel₀ _ (hpos i j).ne'
  have hp (i) : ∑ j, p i j = 1 := by simpa only [he] using hmass i 0
  have h0 (i) : ∑ j, p i j * s i j = 0 := by
    simp only [hs]
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd i j)
    simp only [hmass] at h
    exact h.unique (hasDerivAt_const _ _)
  have ha := second hp h0
  have hb : (∑ x, joint p x * (∑ i, s i (x i))) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [marginal hp s,h0,Finset.sum_const_zero]
  have heq (i j) : q i j ^ 2 / p i j = p i j * s i j ^ 2 := by
    unfold s
    field_simp [(hpos i j).ne']
  rw [(derivative hd he hs f).deriv]
  simp_rw [heq]
  rw [← ha]
  refine le_trans (le_of_eq (show _ = ∑ x, 2*C *
      (joint p x * (∑ i, s i (x i)) * (f x - b)) by
    rw [← Finset.mul_sum]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hb]
    ring)) ?_
  unfold mean
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hnn : 0 ≤ joint p x := Finset.prod_nonneg fun i _ => (hpos _ _).le
  linarith only [mul_nonneg hnn (sq_nonneg (C * (f x - b) - (∑ i, s i (x i))))]

end BlockMax.FiniteFisher
