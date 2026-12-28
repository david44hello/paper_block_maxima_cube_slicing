-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.FaceDensity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Classical
namespace BlockMax.FaceDensity
open PrefixLaw
variable {k : ℕ} {m : Fin k → ℕ}

private lemma shifted_log (c l x : ℝ) :
    shifted c l x * Real.log (shifted c l x) = shifted c l x * (-Real.log l) := by
  by_cases hx : x ∈ Icc (c - l/2) (c + l/2) <;> simp [shifted,hx,Real.log_inv]

def part (a b : Option Bool) (r s : ℝ) :=
  (1 + Real.log r + Real.log s)/2 +
    (if a = none then 0 else (Real.log s - Real.log r - 1)/2) +
    (if b = none then 0 else (Real.log r - Real.log s - 1)/2)

/-- The trapezoid entropy dominates the free contribution. When an input
is pinned, the shifted uniform entropy gives the endpoint correction exactly. -/
theorem scalar_entropy {a b : Option Bool} (hab : a = none ∨ b = none)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Integrable (fun x => scalar a b r s x * Real.log (scalar a b r s x)) ∧
    part a b r s ≤ -(∫ x, scalar a b r s x * Real.log (scalar a b r s x)) := by
  have hi := integrable_scalar a b hr hs
  have he := integral_scalar hab hr hs
  cases a <;> cases b
  · have hp := (Scalar.trapezoid_brackets hr hs).1
    have hu := Scalar.phi_nonneg (div_pos (lt_min hr hs) (show 0 < max r s from lt_max_of_lt_left hr))
    refine ⟨(Scalar.integrable_trapezoid hr hs).2.1,?_⟩
    simp only [part,ite_true,add_zero,scalar]
    unfold Scalar.h Scalar.q at hp
    linarith only [hp,hu]
  · simp only [part,scalar,ite_true,reduceCtorEq,ite_false] at *
    simp_rw [shifted_log,integral_mul_const,he]
    exact ⟨hi.mul_const _,by ring_nf; exact le_rfl⟩
  · simp only [part,scalar,ite_true,reduceCtorEq,ite_false] at *
    simp_rw [shifted_log,integral_mul_const,he]
    exact ⟨hi.mul_const _,by ring_nf; exact le_rfl⟩
  · simp at hab

private theorem product_log {ι : Type} [Fintype ι] (f : ι → ℝ → ℝ)
    (hi : ∀ i, Integrable (f i)) (hf : ∀ i, ∫ x, f i x = 1)
    (hl : ∀ i, Integrable (fun x => f i x * Real.log (f i x))) :
    let p := fun x : ι → ℝ => ∏ i, f i (x i)
    Integrable (fun x => p x * Real.log (p x)) ∧
    (∫ x, p x * Real.log (p x)) = ∑ i, ∫ u, f i u * Real.log (f i u) := by
  intro p
  let g := fun (j i : ι) (x : ℝ) => f i x * (if i = j then Real.log (f i x) else 1)
  let G := fun (j : ι) (x : ι → ℝ) => ∏ i, g j i (x i)
  have he (x) : p x * Real.log (p x) = ∑ j, G j x := by
    have h (j) : G j x = p x * Real.log (f j (x j)) := by
      simp only [G,g,p,Finset.prod_mul_distrib]
      simp
    simp_rw [h,← Finset.mul_sum]
    by_cases hp : p x = 0
    · simp [hp]
    exact congrArg (p x * ·) (Real.log_prod (Finset.prod_ne_zero_iff.mp hp))
  have hgi (j i) : Integrable (g j i) := by
    by_cases he' : i = j
    · simpa [g,he'] using hl j
    · simpa [g,he'] using hi i
  have hG (j) : Integrable (G j) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (hgi j)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hG i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hG i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold G
  rw [volume_pi,integral_fintype_prod_eq_prod (g j), Finset.prod_eq_single_of_mem j (Finset.mem_univ j)]
  · simp [g]
  · intro i _ hne
    simp [g,hne,hf]

def baseEntropy (m : Fin k → ℕ) (r s : Radii k) :=
  ∑ i, ((m i:ℝ) * ((1 + Real.log (r i) + Real.log (s i))/2) - 1)


private lemma sum_part (A : Labels m) (r s : Radii k) :
    baseEntropy m r s = ∑ t : Coord m, part (label A.1 t) (label A.2 t) (r t.1) (s t.1) := by
  rw [Fintype.sum_sigma,baseEntropy]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp (j : Fin (m i)) (D : BlockFaces.Tags m) (v : ℝ) :
      (if label D ⟨i,j⟩ = none then 0 else v) = if j = (D i).1 then v else 0 := by
    by_cases h : j = (D i).1 <;> simp [label,h]
  simp only [part,hp,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Fintype.sum_ite_eq']
  ring

private lemma entropy_tensor {ι : Type} [Fintype ι] (f : ι → ℝ → ℝ)
    (a : ι → ℝ) (hi : ∀ i, Integrable (f i)) (hf : ∀ i, ∫ x, f i x = 1)
    (hl : ∀ i, Integrable (fun x => f i x * Real.log (f i x)) ∧
      a i ≤ -(∫ u, f i u * Real.log (f i u))) :
    let p := fun x : ι → ℝ => ∏ i, f i (x i)
    Integrable (fun x => p x * Real.log (p x)) ∧
    (∑ i, a i) ≤ -(∫ x, p x * Real.log (p x)) := by
  intro p
  obtain ⟨h,h'⟩ := product_log f hi hf (fun i => (hl i).1)
  refine ⟨h,?_⟩
  unfold p
  rw [h',← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i _ => (hl i).2

theorem conditional_entropy {A : Labels m} (hA : distinct A) {r s : Radii k}
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) :
    Integrable (fun x => dens A r s x * Real.log (dens A r s x)) ∧
    baseEntropy m r s ≤ -(∫ x, dens A r s x * Real.log (dens A r s x)) := by
  rw [sum_part A r s]
  exact entropy_tensor (fun t : Coord m => scalar (label A.1 t) (label A.2 t) (r t.1) (s t.1))
    (fun t => part (label A.1 t) (label A.2 t) (r t.1) (s t.1))
    (fun t => integrable_scalar (label A.1 t) (label A.2 t) (hr t.1) (hs t.1))
    (fun t => integral_scalar (free hA t) (hr t.1) (hs t.1))
    (fun t => scalar_entropy (free hA t) (hr t.1) (hs t.1))

end BlockMax.FaceDensity
