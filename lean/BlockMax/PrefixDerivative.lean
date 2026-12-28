-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.PrefixMoment
public import BlockMax.PrefixCount

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace BlockMax.PrefixDerivative
open PrefixLaw Symbols PrefixMoment PrefixCount PriorMoments FaceChannel
variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)} {t : Coord m}

def path (r w : Radii k) (x : ℝ) : Radii k := fun i => r i + x * (w i * r i)

@[simp] lemma path_zero (r w : Radii k) : path r w 0 = r := by ext i; simp [path]

def charge (P : Set (Radii k)) (m : Fin k → ℕ) (u : ℝ) (w s : Radii k) :=
  ∑ i, w i ^ 2 * expense (m i) u (ratio P m i s)

def speed (P : Set (Radii k)) (t : Coord m) (A : Labels m) (r s w : Radii k)
    (u : Seen t) (j : Fin (scales (m u.val.1)+1)) :=
  let i := u.val.1
  w i * velocity (m i) j (label A.1 u.val) (label A.2 u.val)
    (ratio P m i r) (ratio P m i s)

lemma path_derivative (P : Set (Radii k)) (t : Coord m) (A : Labels m) (r s w : Radii k)
    (u : Seen t) (j : Fin (scales (m u.val.1)+1)) :
    HasDerivAt (fun x => pmf P t A (path r w x) s u j) (speed P t A r s w u j) 0 := by
  let i := u.val.1
  let f := fun y => mass (m i) j (label A.1 u.val) (label A.2 u.val) y (ratio P m i s)
  let h := fun x : ℝ => path r w x i / meanWidth P m i
  have he : h 0 = ratio P m i r := by simp [h,ratio]
  have hd : HasDerivAt h (w i * ratio P m i r) 0 := by
    have ha := (((hasDerivAt_id' (0:ℝ)).mul_const (w i*r i)).const_add (r i)).div_const
      (meanWidth P m i)
    rw [one_mul,mul_div_assoc] at ha
    exact ha
  have hf : HasDerivAt f (deriv f (h 0)) (h 0) := mass_deriv _ _ _ _ _ _
  have hu := hf.comp 0 hd
  rw [he, mul_comm, mul_assoc] at hu
  exact hu

lemma sum_speed (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (t : Coord m) (A : Labels m) {r s : Radii k} (hr : ∀ i, 0 < r i)
    (hs : ∀ i, 0 < s i) (w : Radii k) :
    (∑ u : Seen t, ∑ j, speed P t A r s w u j ^ 2 / pmf P t A r s u j) ≤
      charge P m (clock t) w s := by
  refine le_trans ?_ (prefix_bound t A (fun i => ratio P m i r) (fun i => ratio P m i s) w hm
    (fun i => div_pos (hr i) (hP.meanWidth_pos hm i))
    (fun i => div_pos (hs i) (hP.meanWidth_pos hm i)))
  refine le_of_eq (Finset.sum_congr rfl fun u _ => ?_)
  rw [fisher,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [speed,pmf,ratio,mul_pow,mul_div_assoc]

/-- A finite prediction test along any logarithmic direction and at any
fixed positive radius pair, with the signed face labels held fixed. -/
theorem fixed (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (t : Coord m) (f : Code t → ℝ) (A : Labels m)
    {r s : Radii k} (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) (w : Radii k) (C : ℝ) :
    2*C * deriv (fun x => forecast P t f A (path r w x) s) 0 ≤
      C^2 * PrefixLaw.loss P t f A r s + charge P m (clock t) w s := by
  have h := FiniteFisher.test
    (P := fun u j x => pmf P t A (path r w x) s u j)
    (path_derivative P t A r s w) (fun u j => by rw [path_zero])
    (positive_mass P t A r s) (fun u x => total P t A (path r w x) s u)
    f (PrefixLaw.signal P m t.1 r s) C
  exact h.trans (add_le_add le_rfl (sum_speed hP hm t A hr hs w))

end BlockMax.PrefixDerivative
