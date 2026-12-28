-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.PrefixDerivative

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace BlockMax.ChannelEnergy
open PrefixLaw Symbols PrefixMoment PrefixCount PrefixDerivative PriorMoments SecantTaylor
variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)}

def cost (u : ℝ) := 200000000 * (1 + u)

lemma cost_pos {u : ℝ} (hu : 0 ≤ u) : 0 < cost u := by unfold cost; positivity

lemma charge_cost (hP : Admissible P) (hm : ∀ i, 4 ≤ m i) {u : ℝ} (hu : 0 ≤ u)
    (w : Radii k) :
    Integrable (charge P m u w) (law P m) ∧
    (∫ s, charge P m u w s ∂law P m) ≤ cost u * ∑ i, w i ^ 2 * power m 0 i := by
  let μ := law P m
  have he (i : Fin k) :
      Integrable (fun s => expense (m i) u (ratio P m i s)) μ ∧
      (∫ s, expense (m i) u (ratio P m i s) ∂μ) ≤ cost u * power m 0 i := by
    obtain ⟨hi,hi'⟩ := inverse hP hm i
    obtain ⟨hs,hs'⟩ := shifted hP hm i
    have h1 := hi.const_mul (260*(u*m i))
    have h2 := (hs.const_mul ((260*4096)*(m i:ℝ))).const_mul 2
    refine ⟨h1.add h2,?_⟩
    have hn : (4:ℝ) ≤ m i := by exact_mod_cast hm i
    unfold μ expense power cost
    rw [integral_add h1 h2,integral_const_mul,integral_const_mul,integral_const_mul,
      Pi.zero_apply,Nat.add_zero,Nat.cast_sub (by have := hm i; omega),Nat.cast_one]
    have hi'' := mul_le_mul_of_nonneg_left hi' (show 0 ≤ u * m i by positivity)
    have hs'' := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α := ℝ) (m i))
    linarith only [hi'',hs'',hn,hu,mul_le_mul_of_nonneg_left hn hu]
  have hi (i : Fin k) (_ : i ∈ Finset.univ) :=
    (he i).1.const_mul (w i ^ 2)
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold charge
  rw [integral_finsetSum _ hi,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_const_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (he i).2 (sq_nonneg _)

/-- Directional differentiation along the multiplicative perturbation. -/
lemma along {g : Radii k → ℝ} (hg : ContDiff ℝ 2 g) (r w : Radii k) :
    deriv (fun x => g (path r w x)) 0 = ∑ i, w i * D g r i := by
  have h : HasDerivAt (path r w) (fun i => w i * r i) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa only [one_mul,path] using
      (((hasDerivAt_id' (0:ℝ)).mul_const (w i * r i)).const_add (r i))
  have he := (hg.differentiable (by norm_num) (path r w 0)).hasFDerivAt.comp_hasDerivAt 0 h
  rw [path_zero] at he
  have hsum : (fun i => w i * r i) =
      ∑ i, (w i * r i) • (Pi.single i 1 : Radii k) := by
    simp [← Pi.single_smul', Finset.univ_sum_single]
  rw [← show g ∘ path r w = (fun x => g (path r w x)) from rfl, he.deriv,hsum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,smul_eq_mul,D,mul_assoc]

set_option maxHeartbeats 600000 in
theorem directional (hP : Admissible P) (hm : ∀ i, 4 ≤ m i)
    (t : Coord m) (f : Code t → ℝ) (A : Labels m)
    {r : Radii k} (hr : r ∈ P) (hr' : ∀ i, 0 < r i) (w : Radii k) (C : ℝ) :
    2*C * (∑ i, w i * D (prediction P t f A) r i) ≤
      C^2 * risk P t f A r + cost (clock t) * ∑ i, w i ^ 2 * power m 0 i := by
  have hm' : ∀ i, 0 < m i := fun i => by have := hm i; omega
  let _ := probability hP hm'
  let F := fun x s => forecast P t f A (path r w x) s
  have hf : ContDiff ℝ 2 (Function.uncurry F) := by
    have hg : ContDiff ℝ 2 (fun y : ℝ × Radii k => (path r w y.1, y.2)) := by
      unfold path
      fun_prop
    have hl := (smooth_forecast P t f A).comp hg
    change ContDiff ℝ 2 ((Function.uncurry (forecast P t f A)) ∘
      fun y : ℝ × Radii k => (path r w y.1, y.2))
    exact hl
  obtain ⟨hd,hi⟩ := CompactMean.hasDeriv hP.compact (support hP m) hf 0
  have he : deriv (fun x => prediction P t f A (path r w x)) 0 =
      ∫ s, deriv (fun x => F x s) 0 ∂law P m := hd.deriv
  rw [← along (smooth_prediction hP hm' t f A),he,← integral_const_mul]
  obtain ⟨hc,hc'⟩ := charge_cost hP hm (u := clock t) (time_nonneg _ _) w
  refine le_trans ?_ (add_le_add le_rfl hc')
  unfold risk
  have hl := (loss_int hP hm' t f A hr).const_mul (C^2)
  rw [← integral_const_mul,← integral_add hl hc]
  refine integral_mono_ae (hi.const_mul _) (hl.add hc) ?_
  filter_upwards [positive hP hm'] with s hs
  exact fixed hP hm' t f A hr' hs w C

/-- Choose the direction from the diagonal inverse Hessian. The finite-channel
bound controls the exact energy used in the prior variance estimate. -/
theorem energy_bound (hP : Admissible P) (hm : ∀ i, 4 ≤ m i)
    (t : Coord m) (f : Code t → ℝ) (A : Labels m)
    {r : Radii k} (hr : r ∈ P) (hr' : ∀ i, 0 < r i) :
    Tilt.energy (power m 0) (D (prediction P t f A)) r ≤
      cost (clock t) * risk P t f A r := by
  let a := D (prediction P t f A) r
  let b := power m 0
  let w : Radii k := fun i => a i / b i
  have h₁ (i) : w i * a i = a i ^ 2 / b i := by unfold w; ring
  have h₂ (i) : w i ^ 2 * b i = a i ^ 2 / b i := by
    have hb : 0 < b i := Nat.cast_pos.mpr (by have := hm i; simp; omega)
    unfold w
    field_simp
  have h := directional hP hm t f A hr hr' w (cost (clock t))
  change 2 * cost (clock t) * (∑ i, w i * a i) ≤
    _ + cost (clock t) * (∑ i, w i ^ 2 * b i) at h
  simp_rw [h₁,h₂] at h
  change (∑ i, a i ^ 2 / b i) ≤ _
  apply le_of_mul_le_mul_left _ (cost_pos (show 0 ≤ clock t from time_nonneg _ _))
  linarith only [h]

end BlockMax.ChannelEnergy
