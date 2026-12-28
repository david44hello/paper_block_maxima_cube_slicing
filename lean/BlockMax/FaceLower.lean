-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.FaceBasis
public import BlockMax.FaceScale
public import BlockMax.LogCost

@[expose] public section
noncomputable section

open MeasureTheory Set Module Filter
open scoped Topology
namespace BlockMax.FaceScale
variable {k d : ℕ} {P : Set (Radii k)} {I : Finset (Fin k)}

def place (b : Basis (Fin k) ℝ (Radii k)) (x : Radii k) : Radii k :=
  1 + b.equivFun.symm x

lemma small_weight (hd : 1 ≤ d) {y : Radii k} {A : ℝ} (hA : 0 ≤ A) (ha : A ≤ 1/2)
    (hu : A + 2*k*A^2 ≤ 1/2)
    (hm : ∀ j, |y j| ≤ A * (Real.sqrt d)⁻¹) (hs : -(A / (d:ℝ)) ≤ ∑ j,y j) :
    1/2 ≤ RadialLaw.weight (equal k d) (1+y) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hlo (j) : 1/2 ≤ (1+y) j := by
    have h := (hm j).trans (mul_le_of_le_one_right hA (size_le ∅ hd j).2)
    simp only [Pi.add_apply,Pi.one_apply]
    linarith [(abs_le.mp h).1]
  have hu' (j) : y j - 2 * (A^2 / (d:ℝ)) ≤ Real.log ((1+y) j) := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hm j) 2
    rw [sq_abs,mul_pow,inv_pow,Real.sq_sqrt hp.le,← div_eq_mul_inv] at hsq
    have hl := log_local (hlo j)
    simp only [Pi.add_apply,Pi.one_apply] at hl ⊢
    linarith only [hl,hsq]
  have hlog : -(1/2) / (d:ℝ) ≤ ∑ j, Real.log ((1+y) j) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hu' j)
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at h
    have hv := div_le_div_of_nonneg_right hu hp.le
    simp only [div_eq_mul_inv] at hs h hv ⊢
    linarith only [hs,h,hv]
  have hw : 0 < ∏ j, (1+y) j := Finset.prod_pos fun j _ => by linarith [hlo j]
  simp only [RadialLaw.weight,equal,Finset.prod_pow]
  have hh : -(1/2) ≤ Real.log ((∏ j, (1+y) j)^(d-1)) := by
    rw [Real.log_pow,Real.log_prod (fun j _ => by linarith [hlo j])]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
    rw [← mul_div_assoc,le_div_iff₀ hp,Nat.cast_sub hd,Nat.cast_one]
    linarith
  linarith only [Real.log_le_sub_one_of_pos (pow_pos hw (d-1)),hh]

private lemma small_constant (k : ℕ) {M : ℝ} (_hM : 0 < M) :
    ∃ ε : ℝ, 0 < ε ∧ k * ε ≤ 1 ∧ (k * ε * M ≤ 1/2) ∧
      k * ε * M + 2 * k * (k * ε * M)^2 ≤ 1/2 := by
  have h₁ : Continuous (fun ε : ℝ => k * ε) := by fun_prop
  have h₂ : Continuous (fun ε : ℝ => k * ε * M) := by fun_prop
  have h₃ : Continuous (fun ε : ℝ => k * ε * M + 2 * k * (k * ε * M)^2) := by fun_prop
  have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ k * ε ≤ 1 ∧ k * ε * M ≤ 1/2 ∧
      k * ε * M + 2 * k * (k * ε * M)^2 ≤ 1/2 := by
    filter_upwards [self_mem_nhdsWithin,
      h₁.continuousWithinAt (x := 0) (s := Ioi 0) |>.eventually
        (gt_mem_nhds (by norm_num : (k:ℝ)*0 < 1)),
      h₂.continuousWithinAt (x := 0) (s := Ioi 0) |>.eventually
        (gt_mem_nhds (by norm_num : (k:ℝ)*0*M < 1/2)),
      h₃.continuousWithinAt (x := 0) (s := Ioi 0) |>.eventually
        (gt_mem_nhds (by norm_num : (k:ℝ)*0*M+2*k*(k*0*M)^2 < 1/2))]
      with ε he h₁' h₂' h₃'
    exact ⟨he,h₁'.le,h₂'.le,h₃'.le⟩
  exact h.exists

/-- An adapted box of side lengths proportional to the two scales stays in
the region of at least half the maximum weight. -/
theorem inner_box (hP : Admissible P) (h1 : AtOne P)
    {b : Basis (Fin k) ℝ (Radii k)} (hb : ∀ i, 1 + b i ∈ P)
    (hI : ∀ i ∈ I, ∑ j,b i j = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℕ, 1 ≤ d →
      ∀ x ∈ Icc 0 (fun i => ε * size I d i), place b x ∈ P ∧
      1/2 ≤ RadialLaw.weight (equal k d) (place b x) := by
  obtain ⟨B,hB⟩ := (Set.finite_range (fun i => ‖b i‖ + |∑ j,b i j|)).bddAbove
  let M := |B|+1
  have hM : 0 < M := by unfold M; positivity
  have hbM (i) : ‖b i‖ + |∑ j,b i j| ≤ M :=
    (show _ ≤ B from hB ⟨i,rfl⟩).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨ε,hε,hk,ha,hu⟩ := small_constant k hM
  refine ⟨ε,hε,fun d hd x hx => ?_⟩
  have hh : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hst (i) : x i ≤ ε * (Real.sqrt d)⁻¹ :=
    (hx.2 i).trans (mul_le_mul_of_nonneg_left (size_le I hd i).1 hε.le)
  have hx' (i) : |x i| = x i := abs_of_nonneg (hx.1 i)
  have hsum : ∑ i, x i ≤ 1 := by
    refine le_trans (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (hst i).trans (mul_le_of_le_one_right hε.le (size_le I hd i).2))) ?_
    simpa using hk
  rw [place,Basis.equivFun_symm_apply]
  refine ⟨FaceBasis.lower_rectangle_mem hP h1 hb x hx.1 hsum,
    small_weight hd (A := k*ε*M) (by positivity) ha hu ?_ ?_⟩
  · intro j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin k, (ε * (Real.sqrt d)⁻¹) * M := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul,hx']
        apply mul_le_mul (hst i) _ (abs_nonneg _) (by positivity)
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm (b i) j).trans (by linarith [hbM i,abs_nonneg (∑ j,b i j)])
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ = ∑ _i : Fin k, -(ε * (d:ℝ)⁻¹ * M) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ I
        · rw [hI _ hi,mul_zero]
          exact neg_nonpos.mpr (by positivity)
        have hxi : x i ≤ ε * (d:ℝ)⁻¹ := by simpa [size,hi] using hx.2 i
        refine (abs_le.mp ?_).1
        rw [abs_mul,hx']
        exact mul_le_mul hxi (by linarith [hbM i,norm_nonneg (b i)]) (abs_nonneg _) (by positivity)

end BlockMax.FaceScale
