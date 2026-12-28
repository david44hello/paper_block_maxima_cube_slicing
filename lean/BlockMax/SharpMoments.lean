-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Definitions
public import BlockMax.SmallComplete

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Matrix
namespace BlockMax.TwoBlockProof
open FixedMoments
variable {δ : ℝ} {d : ℕ} {P : Set (Radii 2)}
local notation "m" => equal 2 d
local notation "ν" => uniform (body P (equal 2 d))

def scale (δ : ℝ) (d : ℕ) := δ / Real.sqrt d

lemma scale_sq (δ : ℝ) (d : ℕ) : scale δ d ^ 2 = δ^2/(d:ℝ) := by
  rw [scale,div_pow,Real.sq_sqrt (by positivity)]

def test (δ : ℝ) (d : ℕ) : Radii 2 := ![1 + scale δ d,1 - scale δ d]

lemma test_mem (hδ : 0 < δ) (hu : δ < 1/8) (hd : 0 < d) :
    test δ d ∈ twoBlocks δ := by
  have hs : 0 < scale δ d := by unfold scale; positivity
  have ht : scale δ d ≤ δ := div_le_self hδ.le
    (Real.one_le_sqrt.mpr (by exact_mod_cast hd))
  refine ⟨?_,?_,?_⟩
  · intro j
    fin_cases j <;> simp [test] <;> linarith
  · intro j
    fin_cases j <;> simp [test] <;> linarith
  · norm_num [test]

lemma test_weight (hδ : 0 < δ) (hu : δ < 1/8) (hd : 0 < d) :
    1/2 ≤ RadialLaw.weight m (test δ d) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hδ' : δ^2 ≤ 1/2 := by nlinarith
  have he : RadialLaw.weight m (test δ d) = (1 - δ^2/(d:ℝ))^(d-1) := by
    simp only [RadialLaw.weight,equal,Fin.prod_univ_two,← mul_pow]
    have h : test δ d 0 * test δ d 1 = 1-δ^2/(d:ℝ) := by
      simp only [test,Matrix.cons_val_zero,Matrix.cons_val_one]
      rw [← scale_sq]
      ring
    rw [h]
  have h₀ : 0 ≤ 1 - δ^2/(d:ℝ) := by
    apply sub_nonneg.mpr
    exact (div_le_self (sq_nonneg δ) hd').trans (by linarith)
  rw [he]
  refine le_trans ?_ (one_add_mul_sub_le_pow (le_trans (by norm_num : (-1:ℝ) ≤ 0) h₀) (d-1))
  have hL : (↑(d-1):ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
  have hM := mul_le_mul_of_nonneg_right hL (div_nonneg (sq_nonneg δ) (Nat.cast_nonneg d))
  rw [mul_div_cancel₀ _ (by positivity)] at hM
  linarith only [hM,hδ']

lemma radial_lower (hP : Admissible (twoBlocks δ)) (h1 : AtOne (twoBlocks δ))
    (hδ : 0 < δ) (hu : δ < 1/8) (hd : 0 < d) (i : Fin 2) :
    δ^2/(d:ℝ) ≤ 128 * variance (fun x => radius x i) (uniform (body (twoBlocks δ) m)) := by
  let u : Radii 2 := Pi.single i 1
  have ha := FaceScale.leverage hP h1 hd (test_mem hδ hu hd) (test_weight hδ hu hd) u
  have hb := FaceScale.leverage hP h1 hd h1.1 (by norm_num [RadialLaw.weight]) u
  rw [FaceScale.form_eq hP hd] at ha hb
  have hz (x : Radii 2) : u ⬝ᵥ x = x i := by simp [u]
  simp only [hz,Pi.one_apply] at ha hb
  have hx : (test δ d i - 1)^2 = δ^2/(d:ℝ) := by
    rw [← scale_sq]
    fin_cases i <;> simp [test]
  have hg := sq_nonneg (test δ d i + 1 -
    2*(∫ x, radius x i ∂uniform (body (twoBlocks δ) m)))
  linarith only [ha,hb,hg,hx]

lemma variance_gap (hP : Admissible P) (h1 : AtOne P) (hd : 0 < d) (i : Fin 2) :
    variance (fun x => radius x i) ν ≤ 2 * widthVar P m i + 16 / (d:ℝ)^2 := by
  have hm : ∀ j, 0 < m j := fun _ => hd
  let _ := hP.uniform_probability hm
  let M := meanWidth P m i
  let f := fun x : Point m => (permitted P i x - M)^2
  let g := fun x : Point m => (permitted P i x - radius x i)^2
  have hf : Integrable f ν := ((hP.permitted_memLp hm i).sub (memLp_const M)).integrable_sq
  have hg : Integrable g ν := integrable_gap_pow hP h1 i 2
  have hr : MemLp (fun x => radius x i) 2 ν := hP.continuous_l2 hm ((continuous_apply i).comp continuous_radius)
  rw [← variance_sub_const hr.aestronglyMeasurable M]
  refine (variance_le_expectation_sq (hr.aestronglyMeasurable.sub aestronglyMeasurable_const)).trans ?_
  calc
    _ ≤ ∫ x, 2 * f x + 2 * g x ∂ν := by
      apply integral_mono ((hr.sub (memLp_const M)).integrable_sq) ((hf.const_mul _).add (hg.const_mul _))
      intro x
      change (radius x i - M)^2 ≤ 2 * (permitted P i x - M)^2 + 2 * (permitted P i x - radius x i)^2
      linarith only [sq_nonneg (2 * permitted P i x - M - radius x i)]
    _ ≤ _ := by
      rw [integral_add (hf.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul]
      have hh : (∫ x,g x ∂ν) ≤ 2 * (2:ℝ)^2 / (d:ℝ)^2 := by
        simpa using gap_sq_le hP h1 hd i
      change 2 * widthVar P m i + 2 * (∫ x,g x ∂ν) ≤ _
      rw [div_eq_mul_inv] at hh ⊢
      linarith only [hh]


lemma bounds_centered (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d) (i : Fin 2) :
    (d:ℝ) * (widthVar P m i + (meanWidth P m i-1)^2) ≤
      Real.sqrt (permittedFourthBound 2) := by
  have hm : ∀ j, 0 < m j := fun _ => show 0 < d by omega
  let _ := hP.uniform_probability hm
  have hb := hP.permitted_memLp hm i
  have hi : MemLp (fun x => permitted P i x - 1) 2 ν := hb.sub (memLp_const (1:ℝ))
  have hj := variance_eq_sub hi
  have hl : (∫ x, permitted P i x-1 ∂ν) = meanWidth P m i - 1 := by
    rw [integral_sub (hb.integrable one_le_two) (integrable_const _),integral_const,
      probReal_univ,one_smul]
    rfl
  rw [variance_sub_const hb.aestronglyMeasurable,variance_permitted hP hm] at hj
  change widthVar P m i = (∫ x, (permitted P i x-1)^2 ∂ν) -
    (∫ x, permitted P i x-1 ∂ν)^2 at hj
  rw [hl] at hj
  rw [hj, sub_add_cancel]
  exact permitted_sq_le hP h1 hd i

theorem mean_limit (hP : Admissible P) (h1 : AtOne P) (i : Fin 2) :
    Tendsto (fun n => meanWidth P (equal 2 n) i) atTop (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop (2:ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (Real.sqrt (permittedFourthBound 2)/ε^2))] with n hn hu
  have hN : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [Real.dist_eq]
  apply (sq_lt_sq₀ (abs_nonneg _) hε.le).mp
  rw [sq_abs]
  apply lt_of_mul_lt_mul_left _ hN.le
  have ht := bounds_centered hP h1 hn i
  have hx := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hu
  linarith only [ht,hx,mul_nonneg hN.le (Admissible.widthVar_nonneg P (equal 2 n) i)]

lemma var_lower (hP : Admissible (twoBlocks δ)) (h1 : AtOne (twoBlocks δ))
    (hδ : 0 < δ) (hu : δ < 1/8) :
    ∀ᶠ n : ℕ in atTop, ∀ i, δ^2/512 ≤ (n:ℝ) * widthVar (twoBlocks δ) (equal 2 n) i := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (4096/δ^2))] with n hn hN
  intro i
  have hn' : (0:ℝ)<n := by positivity
  have hh := (div_le_iff₀ (by positivity : 0 < δ^2)).mp hN
  have h := (radial_lower hP h1 hδ hu hn i).trans
    (mul_le_mul_of_nonneg_left (variance_gap hP h1 hn i) (by norm_num))
  field_simp at h
  apply le_of_mul_le_mul_right _ hn'
  linarith only [hh,h]

end BlockMax.TwoBlockProof
