-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.FaceOuter
import all BlockMax.Leverage

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Matrix Module Set
namespace BlockMax.FaceScale
variable {k d : ℕ} {P : Set (Radii k)}
local notation "ν" => uniform (body P (equal k d))
local notation "w" => RadialLaw.weight (equal k d)

lemma form_eq (hP : Admissible P) (hd : 0 < d) (u : Radii k) :
    u ⬝ᵥ (gamma P d *ᵥ u) = variance (fun x => u ⬝ᵥ radius x) ν := by
  have hm : ∀ i, 0 < equal k d i := fun _ => hd
  let _ := hP.uniform_probability hm
  let Z := fun (i : Fin k) (x : Point (equal k d)) => radius x i
  exact (variance_fun_sum_mul (μ := ν) (Z := Z)
    (fun i => hP.continuous_l2 hm ((continuous_apply i).comp continuous_radius)) u).symm

theorem dual_upper (hP : Admissible P) (h1 : AtOne P) (b : Basis (Fin k) ℝ (Radii k))
    (I : Finset (Fin k)) {C : ℝ} (hC : 0 < C) (hd : 0 < d) (hc : Control P b I C d)
    (i : Fin k) (u : Radii k) (hu : ∀ x, u ⬝ᵥ x = coeff b i x) :
    u ⬝ᵥ (gamma P d *ᵥ u) ≤ (C*2^k) * size I d i ^ 2 := by
  have hm : ∀ j, 0 < equal k d j := fun _ => hd
  let _ := hP.uniform_probability hm
  let f := fun r => (coeff b i (r-1))^2
  have hf : Continuous f :=
    (((coeff b i).continuous_of_finiteDimensional).comp (continuous_id.sub continuous_const)).pow 2
  have hw : Continuous w := by unfold RadialLaw.weight; fun_prop
  have hv : Continuous (fun x : Point (equal k d) => u ⬝ᵥ radius x) :=
    (dotProductBilin ℝ ℝ u).continuous_of_finiteDimensional.comp continuous_radius
  have hmid := Leverage.integral_halfway_le hP h1.1 hw
    (fun r hr => Leverage.weight_nonneg (hP.nonneg _ hr))
  have hct : Continuous (contract (k := k)) := by unfold contract; fun_prop
  calc
    _ = variance (fun x => u ⬝ᵥ (1:Radii k) - u ⬝ᵥ radius x) ν := by
      rw [variance_const_sub hv.aestronglyMeasurable,form_eq hP hd]
    _ ≤ ∫ x, (u ⬝ᵥ (1:Radii k) - u ⬝ᵥ radius x)^2 ∂ν :=
      variance_le_expectation_sq (aestronglyMeasurable_const.sub hv.aestronglyMeasurable)
    _ = ∫ x, f (radius x) ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only [f]
      rw [sub_sq_comm,← dotProduct_sub,hu]
    _ ≤ _ := by
      rw [RadialLaw.integral_uniform_weight hm hP hf.measurable,div_le_iff₀
        (RadialLaw.integral_weight_pos hm hP)]
      calc
        _ ≤ ∫ r in P, (C * size I d i ^ 2) * w (contract r) := by
          exact setIntegral_mono_on
            ((hw.mul hf).continuousOn.integrableOn_compact hP.compact)
            ((continuous_const.mul (hw.comp hct)).continuousOn.integrableOn_compact hP.compact)
            hP.compact.measurableSet (fun r hr => hc r hr i)
        _ ≤ _ := by
          rw [integral_const_mul]
          exact (mul_le_mul_of_nonneg_left hmid
            (show 0 ≤ C * size I d i ^ 2 by positivity)).trans_eq (by ring)

/-- In any test direction, every high-weight point is within a fixed
number of standard deviations of the mean after applying the test. -/
lemma leverage (hP : Admissible P) (h1 : AtOne P) (hd : 0 < d)
    {a : Radii k} (ha : a ∈ P) (hwa : 1/2 ≤ w a) (u : Radii k) :
    (u ⬝ᵥ a - ∫ x, u ⬝ᵥ radius x ∂ν)^2 ≤
      (8 * 2^k) * (u ⬝ᵥ (gamma P d *ᵥ u)) := by
  have hm : ∀ j, 0 < equal k d j := fun _ => hd
  let _ := hP.uniform_probability hm
  let g := fun r => u ⬝ᵥ r
  let M := ∫ x, g (radius x) ∂ν
  let F := fun x : Point (equal k d) => g (Leverage.halfway a (radius x)) - M
  have hg : Continuous g := (dotProductBilin ℝ ℝ u).continuous_of_finiteDimensional
  have hv : Continuous (fun x : Point (equal k d) => u ⬝ᵥ radius x) := hg.comp continuous_radius
  have hi : Integrable (fun x => g (radius x)) ν := (hP.continuous_l2 hm hv).integrable one_le_two
  have hh : Continuous (Leverage.halfway a) := by unfold Leverage.halfway; fun_prop
  have hF : Continuous (F : Point (equal k d) → ℝ) :=
    ((hg.comp hh).comp continuous_radius).sub continuous_const
  have hmean : (∫ x, F x ∂ν) = (g a - M)/2 := by
    have he (x : Point (equal k d)) :
        F x = (g (radius x) + g a)/2 - M := by
      simp only [F,g,Leverage.halfway,dotProduct_add,dotProduct_smul,smul_eq_mul]
      ring
    simp_rw [he]
    have hi' : Integrable (fun x => (g (radius x) + g a) / 2) ν :=
      (hi.add (integrable_const _)).div_const _
    rw [integral_sub hi' (integrable_const _),
      integral_div,integral_add hi (integrable_const _),integral_const,integral_const,
      probReal_univ,one_smul,one_smul]
    unfold M
    ring
  have hc := Leverage.expectation_halfway_le hP h1 hd ha hwa
    (f := fun r => (g r-M)^2) ((hg.sub continuous_const).pow 2) (fun _ => sq_nonneg _)
  have hs := variance_nonneg F ν
  rw [variance_eq_sub (hP.continuous_l2 hm hF),hmean] at hs
  rw [form_eq hP hd,variance_eq_integral hv.aemeasurable]
  change (g a - M)^2 ≤ 8 * 2^k * (∫ x, (g (radius x)-M)^2 ∂ν)
  change (∫ x, F x ^ 2 ∂ν) ≤ 2 * 2 ^ k * (∫ x, (g (radius x)-M)^2 ∂ν) at hc
  simp only [Pi.pow_apply] at hs
  linarith only [hc,hs]

theorem form_lower (hP : Admissible P) (h1 : AtOne P) (hd : 0 < d)
    (b : Basis (Fin k) ℝ (Radii k)) (I : Finset (Fin k)) {ε : ℝ} (hε : 0 < ε)
    (hin : ∀ x ∈ Icc 0 (fun j => ε * size I d j), place b x ∈ P ∧ 1/2 ≤ w (place b x))
    (u : Radii k) (i : Fin k) :
    (ε^2/(32*2^k)) * size I d i ^ 2 * (u ⬝ᵥ b i)^2 ≤ u ⬝ᵥ (gamma P d *ᵥ u) := by
  let t := ε * size I d i
  have hpos (j) := mul_pos hε (size_pos I hd j)
  have hx : Pi.single i t ∈ Icc 0 (fun j => ε * size I d j) := by
    constructor <;> intro j <;> by_cases h : j = i
    · subst j; simpa [t] using (hpos i).le
    · simp [h]
    · subst j; simp [t]
    · simpa [Pi.single_apply,h] using (hpos j).le
  have ha := hin _ hx
  have he : place b (Pi.single i t) = 1 + t • b i := by
    simp [place,Basis.equivFun_symm_apply,Pi.single_apply,ite_smul]
  rw [he] at ha
  have h₁ := leverage hP h1 hd ha.1 ha.2 u
  have h₂ := leverage hP h1 hd h1.1 (by norm_num [RadialLaw.weight]) u
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul] at h₁
  let z := u ⬝ᵥ (1:Radii k) - ∫ x, u ⬝ᵥ radius x ∂ν
  have hh : t^2 * (u ⬝ᵥ b i)^2 ≤ (32*2^k) * (u ⬝ᵥ (gamma P d *ᵥ u)) := by
    have h₃ := sq_nonneg (2*z + t*(u ⬝ᵥ b i))
    unfold z at h₃
    linarith only [h₁,h₂,h₃]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<32*2^k by positivity)
  exact le_trans (by unfold t; field_simp; exact le_rfl) hh

end BlockMax.FaceScale
