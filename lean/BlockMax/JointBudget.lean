-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.GaussianJoint
public import BlockMax.Information

@[expose] public section
noncomputable section

open MeasureTheory Matrix Set Filter
open scoped ENNReal Real
namespace BlockMax.JointBudget
open PrefixLaw EntropyTest FixedRate Gaussian Ridge PairLaw
variable {k d : ℕ} {P : Set (Radii k)}
local notation "dim" => equal k d
local notation "ρ" => radiiLaw P (equal k d)

def constant (k : ℕ) := (2:ℝ)^k * KernelMass.factor k ^ 2

private lemma two {F : Radii k → Radii k → ℝ≥0∞} (hP : Admissible P) (h1 : AtOne P)
    (hd : 0 < d) (hF : Measurable (Function.uncurry F)) :
    let u := ENNReal.ofReal ((∫ r in P, RadialLaw.weight dim r)⁻¹)
    (∫⁻ s, ∫⁻ r, F s r ∂ρ ∂ρ) ≤ u * (u * (∫⁻ s, ∫⁻ r, F s r)) := by
  intro u
  have h (s) : Measurable (F s) := hF.comp (measurable_prodMk_left (x := s))
  have hh : Measurable (fun s => ∫⁻ r, F s r) := hF.lintegral_prod_right'
  refine (lintegral_mono (fun s => KernelMass.dominated hP h1 hd (h s))).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (KernelMass.dominated hP h1 hd hh) _

theorem mass (hk : 1 ≤ k) (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d)
    (ht : 0 < rate d) {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef)
    (hu : (M - 1).PosSemidef) (a b : Radii k) :
    (∫⁻ s, ∫⁻ r, ENNReal.ofReal (Real.exp (signal P d -
      jointCost (gamma P d) M (rate d) a b r s)) ∂ρ ∂ρ) ≤ ENNReal.ofReal (constant k) := by
  have hd' : 0 < d := by omega
  let G := gamma P d
  let W := ∫ r in P, RadialLaw.weight dim r
  let F := fun s r => ENNReal.ofReal (Real.exp (signal P d - jointCost G M (rate d) a b r s))
  have hF : Measurable (Function.uncurry F) :=
    (measurable_const.sub ((continuous_joint G M (rate d) a b).comp continuous_swap).measurable).exp.ennreal_ofReal
  let u := ENNReal.ofReal W⁻¹
  have hw : 0 < W := RadialLaw.integral_weight_pos (m := dim) (fun _ => hd') hP
  have hG : G.PosDef := gamma_positive hP hd'
  have he : u * ENNReal.ofReal (Real.sqrt G.det * Real.sqrt (2*π)^k) ≤
      ENNReal.ofReal (KernelMass.factor k) := by
    rw [show u = ENNReal.ofReal W⁻¹ from rfl,← ENNReal.ofReal_mul (inv_nonneg.mpr hw.le),
      ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      ((inv_mul_le_iff₀ hw).mpr ((HighLevel.volume_cov hk hP h1 hd).trans_eq (mul_comm _ _)))
      (by positivity))
  change (∫⁻ s, ∫⁻ r, F s r ∂ρ ∂ρ) ≤ _
  calc
    _ ≤ u * (u * (∫⁻ s, ∫⁻ r, F s r)) := two hP h1 hd' hF
    _ ≤ u * (u * (ENNReal.ofReal ((2:ℝ)^k) *
        ENNReal.ofReal (Real.sqrt G.det * Real.sqrt (2*π)^k)^2)) :=
      mul_le_mul_right (mul_le_mul_right (joint_score hG hM hu ht a b) _) _
    _ ≤ _ := by
      rw [constant,ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^k),ENNReal.ofReal_pow (KernelMass.factor_pos k).le]
      refine le_trans (le_of_eq ?_) (mul_le_mul_right (pow_le_pow_left he 2) _)
      ring

abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℝ

def cost (P : Set (Radii k)) (d : ℕ) (M : Point (equal k d) → Mat k)
    (T : Point (equal k d) → Radii k) (z : Input (equal k d)) :=
  jointCost (gamma P d) (M z.2.2) (rate d) (average P d)
    ((2:ℝ)⁻¹ • T z.2.2) z.1 z.2.1

theorem valid (hk : 1 ≤ k) (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d)
    (ht : 0 < rate d) {M : Point dim → Mat k} (hM : ∀ x, (M x).PosDef)
    (hu : ∀ x, (M x-1).PosSemidef) (T : Point dim → Radii k) :
    Valid P (cost P d M T) (signal P d) (constant k) :=
  fun x => mass hk hP h1 hd ht (hM x) (hu x) (average P d) ((2:ℝ)⁻¹ • T x)

theorem cost_nn (hP : Admissible P) (hd : 0 < d) (ht : 0 < rate d)
    {M : Point dim → Mat k} (hM : ∀ x, (M x).PosDef)
    (hu : ∀ x, (M x-1).PosSemidef) (T : Point dim → Radii k) (z : Input dim) :
    0 ≤ cost P d M T z := by
  have hh := Gaussian.log_mono PosDef.one (hM z.2.2) (hu z.2.2)
  rw [det_one,Real.log_one] at hh
  have hg := gamma_positive hP hd
  unfold cost jointCost Gaussian.energy
  exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn hg _)
    (mul_nonneg ht.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (nn hg _))
      (mul_nonneg ht.le (nn (hM _) _))) hh) (by norm_num)

end BlockMax.JointBudget
