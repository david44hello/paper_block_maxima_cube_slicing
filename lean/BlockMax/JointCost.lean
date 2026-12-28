-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.JointBudget
public import BlockMax.RandomMatrix

@[expose] public section
noncomputable section

open MeasureTheory Matrix Filter Set
open scoped ENNReal
namespace BlockMax.JointBudget
open EntropyTest PairLaw FixedRate Gaussian Ridge
variable {k d : ℕ} {P : Set (Radii k)}
local notation "dim" => equal k d
local notation "ν" => pairs (body P (equal k d))

lemma measurable_cost (P : Set (Radii k)) {T : Point dim → Radii k}
    {M : Point dim → Mat k} (hM : Measurable M) (ht : Measurable T) :
    Measurable (cost P d M T) := by
  let F := fun z : Input dim => mid (z.1,z.2.1)
  let H := fun z : Input dim => dif (z.1,z.2.1)
  have hf : Measurable F := meas_split.fst.comp (measurable_fst.prodMk measurable_snd.fst)
  have hh : Measurable H := meas_split.snd.comp (measurable_fst.prodMk measurable_snd.fst)
  have he : Measurable (fun z : Input dim => energy (gamma P d) (rate d)
      (average P d) ((2:ℝ)⁻¹ • T z.2.2) (F z)) := by
    unfold energy
    apply Measurable.add ((quad_cont _).measurable.comp (hf.sub_const _))
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
      (((measurable_pi_apply i).comp hf).sub ((measurable_pi_apply i).comp
        ((measurable_const (a := (2:ℝ)⁻¹)).smul (ht.comp measurable_snd.snd)))).pow_const 2)
  have hM' : Measurable (fun z : Input dim => M z.2.2) := hM.comp measurable_snd.snd
  exact (((he.add ((quad_cont _).measurable.comp hh)).add
    (measurable_const.mul (RandomMatrix.quad hM' hh))).add (RandomMatrix.det hM').log).div_const _

lemma parallelogram (G : Mat k) (r s a : Radii k) :
    quad G (mid (r,s) - a) + quad G (dif (r,s)) =
      (quad G (r-a) + quad G (s-a))/2 := by
  have h₁ : mid (r,s)-a = (2:ℝ)⁻¹ • ((r-a)+(s-a)) := by
    ext i
    simp [mid]
    ring
  have h₂ : dif (r,s) = (2:ℝ)⁻¹ • ((r-a)-(s-a)) := by simp [dif]
  rw [h₁,h₂,Ridge.smul,Ridge.smul]
  generalize r-a = x
  generalize s-a = y
  simp only [quad,mulVec_add,mulVec_sub,dotProduct_add,dotProduct_sub,add_dotProduct,sub_dotProduct]
  ring

def residual (d : ℕ) (B : Point (equal k d) → Matrix (Fin k) (Coord (equal k d)) ℝ)
    (p : Pair (Coord (equal k d))) :=
  ∑ i, ((Real.sqrt (rate d) • dif (radius p.1,radius p.2) - B (mid p) *ᵥ dif p) i)^2

def observed (d : ℕ) (M : Point (equal k d) → Mat k)
    (B : Point (equal k d) → Matrix (Fin k) (Coord (equal k d)) ℝ) (p : Pair (Coord (equal k d))) :=
  Real.log (M (mid p)).det + 2 * quad (M (mid p)) (B (mid p) *ᵥ dif p)

def weight (P : Set (Radii k)) (d : ℕ) (x : Point (equal k d)) :=
  quad (gamma P d) (radius x - average P d)

lemma contract {M : Mat k} (hM : M.PosDef) (hu : (M-1).PosSemidef) (x : Radii k) :
    quad M x ≤ ∑ i, x i ^ 2 := by
  let y := M⁻¹ *ᵥ x
  have he : M *ᵥ y = x := by
    unfold y
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),one_mulVec]
  have h := hu.dotProduct_mulVec_nonneg y
  rw [star_trivial,sub_mulVec,he,one_mulVec,dotProduct_sub,dotProduct_comm y x] at h
  have hn : 0 ≤ (x-y) ⬝ᵥ (x-y) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm y x] at hn
  change x ⬝ᵥ y ≤ _
  rw [show (∑ i, x i^2) = x ⬝ᵥ x by simp [dotProduct,sq]]
  linarith only [h,hn]

theorem point (P : Set (Radii k)) (ht : 0 < rate d) {M : Point dim → Mat k}
    (hM : ∀ x, (M x).PosDef) (hu : ∀ x, (M x-1).PosSemidef)
    (T : Point dim → Radii k) (B : Point dim → Matrix (Fin k) (Coord dim) ℝ) (p : Pair (Coord dim)) :
    2 * cost P d M T (run p) ≤ (weight P d p.1 + weight P d p.2) / 2 +
      estLoss d T p / 4 + 2 * residual d B p + observed d M B p := by
  let r := radius p.1
  let s := radius p.2
  let X := Real.sqrt (rate d) • dif (r,s)
  let Y := B (mid p) *ᵥ dif p
  have hs := Ridge.add_le (hM (mid p)) (X-Y) Y
  rw [sub_add_cancel] at hs
  have hh : rate d * quad (M (mid p)) (dif (r,s)) ≤
      2 * residual d B p + 2 * quad (M (mid p)) Y := by
    have he : quad (M (mid p)) X = rate d * quad (M (mid p)) (dif (r,s)) := by
      unfold X
      rw [Ridge.smul,Real.sq_sqrt ht.le]
    rw [he] at hs
    exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left
      (contract (hM _) (hu _) (X-Y)) (by norm_num)) le_rfl)
  have he : rate d * (∑ i, (mid (r,s) i - ((2:ℝ)⁻¹ • T (mid p)) i)^2) =
      estLoss d T p / 4 := by
    unfold estLoss
    rw [mul_div_assoc,Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      simp only [mid,Pi.smul_apply,Pi.add_apply,smul_eq_mul,r,s]
      ring
  have hp := parallelogram (gamma P d) r s (average P d)
  simp only [cost,run,jointCost,energy,weight,observed]
  unfold Y r s at hh
  unfold r s at hp he
  linarith only [hh,he,hp]

end BlockMax.JointBudget
