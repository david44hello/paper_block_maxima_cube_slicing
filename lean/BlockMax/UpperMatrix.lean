-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.ShiftProof

@[expose] public section
noncomputable section

open MeasureTheory Matrix Filter Set
namespace BlockMax.UpperMatrix
open PairLaw MixedReference FixedRate Ridge SliceMoment
variable {k d : ℕ} {P : Set (Radii k)}
local notation "dim" => equal k d

def direction (u : ℝ) : ℝ := if 0 ≤ u then 1 else -1

@[fun_prop] lemma measurable_direction : Measurable direction :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

lemma dir_sq (x : ℝ) : direction x ^ 2 = 1 := by
  unfold direction
  split <;> norm_num

def penalty (d : ℕ) (w x y h : ℝ) :=
  Real.log (w^2) + 3 * (y - direction x * h)^2 / w^2 + step d ^ 2 * w⁻¹ ^ 2

def design (d : ℕ) (s : Point (equal k d)) : Matrix (Coord (equal k d)) (Fin k) ℝ :=
  fun a j => if j = a.1 then step d * direction (s a) else 0

def diagW (w : Point dim) := diagonal (fun a => w a ^ 2)

def model (P : Set (Radii k)) (d : ℕ) (w s : Point (equal k d)) :=
  diagW w + design d s * ridge P d * (design d s)ᵀ

lemma pos_diag {w : Point dim} (hw : ∀ a, 0 < w a) : (diagW w).PosDef :=
  PosDef.diagonal fun a => pow_pos (hw a) _

lemma pos_model (hP : Admissible P) (hd : 0 < d) (ht : 0 < rate d)
    {w : Point dim} (hw : ∀ a, 0 < w a) (s : Point dim) : (model P d w s).PosDef :=
  Regress.woodbury_posDef (pos_diag hw) (ridge_pos (gamma_positive hP hd) ht) _

lemma inv_diag {w : Point dim} (hw : ∀ a, 0 < w a) :
    (diagW w)⁻¹ = diagonal (fun a => (w a ^ 2)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [diagW,diagonal_mul_diagonal]
  exact (congrArg diagonal (funext fun a => inv_mul_cancel₀ (pow_ne_zero 2 (hw a).ne'))).trans
    diagonal_one

lemma trace_design {w : Point dim} (hw : ∀ a, 0 < w a) (s : Point dim) :
    ((design d s)ᵀ * (diagW w)⁻¹ * design d s).trace =
      ∑ a, step d ^ 2 * (w a)⁻¹ ^ 2 := by
  rw [inv_diag hw]
  unfold trace
  change (∑ i, ∑ a, ((design d s)ᵀ * diagonal (fun a => (w a ^ 2)⁻¹)) i a * design d s a i) = _
  simp only [mul_diagonal,transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a.1]
  · simp only [design,ite_true,← inv_pow]
    have h := dir_sq (s a)
    calc
      _ = step d ^ 2 * direction (s a)^2 * (w a)⁻¹ ^ 2 := by ring
      _ = _ := by rw [h,mul_one]
  · intro j _ h
    simp [design,h]
  · simp

lemma ridge_log (hP : Admissible P) (hd : 0 < d) (ht : 0 < rate d) :
    Real.log (1 + ridge P d).det ≤ signal P d + k * Real.log 2 := by
  have hr : (ridge P d).PosDef := ridge_pos (gamma_positive hP hd) ht
  have hdiff : ((2:ℝ) • ridge P d - (1 + ridge P d)).PosSemidef := by
    rw [two_smul,add_sub_add_right_eq_sub,ridge,add_sub_cancel_left]
    exact ((gamma_positive hP hd).smul ht).posSemidef
  have h := Gaussian.log_mono (PosDef.one.add hr) (hr.smul (by norm_num : (0:ℝ)<2)) hdiff
  rw [det_smul,Fintype.card_fin,Real.log_mul (by positivity) hr.det_pos.ne',Real.log_pow,add_comm (_ * Real.log 2)] at h
  exact h

lemma det_bound (hP : Admissible P) (hd : 0 < d) (ht : 0 < rate d)
    {w : Point dim} (hw : ∀ a, 0 < w a) (s : Point dim) :
    Real.log (model P d w s).det ≤
      (∑ a, Real.log (w a ^ 2)) + (signal P d + k*Real.log 2) +
        ∑ a, step d ^ 2 * (w a)⁻¹ ^ 2 := by
  have hr : (ridge P d).PosDef := ridge_pos (gamma_positive hP hd) ht
  have h := ConditionalDet.logdet_update_le (pos_diag hw) hr zero_lt_one (design d s)
  rw [one_smul,div_one,trace_design hw,diagW,det_diagonal,Real.log_prod
    (fun a _ => pow_ne_zero 2 (hw a).ne')] at h
  exact h.trans (add_le_add_left (add_le_add_right (ridge_log hP hd ht) _) _)

def shift (P : Set (Radii k)) (d : ℕ) (p : Pair (Coord (equal k d))) : Radii k :=
  fun j => Scalar.H (permitted P j p.1) (permitted P j p.2)

lemma shift_price (hP : Admissible P) (hd : 0 < d) (ht : 0 < rate d)
    (p : Pair (Coord dim)) :
    quad (ridge P d) ((step d)⁻¹ • shift P d p) ≤ onePrice P d p.1 + onePrice P d p.2 := by
  let X := widthVector P p.1 - average P d
  let Y := widthVector P p.2 - average P d
  have hM : (ridge P d).PosDef := ridge_pos (gamma_positive hP hd) ht
  have he : shift P d p = (2:ℝ)⁻¹ • (X+(-1:ℝ) • Y) := by
    ext i
    simp only [shift,Scalar.H,X,Y,widthVector,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have h₁ : quad (ridge P d) X * rate d ≤ 2 * onePrice P d p.1 := one_price hP hd ht _
  have h₂ : quad (ridge P d) Y * rate d ≤ 2 * onePrice P d p.2 := one_price hP hd ht _
  have h := Ridge.add_le hM X ((-1:ℝ) • Y)
  rw [Ridge.smul] at h
  rw [Ridge.smul,step_sq_inv ht,he,Ridge.smul]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h ht.le]


def total (P : Set (Radii k)) (d : ℕ) (w : Point (equal k d) → Point (equal k d))
    (p : Pair (Coord (equal k d))) :=
  3*(onePrice P d p.1 + onePrice P d p.2) +
    ∑ a, penalty d (w (mid p) a) (mid p a) (dif p a) (shift P d p a.1)

lemma point (hP : Admissible P) (hd : 0 < d) (ht : 0 < rate d)
    {w : Point dim → Point dim} (hw : ∀ s a, 0 < w s a) (p : Pair (Coord dim)) :
    let M := model P d (w (mid p)) (mid p)
    Real.log M.det + 3 * (dif p ⬝ᵥ (M⁻¹ *ᵥ dif p)) ≤
      signal P d + k * Real.log 2 + total P d w p := by
  intro M
  let h := (step d)⁻¹ • shift P d p
  let r := dif p - design d (mid p) *ᵥ h
  have hh (a : Coord dim) : r a = dif p a - direction (mid p a) * shift P d p a.1 := by
    have hs : step d ≠ 0 := by unfold step; positivity
    unfold r h
    rw [Pi.sub_apply,mulVec,dotProduct,Finset.sum_eq_single a.1]
    · simp only [design,ite_true,Pi.smul_apply,smul_eq_mul]
      field_simp
    · intro j _ hj
      simp [design,hj]
    · simp
  have hq : r ⬝ᵥ ((diagW (w (mid p)))⁻¹ *ᵥ r) =
      ∑ a, (dif p a - direction (mid p a) * shift P d p a.1)^2 / w (mid p) a^2 := by
    rw [inv_diag (hw _),dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec_diagonal,hh]
    ring
  have hr : (ridge P d).PosDef := ridge_pos (gamma_positive hP hd) ht
  have hb : dif p ⬝ᵥ (M⁻¹ *ᵥ dif p) ≤
      quad (ridge P d) h + r ⬝ᵥ ((diagW (w (mid p)))⁻¹ *ᵥ r) :=
    Regress.woodbury_le (pos_diag (hw _)) hr (design d (mid p)) (dif p) h
  have ha : quad (ridge P d) h ≤ onePrice P d p.1 + onePrice P d p.2 := shift_price hP hd ht _
  have hl := det_bound hP hd ht (hw (mid p)) (mid p)
  rw [hq] at hb
  unfold total penalty
  simp only [Finset.sum_add_distrib,mul_div_assoc,← Finset.mul_sum]
  rw [← Finset.mul_sum] at hl
  unfold M at *
  linarith only [hb,ha,hl]

end BlockMax.UpperMatrix
