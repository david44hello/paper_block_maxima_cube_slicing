-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.MixedReference
public import BlockMax.Ridge
public import BlockMax.FixedMoments
public import BlockMax.FixedRate

@[expose] public section
noncomputable section

open MeasureTheory Matrix Set Filter
open scoped Real
namespace BlockMax.MixedReference
open Ridge FixedRate LocationMix PairLaw
variable {k d : ℕ} {P : Set (Radii k)}
local notation "m" => equal k d
local notation "ν" => uniform (body P (equal k d))

def ridge (P : Set (Radii k)) (d : ℕ) := 1 + rate d • gamma P d
def origin (P : Set (Radii k)) (d : ℕ) := (step d)⁻¹ • average P d

def widthVector (P : Set (Radii k)) {n : Fin k → ℕ} (x : Point n) : Radii k :=
  fun i => permitted P i x

def onePrice (P : Set (Radii k)) (d : ℕ) (x : Point (equal k d)) :=
  rate d * quad (ridge P d) (radius x - average P d) +
    rate d * ∑ i, (permitted P i x - radius x i)^2

lemma one_price (hP : Admissible P) (hd : 0 < d) (ht : 0 < rate d)
    (x : Point m) :
    quad (ridge P d) (widthVector P x - average P d) * rate d ≤ 2 * onePrice P d x := by
  have hG := gamma_positive hP hd
  have hM : (ridge P d).PosDef := ridge_pos hG ht
  have hh := Ridge.add_le hM (widthVector P x - radius x) (radius x - average P d)
  rw [sub_add_sub_cancel] at hh
  have hbd : quad (ridge P d) (widthVector P x - radius x) ≤
      ∑ i, (permitted P i x - radius x i)^2 := ridge_le hG ht _
  unfold onePrice
  linarith only [mul_le_mul_of_nonneg_right hh ht.le,mul_le_mul_of_nonneg_right hbd ht.le]

def qcost (P : Set (Radii k)) (d : ℕ) (z : Trial (equal k d)) :=
  quad (ridge P d) (location P (step d) z.1 + z.2 - origin P d)

lemma shift_cost (hP : Admissible P) (hd : 0 < d) (ht : 0 < rate d)
    (z : Trial m) (hu : z.2 ∈ Icc 1 (fun _ => 2)) :
    qcost P d z ≤ 2 * (onePrice P d z.1.1 + onePrice P d z.1.2) + 8*k := by
  have hG := gamma_positive hP hd
  have hM : (ridge P d).PosDef := ridge_pos hG ht
  let X := widthVector P z.1.1 - average P d
  let Y := widthVector P z.1.2 - average P d
  let a := (step d)⁻¹
  have he : location P (step d) z.1 + z.2 - origin P d =
      (a/2) • (X+Y) + z.2 := by
    ext i
    simp only [location,center,Scalar.R,X,Y,a,widthVector,origin,Pi.sub_apply,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
    ring
  have ho : quad (ridge P d) z.2 ≤ 4*k := by
    refine (ridge_le hG ht z.2).trans ?_
    calc
      _ ≤ ∑ _ : Fin k, (4:ℝ) := Finset.sum_le_sum fun i _ => by
        have h : (1:ℝ) ≤ z.2 i := hu.1 i
        have h' : z.2 i ≤ 2 := hu.2 i
        nlinarith
      _ = _ := by simp [mul_comm]
  rw [qcost,he]
  refine (Ridge.add_le hM _ _).trans ?_
  rw [Ridge.smul,div_pow,show a^2 = rate d from step_sq_inv ht]
  have h₁ : quad (ridge P d) X * rate d ≤ 2 * onePrice P d z.1.1 := one_price hP hd ht _
  have h₂ : quad (ridge P d) Y * rate d ≤ 2 * onePrice P d z.1.2 := one_price hP hd ht _
  linarith only [ho,h₁,h₂,mul_le_mul_of_nonneg_left (Ridge.add_le hM X Y) ht.le]

lemma one_price_int (hP : Admissible P) (h1 : AtOne P) (hd : 0 < d) :
    Integrable (onePrice P d) ν := by
  have hm : ∀ i, 0 < m i := fun _ => hd
  let _ := hP.uniform_probability hm
  have he : Continuous (fun x : Point m => quad (ridge P d) (radius x - average P d)) :=
    (quad_cont _).comp (continuous_radius.sub continuous_const)
  exact (((hP.continuous_l2 hm he).integrable one_le_two).const_mul _).add
    ((integrable_finsetSum _ (fun i _ => FixedMoments.integrable_gap_pow hP h1 i 2)).const_mul _)

lemma one_price_mean (hP : Admissible P) (h1 : AtOne P) (hd : 0 < d)
    (ht : 0 < rate d) :
    (∫ x, onePrice P d x ∂ν) ≤ (k:ℝ) + 2 * k ^ 3 := by
  have hm : ∀ i, 0 < m i := fun _ => hd
  let _ := hP.uniform_probability hm
  have he : Continuous (fun x : Point m => quad (ridge P d) (radius x - average P d)) :=
    (quad_cont _).comp (continuous_radius.sub continuous_const)
  have hi (i : Fin k) (_ : i ∈ Finset.univ) := FixedMoments.integrable_gap_pow (d := d) hP h1 i 2
  unfold onePrice
  rw [integral_add (((hP.continuous_l2 hm he).integrable one_le_two).const_mul _)
    ((integrable_finsetSum _ hi).const_mul _),integral_const_mul,integral_const_mul,
    integral_finsetSum _ hi,Finset.mul_sum]
  apply add_le_add (mean_le hP hd ht)
  calc
    _ ≤ ∑ _i : Fin k, 2*(k:ℝ)^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hh := mul_le_mul_of_nonneg_left (FixedMoments.gap_sq_le hP h1 hd i) ht.le
      refine hh.trans ((mul_le_mul_of_nonneg_right (rate_le d) (by positivity)).trans_eq ?_)
      rw [mul_div_cancel₀ _ (by positivity)]
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring


def baseline (P : Set (Radii k)) (d : ℕ) :=
  signal P d / 2 + k * Real.log (Real.sqrt (2 * π))

theorem gaussian_avg (hP : Admissible P) (h1 : AtOne P) (hd : 0 < d)
    (ht : 0 < rate d) :
    Integrable (gaussianScore P (step d) (ridge P d) (origin P d)) (experiment P m) ∧
    (∫ z, gaussianScore P (step d) (ridge P d) (origin P d) z ∂experiment P m) ≤
      baseline P d + (6*k + 4*(k:ℝ)^3) := by
  let _ := hP.uniform_probability (show ∀ i, 0 < m i from fun _ => hd)
  let _ : IsProbabilityMeasure (pairs (body P m)) := by unfold pairs; infer_instance
  let _ : IsProbabilityMeasure (experiment P m) := by unfold experiment; infer_instance
  let T := onePrice P d
  let L := fun z : Trial m => 2*(T z.1.1+T z.1.2)+8*k
  have hi : Integrable T ν := one_price_int hP h1 hd
  have hp : Integrable (fun p : Raw m => T p.1 + T p.2) (pairs (body P m)) :=
    (hi.comp_fst ν).add (hi.comp_snd ν)
  have hj : Integrable (fun z : Trial m => T z.1.1 + T z.1.2) (experiment P m) :=
    hp.comp_fst (offsets k)
  have hl : Integrable L (experiment P m) := (hj.const_mul _).add (integrable_const _)
  have hm : Measurable (qcost P d) := (quad_cont (ridge P d)).measurable.comp
    ((((measurable_location hP m (step d)).comp measurable_fst).add measurable_snd).sub_const _)
  have hb : ∀ᵐ z ∂experiment P m, qcost P d z ≤ L z :=
    (Measure.quasiMeasurePreserving_snd.ae (LocationMix.support k)).mono
      fun z hu => shift_cost hP hd ht z hu
  have hq : Integrable (qcost P d) (experiment P m) := by
    refine hl.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hb] with z hz
    have hn : 0 ≤ qcost P d z := nn (ridge_pos (gamma_positive hP hd) ht) _
    exact (Real.norm_of_nonneg hn).le.trans hz
  have he : gaussianScore P (step d) (ridge P d) (origin P d) =
      (fun z : Trial m => baseline P d + (1/2)*qcost P d z) := by
    funext z
    change baseline P d - (-(1/2))*qcost P d z = _
    ring
  have hc : (∫ z, L z ∂experiment P m) = 4 * (∫ x, T x ∂ν) + 8*k := by
    unfold L
    rw [integral_add (hj.const_mul _) (integrable_const _),integral_const,
      probReal_univ,one_smul,integral_const_mul,experiment,
      integral_fun_fst (fun p : Raw m => T p.1 + T p.2),probReal_univ,one_smul,pairs,
      integral_add (hi.comp_fst ν) (hi.comp_snd ν),integral_fun_fst T,integral_fun_snd T,
      probReal_univ,one_smul]
    ring
  rw [he]
  refine ⟨(integrable_const _).add (hq.const_mul _),?_⟩
  rw [integral_add (integrable_const _) (hq.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul]
  have hv : (∫ x, T x ∂ν) ≤ (k:ℝ) + 2*k^3 := one_price_mean hP h1 hd ht
  linarith only [integral_mono_ae hq hl hb,hc,hv]

end BlockMax.MixedReference
