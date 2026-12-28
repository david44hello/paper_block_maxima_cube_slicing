-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.MixedReference
public import BlockMax.ScalarMean

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal
namespace BlockMax.MixedReference
open PairLaw LocationMix TriangleCost
variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ} {a : ℝ}
local notation "μ" => uniform (body P m)

def unitCost (a b : ℝ) := (b-1)/2 + 40 * (b-1)^2 + 20 * a^2 * (1+Real.log (3/a))

def allowance (a b c : ℝ) := 1/2 + unitCost a b + unitCost a c

lemma cost_lower (ha : 0 < a) {r : ℝ} (hr : a ≤ r) (x : ℝ) :
    Real.log a ≤ cost a r x ∧ cost a r x ≤ 2*r - Real.log a := by
  have hl := Real.log_le_log ha hr
  have hu := Real.log_le_log ha (le_max_left a (r-|x|))
  have hv := Real.log_le_log (ha.trans_le (le_max_left a (r-|x|)))
    (max_le hr (sub_le_self r (abs_nonneg _)))
  unfold cost
  constructor <;> linarith only [hl,hu,hv,Real.log_le_self (ha.le.trans hr)]

private theorem scalar_bound (ha : 0 < a) (ha' : a ≤ 1/4)
    {b c u : ℝ} (hb : 0 < b) (hc : 0 < c) (hu : u ∈ Icc (1:ℝ) 2) :
    0 ≤ allowance a b c - Real.log a ∧
    (∫⁻ x, ENNReal.ofReal (Scalar.f b c x) * ENNReal.ofReal
      (cost a (Scalar.R b c + a*u) x - Real.log a)) ≤
      ENNReal.ofReal (allowance a b c - Real.log a) := by
  let r := Scalar.R b c + a*u
  have hr : Scalar.R b c + a ≤ r := add_le_add le_rfl (le_mul_of_one_le_right ha.le hu.1)
  have hr' : r ≤ Scalar.R b c + 2*a := by
    unfold r
    linarith only [mul_le_mul_of_nonneg_left hu.2 ha.le]
  have h0 : a ≤ r := le_trans (le_add_of_nonneg_left (by unfold Scalar.R; positivity)) hr
  let F := fun x => Scalar.f b c x * (cost a r x - Real.log a)
  have hn : 0 ≤ᵐ[volume] F := ae_of_all _ fun x => mul_nonneg (Scalar.f_nonneg hb hc x)
    (sub_nonneg.mpr (cost_lower ha h0 x).1)
  have hi := integrable_f_mul_cost ha r b c
  have hj := (Scalar.integrable_trapezoid hb hc).1.mul_const (Real.log a)
  have hF : Integrable F := by unfold F; simp_rw [mul_sub]; exact hi.sub hj
  have he : (∫ x, F x) ≤ allowance a b c - Real.log a := by
    unfold F
    simp_rw [mul_sub]
    rw [integral_sub hi hj,integral_mul_const,(Scalar.trapezoid hb hc).1,one_mul]
    unfold allowance unitCost
    linarith only [integral_cost_le ha ha' hb hc hr hr']
  refine ⟨(integral_nonneg_of_ae hn).trans he,le_trans ?_ (ENNReal.ofReal_le_ofReal he)⟩
  rw [ofReal_integral_eq_lintegral_ofReal hF hn]
  exact le_of_eq (lintegral_congr fun x =>
    (ENNReal.ofReal_mul (Scalar.f_nonneg hb hc x)).symm)

theorem unit_cost_integrable (hP : Admissible P) (hm : ∀ i, 0 < m i) (i : Fin k) (a : ℝ) :
    Integrable (fun x => unitCost a (permitted P i x)) μ := by
  let _ := hP.uniform_probability hm
  have h := (hP.permitted_memLp hm i).sub (memLp_const (1:ℝ))
  exact (((h.integrable one_le_two).div_const 2).add (h.integrable_sq.const_mul 40)).add
    (integrable_const _)

theorem scalar_integrable (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (ha : 0 < a) (t : Coord m) : Integrable (scalarScore P a t) (experiment P m) := by
  let _ := hP.uniform_probability hm
  let _ : IsProbabilityMeasure (pairs (body P m)) := by unfold pairs; infer_instance
  let _ : IsProbabilityMeasure (experiment P m) := by unfold experiment; infer_instance
  obtain ⟨B,hB⟩ := hP.upper t.1
  have hme : Measurable (scalarScore P a t) := by
    have h := measurable_center hP m
    unfold scalarScore cost mid
    fun_prop
  refine Integrable.of_bound hme.aestronglyMeasurable
    (2 * |B| + 4*a + |Real.log a|) ?_
  have hxy : ∀ᵐ p ∂pairs (body P m), p.1 ∈ body P m ∧ p.2 ∈ body P m :=
    (Measure.quasiMeasurePreserving_fst.ae (hP.ae_body m)).and
      (Measure.quasiMeasurePreserving_snd.ae (hP.ae_body m))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hxy,
    Measure.quasiMeasurePreserving_snd.ae (LocationMix.support k)] with z hz hu
  have hc := (abs_nonneg _).trans (midpoint_le hP (x := z.1) hz.1 hz.2 t)
  have hd (x : Point m) (hx : x ∈ body P m) : permitted P t.1 x ≤ B := by
    simpa [permitted] using hB _ (hP.width_mem (show radius x ∈ P from hx) t.1)
  have hb : center P z.1 t.1 ≤ B := by
    unfold center Scalar.R
    linarith only [hd _ hz.1,hd _ hz.2]
  obtain ⟨hl,hh⟩ := cost_lower ha (r := center P z.1 t.1 + a*z.2 t.1)
    (by linarith [le_mul_of_one_le_right ha.le (show 1 ≤ z.2 t.1 from hu.1 _)]) (mid z.1 t)
  have h2 : z.2 t.1 ≤ 2 := hu.2 _
  rw [scalarScore,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h2 ha.le,le_abs_self B,
    abs_nonneg B,le_abs_self (Real.log a),neg_le_abs (Real.log a)]


theorem fixed_offset (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (ha : 0 < a) (ha' : a ≤ 1/4) (i : Fin k) (c : Fin (m i))
    {y : Radii k} (hy : y ∈ Icc 1 (fun _ => 2))
    (hi : Integrable (fun p => scalarScore P a ⟨i,c⟩ (p,y)) (pairs (body P m))) :
    (∫ p, scalarScore P a ⟨i,c⟩ (p,y) ∂pairs (body P m)) ≤
      1/2 + 2 * ∫ x, unitCost a (permitted P i x) ∂μ := by
  let _ := hP.uniform_probability hm
  let _ : IsProbabilityMeasure (pairs (body P m)) := by unfold pairs; infer_instance
  let A := fun p : Raw m => scalarScore P a ⟨i,c⟩ (p,y)
  let U := fun x : Point m => unitCost a (permitted P i x)
  let B := fun p : Raw m => allowance a (permitted P i p.1) (permitted P i p.2)
  have hu : Integrable U μ := unit_cost_integrable hP hm i a
  have hB : Integrable B (pairs (body P m)) :=
    ((integrable_const (1/2:ℝ)).add (hu.comp_fst μ)).add (hu.comp_snd μ)
  have hb : (∫ p, B p ∂pairs (body P m)) = 1/2 + 2 * ∫ x, U x ∂μ := by
    change (∫ p, 1/2 + U p.1 + U p.2 ∂(μ).prod μ) = _
    have hj : Integrable (fun p => (1/2:ℝ) + U p.1) ((μ).prod μ) :=
      (integrable_const _).add (hu.comp_fst μ)
    rw [integral_add hj (hu.comp_snd μ),integral_add (integrable_const _) (hu.comp_fst μ),
      integral_const,integral_fun_fst U,integral_fun_snd U,probReal_univ,probReal_univ,
      one_smul,one_smul,two_mul,add_assoc]
  have hpos : ∀ᵐ p ∂pairs (body P m), 0 < permitted P i p.1 ∧ 0 < permitted P i p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (Independent.ae_permitted_pos hP (hm i))).and
      (Measure.quasiMeasurePreserving_snd.ae (Independent.ae_permitted_pos hP (hm i)))
  have hA0 : ∀ᵐ p ∂pairs (body P m), 0 ≤ A p - Real.log a := by
    filter_upwards [hpos] with p h
    apply sub_nonneg.mpr
    exact (cost_lower ha (le_trans (le_mul_of_one_le_right ha.le (hy.1 i))
      (le_add_of_nonneg_left (show 0 ≤ center P p i by
        unfold center Scalar.R
        have h₁ := h.1
        have h₂ := h.2
        positivity))) _).1
  have hy' : y i ∈ Icc (1:ℝ) 2 := ⟨hy.1 i,hy.2 i⟩
  have hB0 : ∀ᵐ p ∂pairs (body P m), 0 ≤ B p - Real.log a :=
    hpos.mono fun _ h => (scalar_bound ha ha' h.1 h.2 hy').1
  let G := fun z : ℝ × ℝ × ℝ => ENNReal.ofReal
    (cost a (Scalar.R z.1 z.2.1 + a*y i) z.2.2 - Real.log a)
  have hG : Measurable G := by unfold G cost Scalar.R; fun_prop
  have he : (∫⁻ p, ENNReal.ofReal (A p - Real.log a) ∂pairs (body P m)) ≤
      ∫⁻ p, ENNReal.ofReal (B p - Real.log a) ∂pairs (body P m) := by
    refine le_trans (le_of_eq (ScalarMean.lintegral_midpoint hP hm i c hG)) ?_
    refine lintegral_mono_ae ?_
    filter_upwards [hpos] with p h
    exact (scalar_bound ha ha' h.1 h.2 hy').2
  change Integrable A (pairs (body P m)) at hi
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun p => A p - Real.log a)
        (hi.sub (integrable_const _)) hA0,
      ← ofReal_integral_eq_lintegral_ofReal (f := fun p => B p - Real.log a)
        (hB.sub (integrable_const _)) hB0,
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hB0)] at he
  simp only [integral_sub hi (integrable_const _),
    integral_sub hB (integrable_const _),hb] at he
  change (∫ p, A p ∂pairs (body P m)) ≤ 1/2 + 2 * ∫ x, U x ∂μ
  linarith only [he]

theorem scalar_bound_avg (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (ha : 0 < a) (ha' : a ≤ 1/4) (i : Fin k) (c : Fin (m i)) :
    (∫ z, scalarScore P a ⟨i,c⟩ z ∂experiment P m) ≤
      1/2 + 2 * ∫ x, unitCost a (permitted P i x) ∂μ := by
  let _ := hP.uniform_probability hm
  let _ : IsProbabilityMeasure (pairs (body P m)) := by unfold pairs; infer_instance
  have hi : Integrable (scalarScore P a ⟨i,c⟩) ((pairs (body P m)).prod (offsets k)) :=
    scalar_integrable hP hm ha _
  rw [experiment,integral_prod_symm _ hi]
  refine le_trans (integral_mono_ae hi.integral_prod_right (integrable_const
    (1/2 + 2 * ∫ x, unitCost a (permitted P i x) ∂μ)) ?_) (by simp)
  filter_upwards [LocationMix.support k,hi.prod_left_ae] with y hy hj
  exact fixed_offset hP hm ha ha' i c hy hj

end BlockMax.MixedReference
