-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.UpperMatrix
import all BlockMax.ConditionalDet

@[expose] public section
noncomputable section

open MeasureTheory Matrix Set Filter ProbabilityTheory
namespace BlockMax.UpperMatrix
open MidpointLaw PairLaw MixedReference FixedRate Ridge SliceMoment
variable {k d : ℕ} {P : Set (Radii k)}
local notation "dim" => equal k d
local notation "K" => body P (equal k d)
local notation "uLaw" => uniform (body P (equal k d))
local notation "ν" => pairs (body P (equal k d))

def losses (P : Set (Radii k)) (d : ℕ) (w : Point (equal k d) → Point (equal k d))
    (a : Coord (equal k d)) (p : Pair (Coord (equal k d))) :=
  penalty d (w (mid p) a) (mid p a) (dif p a) (shift P d p a.1)

lemma meas_losses (hP : Admissible P) {w : Point dim → Point dim}
    (hw : Measurable w) (a : Coord dim) : Measurable (losses P d w a) := by
  have hb := Independent.measurable_permitted (m := dim) hP a.1
  have hm : Measurable (mid (ι := Coord dim)) := meas_split.fst
  have ht : Measurable (dif (ι := Coord dim)) := meas_split.snd
  have hu := (measurable_pi_apply a).comp (hw.comp hm)
  have hh := ((hb.comp measurable_fst).sub (hb.comp measurable_snd)).div_const (2:ℝ)
  have hr := ((measurable_pi_apply a).comp ht).sub
    ((measurable_direction.comp ((measurable_pi_apply a).comp hm)).mul hh)
  exact (((hu.pow_const 2).log).add ((measurable_const.mul (hr.pow_const 2)).div
    (hu.pow_const 2))).add (measurable_const.mul (hu.inv.pow_const 2))

lemma meas_price (hP : Admissible P) : Measurable (onePrice P d) := by
  have hr := (continuous_radius (m := dim)).measurable
  exact (measurable_const.mul ((quad_cont _).measurable.comp (hr.sub_const _))).add
    (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
      ((Independent.measurable_permitted hP i).sub ((measurable_pi_apply i).comp hr)).pow_const 2))

lemma integral_total (hP : Admissible P) (h1 : AtOne P) (hd : 0 < d) (ht : 0 < rate d)
    {w : Point dim → Point dim} (hw : Measurable w)
    (hi : ∀ a, Integrable (losses P d w a) ν) :
    Measurable (total P d w) ∧ Integrable (total P d w) ν ∧
    (∫ p, total P d w p ∂ν) ≤ 6 * (k + 2 * (k:ℝ)^3) +
      ∑ a, ∫ p, losses P d w a p ∂ν := by
  let _ := hP.uniform_probability (m := dim) (fun _ => hd)
  have hp := meas_price (d := d) hP
  have hj a (_ : a ∈ Finset.univ) := hi a
  have hf := one_price_int hP h1 hd
  have hq : Integrable (fun p : Pair (Coord dim) => onePrice P d p.1 + onePrice P d p.2) ν :=
    (hf.comp_fst uLaw).add (hf.comp_snd uLaw)
  refine ⟨(measurable_const.mul ((hp.comp measurable_fst).add (hp.comp measurable_snd))).add
    (Finset.measurable_fun_sum _ fun a _ => meas_losses hP hw a),
    (hq.const_mul _).add (integrable_finsetSum _ hj),?_⟩
  change (∫ p, 3*(onePrice P d p.1 + onePrice P d p.2) + ∑ a, losses P d w a p ∂ν) ≤ _
  rw [integral_add (hq.const_mul _) (integrable_finsetSum _ hj),integral_finsetSum _ hj,
    integral_const_mul,pairs,integral_add (hf.comp_fst uLaw) (hf.comp_snd uLaw),
    integral_fun_fst (onePrice P d),integral_fun_snd (onePrice P d),probReal_univ,one_smul]
  exact add_le_add_left (by linarith only [one_price_mean hP h1 hd ht]) _

private lemma tangent {ι : Type} [Fintype ι] [DecidableEq ι] {S : Set (ι → ℝ)}
    (hk : IsCompact S) (hv : 0 < volume S) (h0 : ∀ i, ∫ x, x i ∂uniform S = 0)
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {g : (ι → ℝ) → ℝ} (hi : Integrable g (uniform S))
    {c : ℝ} (h : ∀ x, Real.log M.det + 3 * (x ⬝ᵥ (M⁻¹ *ᵥ x)) ≤ c + g x) :
    Real.log (pivot S).det + Fintype.card ι ≤ c + ∫ x, g x ∂uniform S := by
  let _ := uniform_probability hv hk.measure_lt_top
  have hp := (cov_posDef hk hv).smul (by norm_num : (0:ℝ)<3)
  have hu := ConditionalDet.logdet_tangent hM hp
  rw [quad_integral hk hv h0] at hu
  have hf : Integrable (fun x => x ⬝ᵥ (M⁻¹ *ᵥ x)) (uniform S) := by
    refine CompactMean.integrable (μ := uniform S) hk (Measure.ae_smul_measure (ae_restrict_mem hk.measurableSet) _) ?_
    unfold dotProduct mulVec
    fun_prop
  have he := integral_mono (μ := uniform S)
    (show Integrable (fun x => Real.log M.det + 3 * (x ⬝ᵥ (M⁻¹ *ᵥ x))) _ from
      (integrable_const _).add (hf.const_mul _))
    (show Integrable (fun x => c + g x) _ from (integrable_const _).add hi) h
  rw [integral_add (integrable_const _) (hf.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul,integral_add (integrable_const _) hi,integral_const,probReal_univ,
    one_smul] at he
  unfold pivot
  linarith only [hu,he]

/-- Average the tangent inequality over the midpoint, applying the
pointwise quadratic bound before integrating on each slice. -/
theorem average_pivot (hP : Admissible P) (h1 : AtOne P) (hd : 0 < d) (ht : 0 < rate d)
    {w : Point dim → Point dim} (hw : Measurable w) (hp : ∀ s a, 0 < w s a)
    (hi : ∀ a, Integrable (losses P d w a) ν) :
    pivotMean K + (Fintype.card (Coord dim):ℝ) ≤
      signal P d + k * Real.log 2 + (6 * (k + 2 * (k:ℝ)^3) +
        ∑ a, ∫ p, losses P d w a p ∂ν) := by
  obtain ⟨hm,hf,hb⟩ := integral_total hP h1 hd ht hw hi
  have hk := hP.body_compact dim
  have hv := hP.volume_pos (m := dim) (fun _ => hd)
  let _ := midLaw_probability hk hv
  have hmp : MeasurePreserving PairLaw.join (midLaw K ⊗ₘ kernel hk.measurableSet) ν :=
    ⟨meas_join,join_law hk hv⟩
  have hcomp := hmp.integrable_comp_of_integrable hf
  have hcond := ((Measure.integrable_compProd_iff hcomp.aestronglyMeasurable).mp hcomp).1
  obtain ⟨hg,he⟩ := integral_pairs hk hv hm hf
  refine le_trans ?_ (add_le_add_right hb _)
  rw [he,show pivotMean K = ∫ s, Real.log (pivot (slice K s)).det ∂midLaw K from
    (integral_midLaw hk.measurableSet _).symm]
  have hl : Integrable (fun s => Real.log (pivot (slice K s)).det) (midLaw K) := pivot_integrable hk hv
  have hh : (∫ s, Real.log (pivot (slice K s)).det + (Fintype.card (Coord dim):ℝ) ∂midLaw K) ≤
      (∫ s, (signal P d + k * Real.log 2) +
        (∫ t, total P d w (PairLaw.join (s,t)) ∂uniform (slice K s)) ∂midLaw K) := by
    apply integral_mono_ae (hl.add (integrable_const _)) ((integrable_const _).add hg)
    filter_upwards [ae_slice_volume hk.measurableSet,hcond] with s hs hj
    apply tangent (isCompact_slice hk s) hs.1 (centered hk.measurableSet s)
      (pos_model hP hd ht (hp s) s) (g := fun t => total P d w (PairLaw.join (s,t))) hj
    intro t
    have hx := point hP hd ht hp (PairLaw.join (s,t))
    dsimp only at hx
    rw [show mid (PairLaw.join (s,t)) = s from congrArg Prod.fst (split_join (s,t)),
      show dif (PairLaw.join (s,t)) = t from congrArg Prod.snd (split_join (s,t))] at hx
    exact hx
  rw [integral_add hl (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_add (integrable_const _) hg,integral_const,probReal_univ,one_smul] at hh
  exact hh

end BlockMax.UpperMatrix
