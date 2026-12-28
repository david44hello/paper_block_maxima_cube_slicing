-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.LocationMix

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal
namespace BlockMax.EntropyTest

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

/-- A signed integral lower bound can be carried through nonnegative
integrals without first proving that the upper bound is integrable. -/
theorem compare {f : X → ℝ} {g : X → ℝ≥0∞} (hi : Integrable f μ)
    (h : ∀ᵐ x ∂μ, ENNReal.ofReal (f x) ≤ g x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, g x ∂μ := by
  have hj : Integrable (fun x => max (f x) 0) μ := hi.sup (integrable_zero _ _ _)
  refine (ENNReal.ofReal_le_ofReal (integral_mono hi hj (fun _ => le_max_left _ _))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ fun _ => le_max_right _ _)]
  exact lintegral_mono_ae (h.mono fun _ hx => by simpa using hx)

def test (p c : ℝ) : ℝ≥0∞ :=
  if 0 < p then ENNReal.ofReal (-Real.log p + c) else ⊤

lemma pointwise {q : ℝ} (hq : 0 ≤ q) (p c L : ℝ) :
    ENNReal.ofReal (q*L - q*Real.log q) ≤ ENNReal.ofReal q * test p c +
      ENNReal.ofReal p * ENNReal.ofReal (Real.exp (L-c)) := by
  rcases hq.eq_or_lt with hz|hp
  · simp [← hz]
  unfold test
  split
  · rename_i hp'
    rw [← ENNReal.ofReal_mul hp.le,← ENNReal.ofReal_mul hp'.le]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    have hu := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (L - c + Real.log p - Real.log q)) hp.le
    rw [Real.exp_sub,Real.exp_add,Real.exp_log hp',Real.exp_log hp,
      mul_div_cancel₀ _ hp.ne'] at hu
    linarith only [hu,hp]
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne',top_add]
    exact le_top

theorem layer {q : X → ℝ} (hi : Integrable q μ) (h1 : ∫ x,q x ∂μ = 1)
    (hn : ∀ x, 0 ≤ q x) (hl : Integrable (fun x => q x * Real.log (q x)) μ)
    {h : ℝ} (he : h ≤ -(∫ x, q x * Real.log (q x) ∂μ))
    (p c : X → ℝ) (hp : Measurable p) (hc : Measurable c) (L : ℝ) :
    ENNReal.ofReal (L+h) ≤
      (∫⁻ x, ENNReal.ofReal (q x) * test (p x) (c x) ∂μ) +
      ∫⁻ x, ENNReal.ofReal (p x) * ENNReal.ofReal (Real.exp (L-c x)) ∂μ := by
  let f := fun x => q x*L-q x*Real.log (q x)
  have hf : Integrable f μ := (hi.mul_const _).sub hl
  have hh : L+h ≤ ∫ x, f x ∂μ := by
    unfold f
    rw [integral_sub (hi.mul_const _) hl,integral_mul_const,h1,one_mul]
    linarith only [he]
  refine (ENNReal.ofReal_le_ofReal hh).trans ?_
  refine le_trans (compare hf (ae_of_all _ fun x => pointwise (hn x) (p x) (c x) L)) ?_
  exact le_of_eq (lintegral_add_right _ (hp.ennreal_ofReal.mul
    ((measurable_const.sub hc).exp.ennreal_ofReal)) )

end BlockMax.EntropyTest
