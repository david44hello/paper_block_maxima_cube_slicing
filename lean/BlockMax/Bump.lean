-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory
namespace BlockMax.Bump

private lemma integral_affine_rescale (h : ℝ) (hh : 0 < h) (f : ℝ → ℝ) :
    (∫ x : ℝ, f ((1 - x) / h)) = h * (∫ t : ℝ, f t) := by
  calc
    (∫ x : ℝ, f ((1 - x) / h)) =
        ∫ x : ℝ, f ((1 + x) / h) := by
      simpa only [sub_eq_add_neg] using
        (integral_neg_eq_self (f := fun x : ℝ => f ((1 + x) / h))
          (volume : Measure ℝ))
    _ = ∫ x : ℝ, f (x / h) :=
      integral_add_left_eq_self (1 : ℝ) (f := fun x : ℝ => f (x / h))
    _ = ∫ x : ℝ, f (h⁻¹ * x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      congr 1
      ring
    _ = h * (∫ t : ℝ, f t) := by
      rw [Measure.integral_comp_mul_left]
      simp [abs_of_pos hh, smul_eq_mul]

private lemma integrable_of_vanishes_outside_Icc (f : ℝ → ℝ)
    (hf : Continuous f)
    (hz : ∀ x ∉ Set.Icc (1 : ℝ) 2, f x = 0) :
    Integrable f := by
  have hcompact : HasCompactSupport f := by
    change IsCompact (closure (Function.support f))
    refine (isCompact_Icc : IsCompact (Set.Icc (1 : ℝ) 2)).of_isClosed_subset
      isClosed_closure ?_
    apply closure_minimal ?_ isClosed_Icc
    intro x hx
    by_contra hx'
    exact hx (hz x hx')
  exact hf.integrable_of_hasCompactSupport hcompact

private lemma ramp_integrand_eq {b d h : ℝ} (hh : 0 < h)
    (hsmall : h ≤ 1 / 16) (hb' : |b - 1| ≤ h / 4)
    (hd' : |d - 1| ≤ h / 4) (χ : ℝ → ℝ)
    (hs : ∀ x ∉ Set.Icc (1 : ℝ) 2, χ x = 0) (x : ℝ) :
    χ ((1 - x) / h) *
        max ((b + d) / 2 - max |x| |(b - d) / 2|) 0 / (b * d) =
      χ ((1 - x) / h) *
        ((b + d - 2) / 2 + h * ((1 - x) / h)) / (b * d) := by
  by_cases ht : (1 - x) / h ∈ Set.Icc (1 : ℝ) 2
  · have htlo : (1 : ℝ) * h ≤ 1 - x :=
      (le_div_iff₀ hh).mp ht.1
    have hthi : 1 - x ≤ (2 : ℝ) * h :=
      (div_le_iff₀ hh).mp ht.2
    have hxlo : 1 - 2 * h ≤ x := by linarith
    have hxhi : x ≤ 1 - h := by linarith
    rcases abs_le.mp hb' with ⟨hblo, hbhi⟩
    rcases abs_le.mp hd' with ⟨hdlo, hdhi⟩
    have hxnonneg : 0 ≤ x := by linarith
    have hdelta : |(b - d) / 2| ≤ x := by
      rw [abs_le]
      constructor <;> linarith
    have hramp : 0 ≤ (b + d) / 2 - x := by
      linarith
    rw [abs_of_nonneg hxnonneg, max_eq_left hdelta, max_eq_left hramp]
    have halg :
        (b + d) / 2 - x =
          (b + d - 2) / 2 + h * ((1 - x) / h) := by
      field_simp [ne_of_gt hh]; ring
    rw [halg]
  · simp [hs _ ht]

/-- The central midpoint ramp gives this averaged probability after rescaling a continuous bump. -/
theorem ramp {b d h : ℝ} (_hb : 0 < b) (_hd : 0 < d) (hh : 0 < h) (hsmall : h ≤ 1/16)
    (hb' : |b-1| ≤ h/4) (hd' : |d-1| ≤ h/4) (χ : ℝ → ℝ) (hc : Continuous χ)
    (hs : ∀ x ∉ Set.Icc (1:ℝ) 2, χ x = 0) :
    (∫ x : ℝ, χ ((1-x)/h) * max ((b+d)/2 - max |x| |(b-d)/2|) 0 / (b*d)) =
    (h^2 * (∫ t, t * χ t) + h * (∫ t, χ t) * (b+d-2)/2)/(b*d) := by
  have hχ : Integrable χ :=
    integrable_of_vanishes_outside_Icc χ hc hs
  have htχ : Integrable (fun t : ℝ => t * χ t) :=
    integrable_of_vanishes_outside_Icc
      (fun t : ℝ => t * χ t) (continuous_id.mul hc) (by
        intro t ht
        simp [hs t ht])
  have hsplit (t : ℝ) :
      χ t * ((b + d - 2) / 2 + h * t) / (b * d) =
        ((b + d - 2) / 2 / (b * d)) * χ t +
          (h / (b * d)) * (t * χ t) := by
    ring
  calc
    (∫ x : ℝ,
        χ ((1 - x) / h) *
          max ((b + d) / 2 - max |x| |(b - d) / 2|) 0 / (b * d)) =
        ∫ x : ℝ,
          χ ((1 - x) / h) *
            ((b + d - 2) / 2 + h * ((1 - x) / h)) / (b * d) := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact ramp_integrand_eq hh hsmall hb' hd' χ hs x
    _ = h * (∫ t : ℝ,
          χ t * ((b + d - 2) / 2 + h * t) / (b * d)) :=
      integral_affine_rescale h hh
        (fun t : ℝ => χ t * ((b + d - 2) / 2 + h * t) / (b * d))
    _ = (h ^ 2 * (∫ t, t * χ t) +
          h * (∫ t, χ t) * (b + d - 2) / 2) / (b * d) := by
      simp_rw [hsplit]
      rw [integral_add (hχ.const_mul _) (htχ.const_mul _)]
      rw [integral_const_mul, integral_const_mul]
      ring

end BlockMax.Bump
