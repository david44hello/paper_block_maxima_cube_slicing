-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

noncomputable section

namespace BlockMax.Score

/-- Bounds for the central symbol probability, its linear coefficient,
and the remainder after subtracting its affine approximation. -/
theorem central_symbol_probability_estimate
    {b b' δ h B A : ℝ}
    (hb : |b - 1| ≤ δ) (hb' : |b' - 1| ≤ δ)
    (hδ : δ ≤ h / 4) (hh : 0 < h) (hh₁ : h ≤ 1 / 16)
    (hB : 0 < B) (hB₁ : B ≤ 1)
    (hBA : B ≤ A) (hAB : A ≤ 2 * B) :
    let F := b + b' - 2
    let P := (h ^ 2 + (h ^ 2 * A + h * B * F / 2) / (b * b')) / 4
    h ^ 2 / 4 ≤ P ∧
      P ≤ 2 * h ^ 2 ∧
      h * B / 16 ≤ h / 4 * (B / 2 - h * A) ∧
      |P - h ^ 2 * (1 + A) / 4 - h / 4 * (B / 2 - h * A) * F| ≤
        8 * h * δ * (|b - 1| + |b' - 1|) := by
  intro F P
  let S := |b - 1| + |b' - 1|
  have hδ₀ : 0 ≤ δ := (abs_nonneg _).trans hb
  have hδ₁ : δ ≤ 1 := by
    linarith only [hδ, hh₁]
  have hS₀ : 0 ≤ S :=
    add_nonneg (abs_nonneg (b - 1)) (abs_nonneg (b' - 1))
  have hS : S ≤ 2 * δ := by
    dsimp only [S]
    linarith only [hb, hb']
  have hF : |F| ≤ S := by
    have hsplit : F = (b - 1) + (b' - 1) := by
      dsimp only [F]
      ring
    rw [hsplit]
    exact abs_add_le _ _
  have hFh : |F| ≤ 2 * h := by
    linarith only [hF, hS, hδ, hh]
  have hprod : |(b - 1) * (b' - 1)| ≤ δ * S := by
    have hb'S : |b' - 1| ≤ S :=
      le_add_of_nonneg_left (abs_nonneg (b - 1))
    rw [abs_mul]
    exact mul_le_mul hb hb'S (abs_nonneg _) hδ₀
  have hden : |b * b' - 1| ≤ 4 * δ := by
    have hexpand : b * b' - 1 = F + (b - 1) * (b' - 1) := by
      dsimp only [F]
      ring
    calc
      |b * b' - 1| = |F + (b - 1) * (b' - 1)| := by rw [hexpand]
      _ ≤ |F| + |(b - 1) * (b' - 1)| := abs_add_le _ _
      _ ≤ S + δ * S := add_le_add hF hprod
      _ ≤ S + 1 * S :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hδ₁ hS₀)
      _ ≤ 4 * δ := by linarith only [hS]
  have hdenLower : 1 / 2 ≤ b * b' := by
    linarith only [(abs_le.mp hden).1, hδ, hh₁]
  have hdenPos : 0 < b * b' := by
    linarith only [hdenLower]
  have hA₀ : 0 ≤ A := hB.le.trans hBA
  have hA₂ : A ≤ 2 := by
    linarith only [hAB, hB₁]
  have hterm : |h * B * F / 2| ≤ h ^ 2 * B := by
    calc
      |h * B * F / 2| = h * B * |F| / 2 := by
        rw [abs_div, abs_mul, abs_of_pos (mul_pos hh hB),
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ h * B * (2 * h) / 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hFh (mul_pos hh hB).le) (by norm_num)
      _ = h ^ 2 * B := by ring
  have hnumLower : 0 ≤ h ^ 2 * A + h * B * F / 2 := by
    linarith only [(abs_le.mp hterm).1,
      mul_le_mul_of_nonneg_left hBA (sq_nonneg h)]
  have hnumUpper : h ^ 2 * A + h * B * F / 2 ≤ 3 * h ^ 2 := by
    linarith only [(abs_le.mp hterm).2,
      mul_le_mul_of_nonneg_left hA₂ (sq_nonneg h),
      mul_le_mul_of_nonneg_left hB₁ (sq_nonneg h)]
  have hquotLower : 0 ≤ (h ^ 2 * A + h * B * F / 2) / (b * b') :=
    div_nonneg hnumLower hdenPos.le
  have hquotUpper :
      (h ^ 2 * A + h * B * F / 2) / (b * b') ≤ 6 * h ^ 2 := by
    apply (div_le_iff₀ hdenPos).2
    calc
      h ^ 2 * A + h * B * F / 2 ≤ 3 * h ^ 2 := hnumUpper
      _ = 6 * h ^ 2 * (1 / 2) := by ring
      _ ≤ 6 * h ^ 2 * (b * b') :=
        mul_le_mul_of_nonneg_left hdenLower (by positivity)
  have hhA : h * A ≤ B / 4 := by
    calc
      h * A ≤ (1 / 16) * (2 * B) :=
        mul_le_mul hh₁ hAB hA₀ (by norm_num)
      _ ≤ B / 4 := by linarith only [hB]
  have hcoeff : B / 4 ≤ B / 2 - h * A := by
    linarith only [hhA]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [P]
    exact div_le_div_of_nonneg_right
      (le_add_of_nonneg_right hquotLower) (by norm_num)
  · calc
      P ≤ (h ^ 2 + 6 * h ^ 2) / 4 := by
        dsimp only [P]
        exact div_le_div_of_nonneg_right
          (add_le_add le_rfl hquotUpper) (by norm_num)
      _ ≤ 2 * h ^ 2 := by linarith only [sq_nonneg h]
  · calc
      h * B / 16 = h / 4 * (B / 4) := by ring
      _ ≤ h / 4 * (B / 2 - h * A) :=
        mul_le_mul_of_nonneg_left hcoeff (by positivity)
  · have hhAabs : |h * A| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hh.le hA₀)]
      linarith only [hhA, hB₁]
    have hcoeffAbs : |B / 2 - h * A| ≤ 1 := by
      have hcoeffNonneg : 0 ≤ B / 2 - h * A := by
        linarith only [hcoeff, hB]
      rw [abs_of_nonneg hcoeffNonneg]
      linarith only [hB₁, mul_nonneg hh.le hA₀]
    have hquad : |h * A * ((b - 1) * (b' - 1))| ≤ δ * S := by
      rw [abs_mul]
      calc
        |h * A| * |(b - 1) * (b' - 1)| ≤ 1 * (δ * S) :=
          mul_le_mul hhAabs hprod (abs_nonneg _) zero_le_one
        _ = δ * S := one_mul _
    have hlinear : |(B / 2 - h * A) * F| ≤ S := by
      rw [abs_mul]
      calc
        |B / 2 - h * A| * |F| ≤ 1 * S :=
          mul_le_mul hcoeffAbs hF (abs_nonneg _) zero_le_one
        _ = S := one_mul _
    have hmixed :
        |(B / 2 - h * A) * F * (b * b' - 1)| ≤ S * (4 * δ) := by
      rw [abs_mul]
      exact mul_le_mul hlinear hden (abs_nonneg _) hS₀
    let T := h * A * ((b - 1) * (b' - 1)) +
      (B / 2 - h * A) * F * (b * b' - 1)
    have hT : |T| ≤ 8 * δ * S := by
      calc
        |T| ≤ |h * A * ((b - 1) * (b' - 1))| +
            |(B / 2 - h * A) * F * (b * b' - 1)| :=
          abs_add_le _ _
        _ ≤ δ * S + S * (4 * δ) := add_le_add hquad hmixed
        _ = 5 * δ * S := by ring
        _ ≤ 8 * δ * S :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) hδ₀) hS₀
    let R := P - h ^ 2 * (1 + A) / 4 - h / 4 * (B / 2 - h * A) * F
    have hP :
        P * 4 * (b * b') =
          h ^ 2 * (b * b') + (h ^ 2 * A + h * B * F / 2) := by
      dsimp only [P]
      rw [div_mul_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0),
        add_mul, div_mul_cancel₀ _ hdenPos.ne']
    have hR : R * (4 * (b * b')) = -(h * T) := by
      calc
        R * (4 * (b * b')) =
            P * 4 * (b * b') -
              (h ^ 2 * (1 + A) + h * (B / 2 - h * A) * F) * (b * b') := by
          dsimp only [R]
          ring
        _ = -(h * T) := by
          rw [hP]
          dsimp only [T, F]
          ring
    have hscale : 1 ≤ 4 * (b * b') := by
      linarith only [hdenLower]
    change |R| ≤ 8 * h * δ * S
    calc
      |R| ≤ |R| * (4 * (b * b')) :=
        le_mul_of_one_le_right (abs_nonneg _) hscale
      _ = |R * (4 * (b * b'))| := by
        rw [abs_mul, abs_of_nonneg (zero_le_one.trans hscale)]
      _ = h * |T| := by
        rw [hR, abs_neg, abs_mul, abs_of_pos hh]
      _ ≤ h * (8 * δ * S) := mul_le_mul_of_nonneg_left hT hh.le
      _ = 8 * h * δ * S := by ring

end BlockMax.Score