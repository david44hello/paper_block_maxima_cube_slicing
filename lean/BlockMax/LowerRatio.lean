-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
namespace BlockMax.LowerRatio

/-!
### Translation of the lower tail

For a nonnegative log-concave survival `S`, assume `t ↦ t^(m-1) * S t` is
nondecreasing on `Set.Ioc 0 (M * (1 - δ/4))`. For `0 < x ≤ M * (1 - δ)`
and `y = x + M * δ/4`, with `M > 0` and `0 < δ ≤ 1/8`:

* `translated_ratio` bounds `x^m * S x` by `(x/y)^(m*δ/3) * y^m * S y`.
* `translated_density` gives the weighted estimate for `1 ≤ m * δ^3`.
* `translated_density_of_rpow` specializes to `δ = m^(-1/3)` and `512 ≤ m`.
* `translated_density_one_sixth` gives the common rate for the two tails.

If `S x > 0`, monotonicity gives positivity at every comparison point.
-/

open Real

/-- Multiplicative log-concavity, definitionally equal to `Survival.LogConcave`. -/
def LogConcave (S : ℝ → ℝ) : Prop :=
  ∀ (s t : ℝ) {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
    S s ^ a * S t ^ b ≤ S (a * s + b * t)

variable {S : ℝ → ℝ} {m : ℕ} {M δ x y a b : ℝ}

/-- Equal-length secants of a concave logarithm decrease under translation. -/
private theorem log_secant (hS : LogConcave S) (hsx : 0 < S x) (hsb : 0 < S b)
    (hxy : x < y) (hyb : y ≤ b) (hshift : y - x = b - a) :
    log (S x) - log (S y) ≤ log (S a) - log (S b) := by
  have hd := sub_pos.mpr (hxy.trans_le hyb)
  let t := (y - x) / (b - x)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxy.le) hd.le
  have hu : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hd).mpr (by linarith))
  have ht' : t * (b - x) = y - x := div_mul_cancel₀ _ hd.ne'
  have hy : (1 - t) * x + t * b = y := by linarith
  have ha : t * x + (1 - t) * b = a := by linarith
  have h {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
      log (S x) * u + log (S b) * v ≤ log (S (u * x + v * b)) := by
    have h' := hS x b hu hv huv
    rw [rpow_def_of_pos hsx, rpow_def_of_pos hsb, ← exp_add] at h'
    simpa only [log_exp] using log_le_log (exp_pos _) h'
  have h₁ := h hu ht (by ring)
  have h₂ := h ht hu (by ring)
  rw [hy] at h₁
  rw [ha] at h₂
  linarith

/-- The tangent bound for the logarithm at a positive left endpoint. -/
private theorem log_step {z d : ℝ} (hz : 0 < z) (hd : 0 ≤ d) :
    log (z + d) - log z ≤ d / z := by
  rw [← log_div (by positivity) hz.ne']
  exact (log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)

/-- A step starting at least `M * t` beyond `y` saves a factor `1 - t`. -/
private theorem log_step_scaled {z d t : ℝ} (hy : 0 < y) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hyz : y + M * t ≤ z) (hz : 0 < z) (hzM : z ≤ M) :
    y * (log (z + d) - log z) ≤ (1 - t) * d := by
  have h : y / z ≤ 1 - t := (div_le_iff₀ hz).mpr (by
    linarith only [hyz, mul_le_mul_of_nonneg_right hzM ht])
  calc
    _ ≤ y * (d / z) := mul_le_mul_of_nonneg_left (log_step hz hd) hy.le
    _ = y / z * d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h hd

/-- Three equal steps from `a` to `b` save an average factor of `δ / 3`. -/
private theorem log_comparison (hM : 0 < M) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
    (hx : 0 < x) (hx' : x ≤ M * (1 - δ)) (hy : y = x + M * δ / 4)
    (ha : a = M * (1 - δ / 2)) (hb : b = M * (1 - δ / 4)) :
    log b - log a ≤ (1 - δ / 3) * (log y - log x) := by
  have hMd := mul_pos hM hδ
  have hy₀ : 0 < y := by linarith
  have ha₀ : 0 < a := by rw [ha]; exact mul_pos hM (by linarith)
  let d := M * δ / 12
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hy₁ : y + M * (δ / 4) ≤ a := by linarith
  have ha₁ : a + d + d ≤ M := by dsimp [d]; linarith
  have hb₁ : a + d + d + d = b := by dsimp [d]; linarith
  have h₁ := log_step_scaled hy₀ hd (show 0 ≤ δ / 4 by positivity)
    hy₁ ha₀ (by linarith)
  have h₂ := log_step_scaled hy₀ hd (show 0 ≤ δ / 3 by positivity)
    (show y + M * (δ / 3) ≤ a + d by dsimp [d]; linarith) (by linarith) (by linarith)
  have h₃ := log_step_scaled hy₀ hd (show 0 ≤ 5 * δ / 12 by positivity)
    (show y + M * (5 * δ / 12) ≤ a + d + d by dsimp [d]; linarith)
    (by linarith) ha₁
  rw [hb₁] at h₃
  have hlow : y - x ≤ y * (log y - log x) := by
    have h := log_le_sub_one_of_pos (div_pos hx hy₀)
    rw [log_div hx.ne' hy₀.ne'] at h
    have h' := mul_le_mul_of_nonneg_right h hy₀.le
    rw [sub_mul (x / y), div_mul_cancel₀ _ hy₀.ne'] at h'
    linarith only [h']
  apply le_of_mul_le_mul_left _ hy₀
  calc
    _ ≤ (1 - δ / 3) * (3 * d) := by linarith only [h₁, h₂, h₃]
    _ = (1 - δ / 3) * (y - x) := by rw [hy]; dsimp [d]; ring
    _ ≤ _ := by
      rw [mul_left_comm y]
      exact mul_le_mul_of_nonneg_left hlow (by linarith)

/-- Monotonicity of the radius density bounds the loss in log survival. -/
private theorem log_survival_drop (ha : 0 < a) (hab : a ≤ b)
    (hsa : 0 < S a) (hsb : 0 < S b)
    (hf : a ^ (m - 1) * S a ≤ b ^ (m - 1) * S b) :
    log (S a) - log (S b) ≤ (m : ℝ) * (log b - log a) := by
  have hb := ha.trans_le hab
  have h := log_le_log (mul_pos (pow_pos ha _) hsa) hf
  rw [log_mul (pow_pos ha _).ne' hsa.ne', log_mul (pow_pos hb _).ne' hsb.ne',
    log_pow, log_pow] at h
  have hm : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
  linarith only [h, mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (log_le_log ha hab))]

/-- Log-concavity of nonnegative `S` and monotonicity of `t^(m-1) * S t` up to
`M * (1 - δ/4)` give a power gain on translating a lower-tail point by `M * δ/4`. -/
theorem translated_ratio (hS₀ : ∀ t, 0 ≤ S t) (hS : LogConcave S)
    (hM : 0 < M) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
    (hmono : MonotoneOn (fun t => t ^ (m - 1) * S t) (Set.Ioc 0 (M * (1 - δ / 4))))
    (hx : 0 < x) (hx' : x ≤ M * (1 - δ)) (hy : y = x + M * δ / 4) :
    x ^ m * S x ≤ (x / y) ^ ((m : ℝ) * δ / 3) * y ^ m * S y := by
  let a := M * (1 - δ / 2)
  let b := M * (1 - δ / 4)
  have hMd := mul_pos hM hδ
  have hxy : x < y := by linarith
  have hya : y ≤ a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hy₀ := hx.trans hxy
  have ha := hy₀.trans_le hya
  have hb := ha.trans_le hab
  by_cases hsx : 0 < S x
  · have hs {t : ℝ} (hxt : x ≤ t) (htb : t ≤ b) : 0 < S t := by
      have ht := hx.trans_le hxt
      have h := hmono ⟨hx, hxt.trans htb⟩ ⟨ht, htb⟩ hxt
      exact pos_of_mul_pos_right ((mul_pos (pow_pos hx _) hsx).trans_le h) (pow_pos ht _).le
    have hsy := hs hxy.le (hya.trans hab)
    have hsa := hs (hxy.le.trans hya) hab
    have hsb := hs ((hxy.le.trans hya).trans hab) le_rfl
    have h₁ := log_secant hS hsx hsb hxy (hya.trans hab)
      (show y - x = b - a by dsimp [a, b]; linarith)
    have h₂ := log_survival_drop (m := m) ha hab hsa hsb
      (hmono ⟨ha, hab⟩ ⟨hb, le_rfl⟩ hab)
    have h₃ := log_comparison hM hδ hδ' hx hx' hy (a := a) (b := b) rfl rfl
    rw [rpow_def_of_pos (div_pos hx hy₀)]
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (pow_pos hx _).ne' hsx.ne', log_mul (by positivity) hsy.ne',
      log_mul (exp_pos _).ne' (pow_pos hy₀ _).ne', log_exp, log_pow, log_pow,
      log_div hx.ne' hy₀.ne']
    linarith only [h₁, h₂, mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  · have hsy := hS₀ y
    exact (mul_nonpos_of_nonneg_of_nonpos (pow_pos hx m).le (le_of_not_gt hsx)).trans
      (by positivity)

/-- Below the mean, a single reciprocal controls both terms of the weight. -/
private theorem weight_le_inv {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    (u - 1) ^ 2 + |log u| ≤ u⁻¹ := by
  rw [abs_of_nonpos (log_nonpos hu.le hu'), ← log_inv]
  have hsq : (u - 1) ^ 2 ≤ 1 := by nlinarith
  linarith only [hsq, log_le_sub_one_of_pos (inv_pos.mpr hu)]

/-- The translated point stays away from both zero and one on the normalized scale. -/
private theorem translated_weight_lower {u : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
    (hu : δ / 4 ≤ u) (hu' : u ≤ 1 - 3 * δ / 4) :
    δ ^ 2 / 4 ≤ u * (u - 1) ^ 2 := by
  rcases le_total u (1 / 2) with h | h
  · have hsq : (1 / 2 : ℝ) ^ 2 ≤ (u - 1) ^ 2 := by nlinarith
    have hprod := mul_le_mul hu hsq (sq_nonneg _) (by linarith)
    nlinarith only [hprod, mul_le_mul_of_nonneg_right hδ' hδ.le, hδ]
  · have hsq : (3 * δ / 4) ^ 2 ≤ (u - 1) ^ 2 := by
      rw [← neg_sq (u - 1)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    nlinarith only [mul_le_mul h hsq (sq_nonneg _) (by linarith), sq_nonneg δ]

/-- One power of `x / y` pays for the logarithm. The remaining power gives
exponential decay since `x / y ≤ 1 - δ/4` and `m * δ ≥ 12`. -/
private theorem power_weight (hM : 0 < M) (hδ : 0 < δ)
    (hmδ : 12 ≤ (m : ℝ) * δ)
    (hx : 0 < x) (hx' : x ≤ M * (1 - δ)) (hy : y = x + M * δ / 4) :
    y / M * ((x / y) ^ ((m : ℝ) * δ / 3) * ((x / M - 1) ^ 2 + |log (x / M)|)) ≤
      exp (-(m : ℝ) * δ ^ 2 / 16) := by
  have hMd := mul_pos hM hδ
  have hy₀ : 0 < y := by linarith
  have hyM : y ≤ M := by linarith
  have hxM : x / M ≤ 1 := (div_le_one hM).mpr (by linarith)
  have hlog : log (x / y) ≤ -(δ / 4) := by
    refine (log_le_sub_one_of_pos (div_pos hx hy₀)).trans ?_
    apply sub_le_iff_le_add.mpr
    exact (div_le_iff₀ hy₀).mpr (by linarith only [hy, mul_le_mul_of_nonneg_right hyM hδ.le])
  calc
    _ ≤ y / M * ((x / y) ^ ((m : ℝ) * δ / 3) * (x / M)⁻¹) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (weight_le_inv (div_pos hx hM) hxM) (by positivity)) (by positivity)
    _ = exp (log (x / y) * ((m : ℝ) * δ / 3 - 1)) := by
      rw [rpow_def_of_pos (div_pos hx hy₀), mul_sub, mul_one, exp_sub, exp_log (div_pos hx hy₀)]
      field_simp
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have h₁ : 0 ≤ (m : ℝ) * δ / 3 - 1 := by linarith
      linarith only [mul_le_mul_of_nonneg_right hlog h₁, mul_le_mul_of_nonneg_right hmδ hδ.le]

/-- For `m * δ^3 ≥ 1`, half the exponential decay absorbs `4 / δ^2`. -/
private theorem absorb_square (hδ : 0 < δ) (hmδ : 1 ≤ (m : ℝ) * δ ^ 3) :
    exp (-(m : ℝ) * δ ^ 2 / 16) ≤
      8192 * exp (-(1 / 32) * (m : ℝ) * δ ^ 2) * (δ ^ 2 / 4) := by
  have h := pow_div_factorial_le_exp ((m : ℝ) * δ ^ 2 / 32) (by positivity) 2
  norm_num [Nat.factorial] at h
  have h₁ : 1 ≤ 8192 * exp ((m : ℝ) * δ ^ 2 / 32) * (δ ^ 2 / 4) := by
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg δ), one_le_pow₀ hmδ (n := 2)]
  calc
    _ ≤ exp (-(m : ℝ) * δ ^ 2 / 16) *
        (8192 * exp ((m : ℝ) * δ ^ 2 / 32) * (δ ^ 2 / 4)) :=
      le_mul_of_one_le_right (exp_pos _).le h₁
    _ = 8192 * (exp (-(m : ℝ) * δ ^ 2 / 16) * exp ((m : ℝ) * δ ^ 2 / 32)) *
        (δ ^ 2 / 4) := by ring
    _ = _ := by rw [← exp_add]; ring_nf

/-- For `1 ≤ m * δ^3`, the ratio absorbs the lower-tail weight relative to the
squared displacement of the translated point. -/
theorem translated_ratio_weighted (hM : 0 < M) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
    (hmδ : 1 ≤ (m : ℝ) * δ ^ 3)
    (hx : 0 < x) (hx' : x ≤ M * (1 - δ)) (hy : y = x + M * δ / 4) :
    (x / y) ^ ((m : ℝ) * δ / 3) * ((x / M - 1) ^ 2 + |log (x / M)|) ≤
      8192 * exp (-(1 / 32) * (m : ℝ) * δ ^ 2) * (y / M - 1) ^ 2 := by
  have hMd := mul_pos hM hδ
  have hy₀ : 0 < y := by linarith
  have hm : 12 ≤ (m : ℝ) * δ := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hδ)
    linarith only [hmδ, pow_le_pow_left₀ hδ.le hδ' 2]
  have hweight := translated_weight_lower (u := y / M) hδ hδ'
    ((le_div_iff₀ hM).mpr (by linarith)) ((div_le_iff₀ hM).mpr (by linarith))
  apply le_of_mul_le_mul_left _ (div_pos hy₀ hM)
  refine (power_weight hM hδ hm hx hx' hy).trans ((absorb_square hδ hmδ).trans ?_)
  rw [mul_left_comm (y / M)]
  exact mul_le_mul_of_nonneg_left hweight (by positivity)

/-- Weighted translation at scale `M > 0` for nonnegative log-concave survival,
monotone radius density up to `M * (1 - δ/4)`, and `1 ≤ m * δ^3`. -/
theorem translated_density (hS₀ : ∀ t, 0 ≤ S t) (hS : LogConcave S)
    (hM : 0 < M) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (hmδ : 1 ≤ (m : ℝ) * δ ^ 3)
    (hmono : MonotoneOn (fun t => t ^ (m - 1) * S t) (Set.Ioc 0 (M * (1 - δ / 4))))
    (hx : 0 < x) (hx' : x ≤ M * (1 - δ)) (hy : y = x + M * δ / 4) :
    x ^ m * S x * ((x / M - 1) ^ 2 + |log (x / M)|) ≤
      8192 * exp (-(1 / 32) * (m : ℝ) * δ ^ 2) * (y / M - 1) ^ 2 * y ^ m * S y := by
  have hy₀ : 0 < y := by rw [hy]; positivity
  refine (mul_le_mul_of_nonneg_right (translated_ratio hS₀ hS hM hδ hδ' hmono hx hx' hy)
    (show 0 ≤ (x / M - 1) ^ 2 + |log (x / M)| by positivity)).trans ?_
  have h := translated_ratio_weighted hM hδ hδ' hmδ hx hx' hy
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (pow_pos hy₀ m).le)
    (hS₀ y) using 1
  ring

/-- At the inverse cube root cutoff, `m ≥ 512` suffices for both size conditions. -/
theorem cutoff_bounds (hm : 512 ≤ m) (hδ : δ = (m : ℝ) ^ (-(1 / 3) : ℝ)) :
    0 < δ ∧ δ ≤ 1 / 8 ∧ (m : ℝ) * δ ^ 3 = 1 := by
  have hm' : (512 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith
  have hc : δ ^ 3 = (m : ℝ)⁻¹ := by
    rw [hδ, ← rpow_mul_natCast hm₀.le,
      show (-(1 / 3) : ℝ) * (↑(3 : ℕ) : ℝ) = -1 by norm_num, rpow_neg_one]
  refine ⟨by rw [hδ]; positivity, ?_, by rw [hc, mul_inv_cancel₀ hm₀.ne']⟩
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by norm_num)
  rw [hc]
  exact (inv_anti₀ (by norm_num) hm').trans_eq (by norm_num)

/-- At `δ = m^(-1/3)`, the decay exponent `m * δ^2` is the cube root of `m`. -/
theorem mul_sq_cutoff (hm : 0 < m) (hδ : δ = (m : ℝ) ^ (-(1 / 3) : ℝ)) :
    (m : ℝ) * δ ^ 2 = (m : ℝ) ^ (1 / 3 : ℝ) := by
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  rw [hδ, ← rpow_mul_natCast hm₀.le]
  calc
    _ = (m : ℝ) ^ (1 + -(1 / 3) * (↑(2 : ℕ) : ℝ)) := by rw [rpow_add hm₀, rpow_one]
    _ = _ := by norm_num

/-- The weighted bound with the inverse cube root cutoff for `m ≥ 512`,
assuming nonnegative log-concave survival and monotone radius density. -/
theorem translated_density_of_rpow (hS₀ : ∀ t, 0 ≤ S t) (hS : LogConcave S)
    (hM : 0 < M) (hm : 512 ≤ m) (hδ : δ = (m : ℝ) ^ (-(1 / 3) : ℝ))
    (hmono : MonotoneOn (fun t => t ^ (m - 1) * S t) (Set.Ioc 0 (M * (1 - δ / 4))))
    (hx : 0 < x) (hx' : x ≤ M * (1 - δ)) (hy : y = x + M * δ / 4) :
    x ^ m * S x * ((x / M - 1) ^ 2 + |log (x / M)|) ≤
      8192 * exp (-(1 / 32) * (m : ℝ) * δ ^ 2) * (y / M - 1) ^ 2 * y ^ m * S y := by
  obtain ⟨hd, hd', hmd⟩ := cutoff_bounds hm hδ
  exact translated_density hS₀ hS hM hd hd' hmd.ge hmono hx hx' hy

/-- The common sixth-root rate for the lower tail under the same survival
and monotonicity hypotheses at `δ = m^(-1/3)`. -/
theorem translated_density_one_sixth (hS₀ : ∀ t, 0 ≤ S t) (hS : LogConcave S)
    (hM : 0 < M) (hm : 512 ≤ m) (hδ : δ = (m : ℝ) ^ (-(1 / 3) : ℝ))
    (hmono : MonotoneOn (fun t => t ^ (m - 1) * S t) (Set.Ioc 0 (M * (1 - δ / 4))))
    (hx : 0 < x) (hx' : x ≤ M * (1 - δ)) (hy : y = x + M * δ / 4) :
    x ^ m * S x * ((x / M - 1) ^ 2 + |log (x / M)|) ≤
      8192 * exp (-(1 / 32) * (m : ℝ) ^ (1 / 6 : ℝ)) * (y / M - 1) ^ 2 * y ^ m * S y := by
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hy₀ : 0 < y := by
    have hd := (cutoff_bounds hm hδ).1
    rw [hy]
    positivity
  have hsy := hS₀ y
  refine (translated_density_of_rpow hS₀ hS hM hm hδ hmono hx hx' hy).trans ?_
  rw [mul_assoc (-(1 / 32) : ℝ), mul_sq_cutoff (by omega) hδ]
  have hpow := rpow_le_rpow_of_exponent_le hm₁ (show (1 / 6 : ℝ) ≤ 1 / 3 by norm_num)
  have he := exp_le_exp.mpr (mul_le_mul_of_nonpos_left hpow (by norm_num : -(1 / 32 : ℝ) ≤ 0))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num))
      (sq_nonneg _)) (pow_pos hy₀ _).le) hsy

end BlockMax.LowerRatio
