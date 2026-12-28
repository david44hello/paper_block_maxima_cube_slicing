-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

noncomputable section

namespace BlockMax.Retain

open MeasureTheory ProbabilityTheory Filter

/-!
# Variance retained by batches of observations

* `variance_contraction` works in the law at one fixed past.
* `condVar_contraction` conditions on the past in a standard Borel space.
* `retain_of_variance` averages and iterates over a filtration of completed batches.
* `retain_of_scores_ratio` uses the blockwise score bounds and allows unequal counts.
* `retain_exponential` specializes to half-batches. Its input `hBL` applies the
  conditional variance inequality to the projected test with the indicated
  likelihood-ratio derivatives. `within_batch` transfers the conclusion to prefixes.
-/

section Moments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → ℝ}

/-- Cauchy–Schwarz for covariance of two square-integrable real variables. -/
theorem covariance_sq_le (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] ^ 2 ≤ Var[X; μ] * Var[Y; μ] := by
  have h (t : ℝ) : 0 ≤ Var[X; μ] * (t * t) + 2 * cov[X, Y; μ] * t + Var[Y; μ] := by
    have ht := variance_nonneg (t • X + Y) μ
    rw [variance_add (hX.const_smul t) hY, variance_smul, covariance_smul_left] at ht
    linarith only [ht]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

/-- Bessel's inequality for a finite family of pairwise uncorrelated L² scores.
Scores of variance zero are allowed. -/
theorem covariance_bessel {ι : Type*} [Fintype ι] {S : ι → Ω → ℝ}
    (hX : MemLp X 2 μ) (hS : ∀ i, MemLp (S i) 2 μ)
    (ho : ∀ i k, i ≠ k → cov[S i, S k; μ] = 0) :
    ∑ i, cov[X, S i; μ] ^ 2 / Var[S i; μ] ≤ Var[X; μ] := by
  classical
  let a (i : ι) := cov[X, S i; μ] / Var[S i; μ]
  let T (i : ι) := a i • S i
  have hT (i : ι) : MemLp (T i) 2 μ := (hS i).const_smul _
  have hc : cov[X, ∑ i, T i; μ] = ∑ i, cov[X, S i; μ] ^ 2 / Var[S i; μ] := by
    rw [covariance_sum_right hT hX]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show T i = a i • S i from rfl, covariance_smul_right]
    simp only [a, div_mul_eq_mul_div, sq]
  have hv : Var[∑ i, T i; μ] = ∑ i, cov[X, S i; μ] ^ 2 / Var[S i; μ] := by
    rw [variance_sum hT]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [covariance_self (hT i).aemeasurable, show T i = a i • S i from rfl, variance_smul]
      by_cases hz : Var[S i; μ] = 0
      · simp [a, hz]
      · dsimp [a]
        field_simp
    · intro k _ hki
      simp [T, covariance_smul_left, covariance_smul_right, ho i k hki.symm]
  have ht : MemLp (∑ i, T i) 2 μ := memLp_finsetSum' _ fun i _ ↦ hT i
  have h := variance_nonneg (X - ∑ i, T i) μ
  rw [variance_sub hX ht, hc, hv] at h
  linarith only [h]

end Moments

section Numeric

/-- Given the two total variance decompositions, the bound on the second
projection and Cauchy–Schwarz control both the gain and the retained variance. -/
theorem contraction {v gain projected noise remaining c : ℝ}
    (hv : 0 ≤ v) (hc : 0 ≤ c) (hF : remaining + gain = v)
    (hf : noise + projected = gain) (hg : projected ≤ c * noise)
    (hcs : gain ^ 2 ≤ v * projected) :
    (1 + c) * projected ≤ c * gain ∧ (1 + c) * gain ≤ c * v ∧
      v ≤ (1 + c) * remaining := by
  have hproj : (1 + c) * projected ≤ c * gain := by rw [← hf]; linarith only [hg]
  have hgain : (1 + c) * gain ≤ c * v := by
    by_cases h : 0 < gain
    · apply le_of_mul_le_mul_right _ h
      calc
        _ = (1 + c) * gain ^ 2 := by ring
        _ ≤ (1 + c) * (v * projected) := mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = v * ((1 + c) * projected) := by ring
        _ ≤ v * (c * gain) := mul_le_mul_of_nonneg_left hproj hv
        _ = _ := by ring
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt h)).trans
        (mul_nonneg hc hv)
  exact ⟨hproj, hgain, by rw [← hF] at hgain ⊢; linarith only [hgain]⟩

/-- Iterating the one-batch retention inequality up to batch count `n`. -/
theorem iterate_retention {V : ℕ → ℝ} (n : ℕ)
    (hstep : ∀ j < n, (1 + (j : ℝ)) * V j ≤ (2 + j) * V (j + 1)) :
    V 0 / (1 + (n : ℝ)) ≤ V n := by
  have h (k : ℕ) (hk : k ≤ n) : V 0 ≤ (1 + (k : ℝ)) * V k := by
    induction k with
    | zero => simp
    | succ k ih =>
      apply (ih (Nat.le_of_succ_le hk)).trans
      rw [Nat.cast_succ, show (1 : ℝ) + (k + 1) = 2 + k by ring]
      exact hstep k hk
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact h n le_rfl

end Numeric

section Blocks

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The denominator for block `i` after `j` batches with `l i` samples each. -/
def denom (m l : ι → ℕ) (j : ℕ) (i : ι) : ℝ := (m i : ℝ) - 1 + j * (l i : ℝ)

/-- The exact largest variance-to-curvature ratio among the blocks. -/
def maxFactor (m l : ι → ℕ) (j : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (l i : ℝ) / denom m l j i)

variable {m l : ι → ℕ}

omit [Fintype ι] [Nonempty ι] in
/-- Positive block dimensions give nonnegative denominators. -/
theorem denom_nonneg (hm : ∀ i, 0 < m i) (j : ℕ) (i : ι) : 0 ≤ denom m l j i := by
  have hi : (1 : ℝ) ≤ m i := by exact_mod_cast hm i
  exact add_nonneg (sub_nonneg.mpr hi) (by positivity)

/-- Each individual block ratio is bounded by the maximum. -/
theorem le_maxFactor (m l : ι → ℕ) (j : ℕ) (i : ι) :
    (l i : ℝ) / denom m l j i ≤ maxFactor m l j :=
  Finset.le_sup' (fun i ↦ (l i : ℝ) / denom m l j i) (Finset.mem_univ i)

/-- The maximum is nonnegative for positive dimensions. -/
theorem maxFactor_nonneg (hm : ∀ i, 0 < m i) (l : ι → ℕ) (j : ℕ) :
    0 ≤ maxFactor m l j := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (div_nonneg (Nat.cast_nonneg _) (denom_nonneg hm j i)).trans (le_maxFactor m l j i)

/-- A blockwise upper bound on the initial ratios propagates to every batch. -/
theorem maxFactor_le_of_ratio {a : ℝ} (ha : 0 ≤ a)
    (hl : ∀ i, (l i : ℝ) ≤ a * ((m i : ℝ) - 1)) (j : ℕ) :
    maxFactor m l j ≤ a / (1 + j * a) := by
  apply Finset.sup'_le
  intro i _
  by_cases hi : l i = 0
  · simp only [hi, Nat.cast_zero, zero_div]
    positivity
  have hn : 0 < (l i : ℝ) := by positivity
  have hpos : 0 < (m i : ℝ) - 1 :=
    pos_of_mul_pos_right (hn.trans_le (hl i)) ha
  have hd : 0 < denom m l j i := add_pos_of_pos_of_nonneg hpos (by positivity)
  rw [div_le_div_iff₀ hd (by positivity)]
  unfold denom
  linarith only [hl i]

/-- The sharp choice of `a` in `retain_of_scores_ratio`. A block of dimension
one may occur if it contributes no samples. -/
theorem count_le_initial_factor (hm : ∀ i, 0 < m i)
    (hz : ∀ i, m i = 1 → l i = 0) (i : ι) :
    (l i : ℝ) ≤ maxFactor m l 0 * ((m i : ℝ) - 1) := by
  by_cases hi : m i = 1
  · simp [hz i hi, hi]
  have h : 1 < m i := lt_of_le_of_ne (hm i) (Ne.symm hi)
  have hd : 0 < (m i : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast h)
  rw [← div_le_iff₀ hd]
  simpa [denom] using le_maxFactor m l 0 i

/-- For positive dimensions with no samples from singleton blocks, the same
block maximizes the variance-to-curvature ratio at every batch count. -/
theorem maxFactor_eq (hm : ∀ i, 0 < m i) (hz : ∀ i, m i = 1 → l i = 0) (j : ℕ) :
    maxFactor m l j = maxFactor m l 0 / (1 + j * maxFactor m l 0) := by
  refine le_antisymm (maxFactor_le_of_ratio (maxFactor_nonneg hm l 0)
    (count_le_initial_factor hm hz) j) ?_
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i ↦ (l i : ℝ) / denom m l 0 i)
  have h₀ : maxFactor m l 0 = (l i : ℝ) / ((m i : ℝ) - 1) := by
    simpa [maxFactor, denom] using hi
  rw [h₀]
  refine le_trans ?_ (le_maxFactor m l j i)
  by_cases h : m i = 1
  · simp [hz i h]
  have hd : 0 < (m i : ℝ) - 1 := sub_pos.mpr
    (by exact_mod_cast (show 1 < m i from lt_of_le_of_ne (hm i) (Ne.symm h)))
  apply le_of_eq
  unfold denom
  field_simp

/-- At most `m i - 1` samples per positive block give the uniform factor. -/
theorem maxFactor_le (hl : ∀ i, l i + 1 ≤ m i) (j : ℕ) :
    maxFactor m l j ≤ 1 / (1 + (j : ℝ)) := by
  have h (i : ι) : (l i : ℝ) ≤ 1 * ((m i : ℝ) - 1) := by
    rw [one_mul, le_sub_iff_add_le]
    exact_mod_cast hl i
  simpa using maxFactor_le_of_ratio zero_le_one h j

/-- The paper's half-batches satisfy the bound even in dimension one. -/
theorem maxFactor_half_le (hm : ∀ i, 0 < m i) (j : ℕ) :
    maxFactor m (fun i ↦ m i / 2) j ≤ 1 / (1 + (j : ℝ)) := by
  apply maxFactor_le
  intro i
  have := hm i
  omega

/-- Weighted Bessel bound on one conditional law, with orthogonal L² scores
of variances `l i` and positive block dimensions `m i`. -/
theorem weighted_bessel {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {S : ι → Ω → ℝ}
    (hm : ∀ i, 0 < m i) (j : ℕ) (hX : MemLp X 2 μ) (hS : ∀ i, MemLp (S i) 2 μ)
    (ho : ∀ i k, i ≠ k → cov[S i, S k; μ] = 0)
    (hv : ∀ i, Var[S i; μ] = l i) :
    ∑ i, cov[X, S i; μ] ^ 2 / denom m l j i ≤ maxFactor m l j * Var[X; μ] := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (covariance_bessel hX hS ho)
    (maxFactor_nonneg hm l j))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [hv i]
  by_cases hi : (l i : ℝ) = 0
  · have h := covariance_sq_le hX (hS i)
    rw [hv i, hi, mul_zero] at h
    rw [le_antisymm h (sq_nonneg _), zero_div, zero_div, mul_zero]
  calc
    _ = ((l i : ℝ) / denom m l j i) * (cov[X, S i; μ] ^ 2 / (l i : ℝ)) := by
      rw [div_mul_div_comm, mul_comm (l i : ℝ), mul_div_mul_right _ _ hi]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_maxFactor m l j i) (by positivity)

end Blocks

section OnePast

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U R : MeasurableSpace Ω} {F f : Ω → ℝ}

/-- Conditioning the second argument preserves covariance against a variable
measurable in the conditioning information. Both variables are in L². -/
theorem covariance_condExp_right (hR : R ≤ mΩ) (hF : MemLp F 2 μ) (hf : MemLp f 2 μ)
    (hFR : AEStronglyMeasurable[R] F μ) :
    cov[F, μ[f | R]; μ] = cov[F, f; μ] := by
  have hprod : Integrable (F * f) μ := memLp_one_iff_integrable.mp (hF.mul hf)
  have he := condExp_mul_of_aestronglyMeasurable_left hFR hprod (hf.integrable one_le_two)
  rw [covariance_eq_sub hF (hf.condExp one_le_two), covariance_eq_sub hF hf,
    ← integral_congr_ae he, integral_condExp hR, integral_condExp hR]

/-- With the past fixed, `U` records the batch and `R` the radii. For
`f = E[F | U]`, the covariance of `F` with `E[f | R]` is exactly the gain. -/
theorem covariance_gain (hU : U ≤ mΩ) (hR : R ≤ mΩ) (hF : MemLp F 2 μ)
    (hFR : AEStronglyMeasurable[R] F μ) :
    cov[F, μ[μ[F | U] | R]; μ] = Var[μ[F | U]; μ] := by
  have hf : MemLp (μ[F | U]) 2 μ := hF.condExp one_le_two
  rw [covariance_condExp_right hR hF hf hFR, covariance_comm,
    ← covariance_condExp_right hU hf hF stronglyMeasurable_condExp.aestronglyMeasurable,
    covariance_self hf.aemeasurable]

/-- One fixed-past law. For L² `F` known given the radii `R`, assume the
variance bound on `g = E[f | R]` at the single test `f = E[F | U]`.
Then the explained fraction is at most `c / (1 + c)`. -/
theorem variance_contraction (hU : U ≤ mΩ) (hR : R ≤ mΩ) (hF : MemLp F 2 μ)
    (hFR : AEStronglyMeasurable[R] F μ) {c : ℝ} (hc : 0 ≤ c)
    (hg : Var[μ[μ[F | U] | R]; μ] ≤ c * μ[Var[μ[F | U]; μ | R]]) :
    (1 + c) * Var[μ[F | U]; μ] ≤ c * Var[F; μ] ∧
      Var[F; μ] ≤ (1 + c) * μ[Var[F; μ | U]] := by
  have hf : MemLp (μ[F | U]) 2 μ := hF.condExp one_le_two
  have hcs := covariance_sq_le hF (hf.condExp (m := R) one_le_two)
  rw [covariance_gain hU hR hF hFR] at hcs
  exact (contraction (variance_nonneg F μ) hc
    (integral_condVar_add_variance_condExp hU hF)
    (integral_condVar_add_variance_condExp hR hf) hg hcs).2

end OnePast

section Conditional

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P Q R U : MeasurableSpace Ω} {X Y F : Ω → ℝ}

/-- Conditional covariance given the information `P`, in terms of first and
mixed second conditional moments. -/
def condCov (μ : Measure Ω) (P : MeasurableSpace Ω) (X Y : Ω → ℝ) : Ω → ℝ :=
  μ[X * Y | P] - μ[X | P] * μ[Y | P]

/-- Conditional variance is nonnegative almost surely. -/
theorem condVar_nonneg (μ : Measure Ω) (P : MeasurableSpace Ω) (X : Ω → ℝ) :
    0 ≤ᵐ[μ] Var[X; μ | P] :=
  condExp_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg (X ω - (μ[X | P]) ω))

/-- Conditional covariance is symmetric. -/
theorem condCov_comm (μ : Measure Ω) (P : MeasurableSpace Ω) (X Y : Ω → ℝ) :
    condCov μ P X Y = condCov μ P Y X := by
  unfold condCov
  rw [mul_comm X Y, mul_comm (μ[X | P])]

/-- The diagonal of the conditional covariance matrix is conditional variance. -/
theorem condCov_self (hP : P ≤ mΩ) (hX : MemLp X 2 μ) :
    condCov μ P X X =ᵐ[μ] Var[X; μ | P] := by
  simpa only [condCov, sq] using (condVar_ae_eq_condExp_sq_sub_sq_condExp hP hX).symm

/-- Conditional total variance for nested information `P ≤ Q` and L² `X`. -/
theorem condVar_total (hPQ : P ≤ Q) (hQ : Q ≤ mΩ) (hX : MemLp X 2 μ) :
    μ[Var[X; μ | Q] | P] + Var[μ[X | Q]; μ | P] =ᵐ[μ] Var[X; μ | P] := by
  have hf : MemLp (μ[X | Q]) 2 μ := hX.condExp one_le_two
  have hP := hPQ.trans hQ
  filter_upwards [condExp_congr_ae (m := P) (condVar_ae_eq_condExp_sq_sub_sq_condExp hQ hX),
    condExp_sub (m := P) (integrable_condExp (μ := μ) (m := Q) (f := X ^ 2))
      (show Integrable (μ[X | Q] ^ 2) μ from hf.integrable_sq),
    condExp_condExp_of_le (μ := μ) (f := X ^ 2) hPQ hQ,
    condExp_condExp_of_le (μ := μ) (f := X) hPQ hQ,
    condVar_ae_eq_condExp_sq_sub_sq_condExp hP hf,
    condVar_ae_eq_condExp_sq_sub_sq_condExp hP hX] with ω h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Pi.add_apply, h₁, h₂, h₅, h₆, Pi.sub_apply, Pi.pow_apply, h₃, h₄]
  ring

/-- Conditioning one variable on `Q` preserves covariance given `P ≤ Q`
when the other variable is known given `Q`. -/
theorem condCov_condExp_right (hPQ : P ≤ Q) (hQ : Q ≤ mΩ) (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) (hXQ : AEStronglyMeasurable[Q] X μ) :
    condCov μ P X (μ[Y | Q]) =ᵐ[μ] condCov μ P X Y := by
  have hprod : Integrable (X * Y) μ := memLp_one_iff_integrable.mp (hX.mul hY)
  have hpull := condExp_mul_of_aestronglyMeasurable_left hXQ hprod (hY.integrable one_le_two)
  have hxy := (condExp_congr_ae (m := P) hpull.symm).trans (condExp_condExp_of_le hPQ hQ)
  filter_upwards [hxy, condExp_condExp_of_le (μ := μ) (f := Y) hPQ hQ] with ω h k
  simp only [condCov, Pi.sub_apply, Pi.mul_apply, h, k]

/-- Conditional covariance identity. The past `P` is known in both the batch
information `U` and the radius information `R`, and `F` is known given `R`. -/
theorem condCov_gain (hPU : P ≤ U) (hU : U ≤ mΩ) (hPR : P ≤ R) (hR : R ≤ mΩ)
    (hF : MemLp F 2 μ) (hFR : AEStronglyMeasurable[R] F μ) :
    condCov μ P F (μ[μ[F | U] | R]) =ᵐ[μ] Var[μ[F | U]; μ | P] := by
  have hf : MemLp (μ[F | U]) 2 μ := hF.condExp one_le_two
  refine (condCov_condExp_right hPR hR hF hf hFR).trans ?_
  rw [condCov_comm]
  exact (condCov_condExp_right hPU hU hf hF
    stronglyMeasurable_condExp.aestronglyMeasurable).symm.trans
      (condCov_self (hPU.trans hU) hf)

/-- A finer observation reduces average conditional variance for L² variables. -/
theorem average_condVar_antitone (hPQ : P ≤ Q) (hQ : Q ≤ mΩ) (hX : MemLp X 2 μ) :
    μ[Var[X; μ | Q]] ≤ μ[Var[X; μ | P]] := by
  rw [← integral_condExp (m := P) (hPQ.trans hQ) (f := Var[X; μ | Q])]
  refine integral_mono_ae integrable_condExp integrable_condVar ?_
  filter_upwards [condVar_total hPQ hQ hX, condVar_nonneg μ P (μ[X | Q])] with ω h k
  rw [← h, Pi.add_apply]
  exact le_add_of_nonneg_right k

end Conditional

section Fibres

variable {Ω : Type*} {P U R : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y F : Ω → ℝ}

variable (P) in
/-- Square integrability holds in almost every regular conditional law. -/
theorem memLp_condExpKernel (hX : MemLp X 2 μ) :
    ∀ᵐ ω ∂μ, MemLp X 2 (condExpKernel μ P ω) := by
  filter_upwards [(hX.integrable one_le_two).condExpKernel_ae (m := P),
    hX.integrable_sq.condExpKernel_ae (m := P)] with ω h k
  exact (memLp_two_iff_integrable_sq h.1).mpr k

/-- Conditional covariance agrees with covariance in the regular conditional law. -/
theorem condCov_eq_kernel (hP : P ≤ mΩ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    condCov μ P X Y =ᵐ[μ] fun ω ↦ cov[X, Y; condExpKernel μ P ω] := by
  have hprod : Integrable (X * Y) μ := memLp_one_iff_integrable.mp (hX.mul hY)
  filter_upwards [condExp_ae_eq_integral_condExpKernel hP hprod,
    condExp_ae_eq_integral_condExpKernel hP (hX.integrable one_le_two),
    condExp_ae_eq_integral_condExpKernel hP (hY.integrable one_le_two),
    memLp_condExpKernel P hX, memLp_condExpKernel P hY] with ω h h₁ h₂ hx hy
  simp only [condCov, Pi.sub_apply, Pi.mul_apply, h, h₁, h₂, covariance_eq_sub hx hy]

/-- Conditional variance agrees with variance in the regular conditional law. -/
theorem condVar_eq_kernel (hP : P ≤ mΩ) (hX : MemLp X 2 μ) :
    Var[X; μ | P] =ᵐ[μ] fun ω ↦ Var[X; condExpKernel μ P ω] := by
  refine (condCov_self hP hX).symm.trans ((condCov_eq_kernel hP hX hX).trans ?_)
  filter_upwards [memLp_condExpKernel P hX] with ω h
  exact covariance_self h.aemeasurable

/-- Conditional Cauchy–Schwarz for square-integrable variables on a standard Borel space. -/
theorem condCov_sq_le (hP : P ≤ mΩ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    condCov μ P X Y ^ 2 ≤ᵐ[μ] Var[X; μ | P] * Var[Y; μ | P] := by
  filter_upwards [condCov_eq_kernel hP hX hY, condVar_eq_kernel hP hX, condVar_eq_kernel hP hY,
    memLp_condExpKernel P hX, memLp_condExpKernel P hY] with ω h h₁ h₂ hx hy
  rw [Pi.pow_apply, Pi.mul_apply, h, h₁, h₂]
  exact covariance_sq_le hx hy

/-- Pointwise contraction given the past `P`. The information `U` includes the
past and the batch, and `R` includes the past and the radii. The input bounds
the conditional variance of `g = E[E[F | U] | R]` by the mean noise times `c`. -/
theorem condVar_contraction (hPU : P ≤ U) (hU : U ≤ mΩ) (hPR : P ≤ R) (hR : R ≤ mΩ)
    (hF : MemLp F 2 μ) (hFR : AEStronglyMeasurable[R] F μ) {c : ℝ} (hc : 0 ≤ c)
    (hg : Var[μ[μ[F | U] | R]; μ | P] ≤ᵐ[μ] c • μ[Var[μ[F | U]; μ | R] | P]) :
    Var[F; μ | P] ≤ᵐ[μ] (1 + c) • μ[Var[F; μ | U] | P] := by
  have hf : MemLp (μ[F | U]) 2 μ := hF.condExp one_le_two
  filter_upwards [condVar_nonneg μ P F, condVar_total hPU hU hF, condVar_total hPR hR hf,
    hg, condCov_sq_le (hPU.trans hU) hF (hf.condExp (m := R) one_le_two),
    condCov_gain hPU hU hPR hR hF hFR] with ω hv h₁ h₂ h₃ hcs hcov
  rw [Pi.pow_apply, Pi.mul_apply, hcov] at hcs
  rw [Pi.add_apply] at h₁ h₂
  exact (contraction hv hc h₁ h₂ h₃ hcs).2.2

end Fibres

section Scores

variable {ι Ω : Type*} {R P : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {f : Ω → ℝ} {S D : ι → Ω → ℝ} {m l : ι → ℕ}

/-- The score inputs for a test `f` given radii and past `R`. The array `D`
represents the scaled derivatives of its conditional mean. -/
structure ScoreSpec (μ : Measure Ω) (R : MeasurableSpace Ω) (l : ι → ℕ)
    (f : Ω → ℝ) (S D : ι → Ω → ℝ) : Prop where
  squareIntegrable : ∀ i, MemLp (S i) 2 μ
  orthogonal : ∀ i k, i ≠ k → condCov μ R (S i) (S k) =ᵐ[μ] 0
  variance : ∀ i, Var[S i; μ | R] =ᵐ[μ] fun _ ↦ (l i : ℝ)
  derivative : ∀ i, D i =ᵐ[μ] condCov μ R f (S i)

variable [Fintype ι]

/-- The weighted sum of squares in the variance inequality for the test mean. -/
def energy (m l : ι → ℕ) (j : ℕ) (D : ι → Ω → ℝ) : Ω → ℝ :=
  fun ω ↦ ∑ i, D i ω ^ 2 / denom m l j i

/-- The score representation makes the energy measurable up to null sets. -/
theorem ScoreSpec.energy_aemeasurable (hs : ScoreSpec μ R l f S D) (m : ι → ℕ) (j : ℕ) :
    AEMeasurable (energy m l j D) μ := by
  have h (i : ι) : AEMeasurable (D i) μ := by
    refine AEMeasurable.congr ?_ (hs.derivative i).symm
    exact integrable_condExp.aemeasurable.sub
      (integrable_condExp.aemeasurable.mul integrable_condExp.aemeasurable)
  exact Finset.aemeasurable_fun_sum _ fun i _ ↦ ((h i).pow_const 2).div aemeasurable_const

variable [Nonempty ι] [StandardBorelSpace Ω] [IsProbabilityMeasure μ]

/-- Conditional Bessel for scaled derivatives from the score identities.
The bound keeps the exact maximum across the blocks. -/
theorem ScoreSpec.conditional_bessel (hs : ScoreSpec μ R l f S D)
    (hR : R ≤ mΩ) (hf : MemLp f 2 μ) (hm : ∀ i, 0 < m i) (j : ℕ) :
    energy m l j D ≤ᵐ[μ] maxFactor m l j • Var[f; μ | R] := by
  have hv (i : ι) : ∀ᵐ ω ∂μ, Var[S i; condExpKernel μ R ω] = (l i : ℝ) :=
    (condVar_eq_kernel hR (hs.squareIntegrable i)).symm.trans (hs.variance i)
  have hd (i : ι) : ∀ᵐ ω ∂μ, D i ω = cov[f, S i; condExpKernel μ R ω] :=
    (hs.derivative i).trans (condCov_eq_kernel hR hf (hs.squareIntegrable i))
  have ho (i k : ι) : ∀ᵐ ω ∂μ, i ≠ k → cov[S i, S k; condExpKernel μ R ω] = 0 := by
    by_cases h : i = k
    · exact Eventually.of_forall fun _ hi ↦ (hi h).elim
    have he := condCov_eq_kernel hR (hs.squareIntegrable i) (hs.squareIntegrable k)
    exact (he.symm.trans (hs.orthogonal i k h)).mono fun _ heq _ ↦ heq
  filter_upwards [ae_all_iff.mpr hv, ae_all_iff.mpr hd,
    ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (ho i)),
    ae_all_iff.mpr (fun i ↦ memLp_condExpKernel R (hs.squareIntegrable i)),
    memLp_condExpKernel R hf, condVar_eq_kernel hR hf] with ω hvar hder horth hS htest he
  simp only [energy, hder, Pi.smul_apply, smul_eq_mul, he]
  exact weighted_bessel hm j htest hS horth hvar

/-- The conditional Bessel bound supplies integrability of the energy. -/
theorem ScoreSpec.energy_integrable (hs : ScoreSpec μ R l f S D)
    (hR : R ≤ mΩ) (hf : MemLp f 2 μ) (hm : ∀ i, 0 < m i) (j : ℕ) :
    Integrable (energy m l j D) μ := by
  refine (integrable_condVar.smul (maxFactor m l j)).mono_nonneg
    (hs.energy_aemeasurable m j).aestronglyMeasurable ?_ (hs.conditional_bessel hR hf hm j)
  exact Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun i _ ↦
    div_nonneg (sq_nonneg _) (denom_nonneg hm j i)

/-- Brascamp–Lieb for `g = E[f | R]` and the score identities imply the
variance inequality with the maximum block ratio, conditional on the past. -/
theorem ScoreSpec.condVar_le (hs : ScoreSpec μ R l f S D)
    (hR : R ≤ mΩ) (hf : MemLp f 2 μ) (hm : ∀ i, 0 < m i) (j : ℕ)
    (hBL : Var[μ[f | R]; μ | P] ≤ᵐ[μ] μ[energy m l j D | P]) :
    Var[μ[f | R]; μ | P] ≤ᵐ[μ] maxFactor m l j • μ[Var[f; μ | R] | P] :=
  hBL.trans ((condExp_mono (hs.energy_integrable hR hf hm j)
    (integrable_condVar.smul _) (hs.conditional_bessel hR hf hm j)).trans
      (condExp_smul _ _ _).le)

end Scores

section Exponential

/-- The natural moments of a unit-rate exponential, computed from its density. -/
theorem unitExp_moment (n : ℕ) : ∫ x, x ^ n ∂expMeasure 1 = (n.factorial : ℝ) := by
  change ∫ x, x ^ n ∂volume.withDensity (exponentialPDF 1) = _
  have hm : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  have hfin : ∀ᵐ x ∂volume, exponentialPDF 1 x < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm hfin]
  calc
    _ = ∫ x : ℝ, (Set.Ici 0).indicator (fun t ↦ t ^ n * Real.exp (-(1 * t))) x := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : 0 ≤ x
      · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hx), exponentialPDF_of_nonneg hx,
          ENNReal.toReal_ofReal (by positivity), smul_eq_mul, one_mul, mul_comm]
      · simp [exponentialPDF_of_neg (lt_of_not_ge hx), Set.indicator_of_notMem, hx]
    _ = _ := by
      rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
      simpa only [add_sub_cancel_right, Real.rpow_natCast, one_div,
        inv_one, Real.one_rpow, one_mul, Real.Gamma_nat_eq_factorial] using
        Real.integral_rpow_mul_exp_neg_mul_Ioi
          (show 0 < (n : ℝ) + 1 by positivity) (show (0 : ℝ) < 1 by norm_num)

/-- A unit exponential is square integrable, has mean one and has variance one. -/
theorem unitExp_stats :
    MemLp id 2 (expMeasure 1) ∧ (∫ x, x ∂expMeasure 1) = 1 ∧ Var[id; expMeasure 1] = 1 := by
  let := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have h₁ : (∫ x, x ∂expMeasure 1) = 1 := by simpa using unitExp_moment 1
  have h₂ : (∫ x, x ^ 2 ∂expMeasure 1) = 2 := by norm_num [unitExp_moment, Nat.factorial]
  have h : MemLp id 2 (expMeasure 1) := by
    apply (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
    by_contra hn
    exact two_ne_zero (h₂.symm.trans (integral_undef hn))
  refine ⟨h, h₁, ?_⟩
  rw [variance_eq_sub h]
  change (∫ x, x ^ 2 ∂expMeasure 1) - (∫ x, x ∂expMeasure 1) ^ 2 = 1
  rw [h₁, h₂]
  norm_num

variable {ι Ω : Type*} {R : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {l : ι → ℕ}

/-- Multiplication by the positive rate gives a unit exponential. -/
theorem scaled_exponential {U : Ω → ℝ} {r : ℝ}
    (hr : 0 < r) (hU : HasLaw U (expMeasure r) μ) :
    HasLaw (fun ω ↦ r * U ω) (expMeasure 1) μ := by
  let := isProbabilityMeasure_expMeasure hr
  let := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have hZ : AEMeasurable (fun ω ↦ r * U ω) μ := aemeasurable_const.mul hU.aemeasurable
  refine ⟨hZ, Measure.ext_of_Iic _ _ fun x ↦ ?_⟩
  have hset : (fun ω ↦ r * U ω) ⁻¹' Set.Iic x = U ⁻¹' Set.Iic (x / r) := by
    ext ω
    simp [le_div_iff₀ hr, mul_comm r]
  rw [Measure.map_apply_of_aemeasurable hZ measurableSet_Iic, hset,
    ← Measure.map_apply_of_aemeasurable hU.aemeasurable measurableSet_Iic, hU.map_eq,
    ← ofReal_cdf, ← ofReal_cdf, cdf_expMeasure_eq hr, cdf_expMeasure_eq zero_lt_one]
  simp only [le_div_iff₀ hr, zero_mul, mul_div_cancel₀ _ hr.ne', one_mul]

/-- A conditional law constant in the conditioning parameter is also the marginal law. -/
theorem hasLaw_of_kernel [StandardBorelSpace Ω] {Z : Ω → ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hR : R ≤ mΩ) (hZ : Measurable Z)
    (hlaw : ∀ᵐ ω ∂μ, HasLaw Z ν (condExpKernel μ R ω)) : HasLaw Z ν μ := by
  refine ⟨hZ.aemeasurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hZ hs]
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hc : μ⟦Z ⁻¹' s | R⟧ =ᵐ[μ] fun _ ↦ ν.real s := by
    refine (condExpKernel_ae_eq_condExp hR (hZ hs)).symm.trans ?_
    filter_upwards [hlaw] with ω h
    simp only [measureReal_def, ← h.map_eq, Measure.map_apply hZ hs]
  have h := integral_congr_ae hc
  simpa only [integral_condExp hR, integral_indicator (hZ hs), setIntegral_const, integral_const,
    measureReal_restrict_apply_univ, probReal_univ, smul_eq_mul, mul_one, one_mul] using h

/-- Score of block `i` from the scaled observations `Z (i,a) = rᵢ Uᵢₐ`. -/
def blockScore (l : ι → ℕ) (Z : (Σ i, Fin (l i)) → Ω → ℝ) (i : ι) : Ω → ℝ :=
  fun ω ↦ (l i : ℝ) - (∑ a : Fin (l i), Z ⟨i, a⟩) ω

variable {Z : (Σ i, Fin (l i)) → Ω → ℝ}

/-- Square integrability of block scores follows from that of the observations. -/
theorem blockScore_memLp (hZ : ∀ u, MemLp (Z u) 2 μ) (i : ι) :
    MemLp (blockScore l Z i) 2 μ :=
  (memLp_const (l i : ℝ)).sub (memLp_finsetSum' _ fun a _ ↦ hZ ⟨i, a⟩)

/-- Pairwise independent unit exponentials give centered, uncorrelated block
scores of variance exactly the number of observations in each block. -/
theorem blockScore_stats (hlaw : ∀ u, HasLaw (Z u) (expMeasure 1) μ)
    (hind : Pairwise fun u v ↦ IndepFun (Z u) (Z v) μ) :
    (∀ i, μ[blockScore l Z i] = 0) ∧ (∀ i, Var[blockScore l Z i; μ] = l i) ∧
    ∀ i k, i ≠ k → cov[blockScore l Z i, blockScore l Z k; μ] = 0 := by
  classical
  obtain ⟨h₂, hmean, hvar⟩ := unitExp_stats
  have hZ (u) := (hlaw u).memLp h₂
  have ho (u v) (h : u ≠ v) := (hind h).covariance_eq_zero (hZ u) (hZ v)
  have hsum (i : ι) : MemLp (∑ a : Fin (l i), Z ⟨i, a⟩) 2 μ :=
    memLp_finsetSum' _ fun a _ ↦ hZ ⟨i, a⟩
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i k hik ↦ ?_⟩
  · have hmeanZ (u) := (hlaw u).integral_eq.trans hmean
    unfold blockScore
    rw [integral_sub (integrable_const _) ((hsum i).integrable one_le_two)]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun a _ ↦ (hZ ⟨i, a⟩).integrable one_le_two)]
    simp [hmeanZ]
  · unfold blockScore
    rw [variance_const_sub (hsum i).aestronglyMeasurable,
      variance_sum (fun a : Fin (l i) ↦ hZ ⟨i, a⟩)]
    trans ∑ _a : Fin (l i), (1 : ℝ)
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
      · rw [covariance_self (hZ _).aemeasurable, (hlaw _).variance_eq, hvar]
      · intro b _ hba
        exact ho _ _ (by simpa using hba.symm)
    · simp
  · unfold blockScore
    rw [covariance_const_sub_left ((hsum i).integrable one_le_two),
      covariance_const_sub_right ((hsum k).integrable one_le_two), neg_neg,
      covariance_sum_sum (fun a : Fin (l i) ↦ hZ ⟨i, a⟩) (fun b : Fin (l k) ↦ hZ ⟨k, b⟩)]
    exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
      ho _ _ (fun he ↦ hik (congrArg Sigma.fst he))

variable [StandardBorelSpace Ω] {f : Ω → ℝ} {D : ι → Ω → ℝ}

/-- For scaled observations that are pairwise independent unit exponentials
given `R`, the derivative identity suffices for all the score hypotheses. -/
theorem ScoreSpec.of_unitExponentials (hR : R ≤ mΩ) (hZ : ∀ u, Measurable (Z u))
    (hlaw : ∀ᵐ ω ∂μ, ∀ u, HasLaw (Z u) (expMeasure 1) (condExpKernel μ R ω))
    (hind : ∀ᵐ ω ∂μ, Pairwise fun u v ↦ IndepFun (Z u) (Z v) (condExpKernel μ R ω))
    (hd : ∀ i, D i =ᵐ[μ] condCov μ R f (blockScore l Z i)) :
    ScoreSpec μ R l f (blockScore l Z) D := by
  let := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have hZ₂ (u) : MemLp (Z u) 2 μ :=
    (hasLaw_of_kernel hR (hZ u) (hlaw.mono fun _ h ↦ h u)).memLp unitExp_stats.1
  have hs := blockScore_memLp hZ₂
  refine ⟨hs, fun i k hik ↦ ?_, fun i ↦ ?_, hd⟩
  · refine (condCov_eq_kernel hR (hs i) (hs k)).trans ?_
    filter_upwards [hlaw, hind] with ω hl hi
    exact (blockScore_stats hl hi).2.2 i k hik
  · refine (condVar_eq_kernel hR (hs i)).trans ?_
    filter_upwards [hlaw, hind] with ω hl hi
    exact (blockScore_stats hl hi).2.1 i

/-- A known real rate is constant almost surely in almost every conditional law.
Using a bounded injective transform avoids any moment assumption on the rate. -/
theorem known_in_kernel {r : Ω → ℝ} (hR : R ≤ mΩ) (hr : Measurable[R] r) :
    ∀ᵐ ω ∂μ, r =ᵐ[condExpKernel μ R ω] fun _ ↦ r ω := by
  let Y := Real.arctan ∘ r
  have hm : Measurable[R] Y := Real.continuous_arctan.measurable.comp hr
  have hY : MemLp Y 2 μ :=
    memLp_of_bounded (Eventually.of_forall fun ω ↦ Set.mem_Icc_of_Ioo (Real.arctan_mem_Ioo (r ω)))
      (hm.mono hR le_rfl).aestronglyMeasurable 2
  have he := condExp_of_stronglyMeasurable hR hm.stronglyMeasurable (hY.integrable one_le_two)
  have hz : Var[Y; μ | R] = 0 := by simp [condVar, he]
  filter_upwards [condVar_eq_kernel hR hY, memLp_condExpKernel R hY,
    condExp_ae_eq_integral_condExpKernel hR (hY.integrable one_le_two)] with ω hv h₂ hmean
  rw [hz, Pi.zero_apply] at hv
  rw [he] at hmean
  filter_upwards [ae_eq_integral_of_variance_eq_zero h₂ hv.symm] with x hx
  exact Real.arctan_injective (hx.trans hmean.symm)

omit mΩ [StandardBorelSpace Ω] in
/-- The scaled-observation score equals the block count minus the rate times
the sum of observations. -/
theorem blockScore_mul (l : ι → ℕ) (r : ι → Ω → ℝ)
    (U : (Σ i, Fin (l i)) → Ω → ℝ) (i : ι) :
    blockScore l (fun u ω ↦ r u.1 ω * U u ω) i =
      fun ω ↦ (l i : ℝ) - r i ω * ∑ a : Fin (l i), U ⟨i, a⟩ ω := by
  ext ω
  simp [blockScore, Finset.sum_apply, Finset.mul_sum]

end Exponential

section Differentiation

open scoped Topology

/-- A unit-rate exponential admits exponential moments of all orders below one. -/
theorem unitExp_integrable_exp {t : ℝ} (ht : t < 1) :
    Integrable (fun x ↦ Real.exp (t * x)) (expMeasure 1) := by
  change Integrable _ (volume.withDensity (exponentialPDF 1))
  have hm : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  have hfin : ∀ᵐ x ∂volume, exponentialPDF 1 x < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul' hm hfin]
  have h : IntegrableOn (fun x ↦ Real.exp (-(1 - t) * x)) (Set.Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact exp_neg_integrableOn_Ioi _ (sub_pos.mpr ht)
  refine (h.integrable_indicator measurableSet_Ici).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  by_cases hx : 0 ≤ x
  · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hx), exponentialPDF_of_nonneg hx,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, one_mul, one_mul, ← Real.exp_add]
    congr 1
    ring
  · simp [exponentialPDF_of_neg (lt_of_not_ge hx), Set.indicator_of_notMem, hx]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X f : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- Exponential moments on either side of zero give an L² envelope for
the derivative of the exponential factor near zero. -/
theorem tilt_envelope (hX : MemLp X 2 μ)
    (hp : Integrable (fun ω ↦ Real.exp ((1 / 2) * X ω)) μ)
    (hn : Integrable (fun ω ↦ Real.exp ((-1 / 2) * X ω)) μ) :
    MemLp (fun ω ↦ |X ω| * Real.exp ((1 / 8) * |X ω|)) 2 μ := by
  have he := integrable_pow_abs_mul_exp_add_of_integrable_exp_mul (X := X) (μ := μ)
    (v := 0) (t := 1 / 2) (x := 1 / 4) (by simpa using hp)
    (by simpa [neg_div] using hn) (by norm_num) (by norm_num) 2
  have hmeas := hX.aemeasurable
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  refine he.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
  congr 2
  ring

/-- Differentiate the tilted integral at zero for any L² test, using
the two exponential moments for local domination. -/
theorem hasDerivAt_tiltIntegral (hf : MemLp f 2 μ) (hX : MemLp X 2 μ)
    (hp : Integrable (fun ω ↦ Real.exp ((1 / 2) * X ω)) μ)
    (hn : Integrable (fun ω ↦ Real.exp ((-1 / 2) * X ω)) μ) :
    HasDerivAt (fun t ↦ ∫ ω, f ω * Real.exp (t * X ω) ∂μ) μ[f * X] 0 := by
  let F (t : ℝ) (ω : Ω) := f ω * Real.exp (t * X ω)
  let G (t : ℝ) (ω : Ω) := f ω * (Real.exp (t * X ω) * X ω)
  let b (ω : Ω) := ‖f ω‖ * (|X ω| * Real.exp ((1 / 8) * |X ω|))
  have hb : Integrable b μ := hf.norm.integrable_mul (tilt_envelope hX hp hn)
  have hd (ω : Ω) (t : ℝ) : HasDerivAt (F · ω) (G t ω) t := by
    simpa only [F, G, one_mul] using
      (((hasDerivAt_id' t).mul_const (X ω)).exp.const_mul (f ω))
  have hbound (ω : Ω) (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) (1 / 8)) :
      ‖G t ω‖ ≤ b ω := by
    have ht' : |t| ≤ 1 / 8 := le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
    have htx : t * X ω ≤ (1 / 8) * |X ω| := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ht' (abs_nonneg _)
    simp only [G, b, norm_mul, Real.norm_eq_abs, Real.abs_exp]
    rw [mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htx) (abs_nonneg _)) (abs_nonneg _)
  have hmf := hf.aemeasurable
  have hmx := hX.aemeasurable
  have h : Integrable (F 0) μ := by simpa [F] using hf.integrable one_le_two
  have h' := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 8 by norm_num))
    (Eventually.of_forall fun t ↦ by unfold F; fun_prop) h (by unfold G; fun_prop)
    (Eventually.of_forall hbound) hb (Eventually.of_forall fun ω t _ ↦ hd ω t)
  simpa only [F, G, zero_mul, Real.exp_zero, one_mul, Pi.mul_apply] using h'.2

/-- Changing the rate of a block multiplies its product density by the
likelihood ratio used in `tiltMean`. -/
theorem block_density_change {k : ℕ} (x : Fin k → ℝ) (r t : ℝ) :
    (∏ a, exponentialPDFReal (r * (1 + t)) (x a)) =
      ((1 + t) ^ k * Real.exp ((-t) * (r * ∑ a, x a))) *
        ∏ a, exponentialPDFReal r (x a) := by
  have h (a : Fin k) : exponentialPDFReal (r * (1 + t)) (x a) =
      ((1 + t) * Real.exp ((-t) * (r * x a))) * exponentialPDFReal r (x a) := by
    simp only [exponentialPDFReal, gammaPDFReal, Real.rpow_one, Real.Gamma_one,
      div_one, sub_self, Real.rpow_zero, mul_one]
    split_ifs
    · rw [show -(r * (1 + t) * x a) = (-t) * (r * x a) + -(r * x a) by ring, Real.exp_add]
      ring
    · simp
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Relative perturbation of one rate by a factor `1 + t`. The count is
`k` and `X` is the rate times the sum in that block. -/
def tiltMean (μ : Measure Ω) (f X : Ω → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (1 + t) ^ k * ∫ ω, f ω * Real.exp ((-t) * X ω) ∂μ

/-- The relative rate derivative equals covariance with the centered score.
The sufficient statistic `X` has mean `k` and two exponential moments. -/
theorem hasDerivAt_tiltMean (hf : MemLp f 2 μ) (hX : MemLp X 2 μ)
    {k : ℕ} (hk : μ[X] = (k : ℝ))
    (hp : Integrable (fun ω ↦ Real.exp ((1 / 2) * X ω)) μ)
    (hn : Integrable (fun ω ↦ Real.exp ((-1 / 2) * X ω)) μ) :
    HasDerivAt (tiltMean μ f X k) cov[f, fun ω ↦ (k : ℝ) - X ω; μ] 0 := by
  have hi := hasDerivAt_tiltIntegral hf hX hp hn
  have hneg := (show HasDerivAt (fun t ↦ ∫ ω, f ω * Real.exp (t * X ω) ∂μ)
    μ[f * X] (-(0 : ℝ)) by simpa using hi).comp 0 (hasDerivAt_id' (0 : ℝ)).neg
  have hpow := ((hasDerivAt_id' (0 : ℝ)).const_add 1).pow k
  rw [covariance_const_sub_right (hX.integrable one_le_two), covariance_eq_sub hf hX, hk]
  convert (hpow.mul hneg) using 1
  · rfl
  · simp [Pi.mul_apply]
    ring

variable {ι : Type*} {l : ι → ℕ} {Z : (Σ i, Fin (l i)) → Ω → ℝ}

/-- For independent unit exponentials the likelihood ratio for one block
can be differentiated at the original rate for every L² test. -/
theorem hasDerivAt_blockTilt (hf : MemLp f 2 μ) (hZ : ∀ u, Measurable (Z u))
    (hlaw : ∀ u, HasLaw (Z u) (expMeasure 1) μ) (hind : iIndepFun Z μ) (i : ι) :
    HasDerivAt (tiltMean μ f (∑ a : Fin (l i), Z ⟨i, a⟩) (l i))
      cov[f, blockScore l Z i; μ] 0 := by
  have hZ₂ (u) := (hlaw u).memLp unitExp_stats.1
  have hsum : MemLp (∑ a : Fin (l i), Z ⟨i, a⟩) 2 μ :=
    memLp_finsetSum' _ fun a _ ↦ hZ₂ ⟨i, a⟩
  have hmean : μ[∑ a : Fin (l i), Z ⟨i, a⟩] = (l i : ℝ) := by
    have h := (blockScore_stats hlaw (fun _ _ hij ↦ hind.indepFun hij)).1 i
    unfold blockScore at h
    rw [integral_sub (integrable_const _) (hsum.integrable one_le_two),
      integral_const, probReal_univ, one_smul, sub_eq_zero] at h
    exact h.symm
  have hi : iIndepFun (fun a : Fin (l i) ↦ Z ⟨i, a⟩) μ :=
    hind.precomp (g := fun a : Fin (l i) ↦ ⟨i, a⟩) (by intro a b; simp)
  have he {t : ℝ} (ht : t < 1) :
      Integrable (fun ω ↦ Real.exp (t * (∑ a : Fin (l i), Z ⟨i, a⟩) ω)) μ :=
    hi.integrable_exp_mul_sum (fun _ ↦ hZ _)
      (fun a _ ↦ (hlaw ⟨i, a⟩).integrable_comp (unitExp_integrable_exp ht))
  exact hasDerivAt_tiltMean hf hsum hmean (he (by norm_num)) (he (by norm_num))

end Differentiation

section Channel

variable {ι Ω : Type*} {R : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {l : ι → ℕ} {Z : (Σ i, Fin (l i)) → Ω → ℝ} {f : Ω → ℝ}

variable (R μ l Z f) in
/-- The derivative at zero as one rate varies by a factor `1 + t`, using
the likelihood ratio under the current conditional observation law. -/
def tiltDerivative (i : ι) (ω : Ω) : ℝ :=
  deriv (tiltMean (condExpKernel μ R ω) f (∑ a : Fin (l i), Z ⟨i, a⟩) (l i)) 0

/-- At zero perturbation the tilted mean is the actual conditional expectation. -/
theorem tiltMean_cond_zero (hR : R ≤ mΩ) (hf : Integrable f μ) (X : Ω → ℝ) (k : ℕ) :
    (fun ω ↦ tiltMean (condExpKernel μ R ω) f X k 0) =ᵐ[μ] μ[f | R] := by
  simpa [tiltMean] using (condExp_ae_eq_integral_condExpKernel hR hf).symm

/-- Conditional unit exponential laws and independence give all score
identities for the relative rate derivative of the tilted mean. -/
theorem ScoreSpec.of_independent (hR : R ≤ mΩ) (hf : MemLp f 2 μ)
    (hZ : ∀ u, Measurable (Z u))
    (hlaw : ∀ᵐ ω ∂μ, ∀ u, HasLaw (Z u) (expMeasure 1) (condExpKernel μ R ω))
    (hind : ∀ᵐ ω ∂μ, iIndepFun Z (condExpKernel μ R ω)) :
    ScoreSpec μ R l f (blockScore l Z) (tiltDerivative R μ l Z f) := by
  have hs := ScoreSpec.of_unitExponentials (f := f)
    (D := fun i ↦ condCov μ R f (blockScore l Z i)) hR hZ hlaw
    (hind.mono fun _ hi _ _ hij ↦ hi.indepFun hij) (fun _ ↦ EventuallyEq.rfl)
  refine ⟨hs.squareIntegrable, hs.orthogonal, hs.variance, fun i ↦ ?_⟩
  refine EventuallyEq.trans ?_ (condCov_eq_kernel hR hf (hs.squareIntegrable i)).symm
  filter_upwards [memLp_condExpKernel R hf, hlaw, hind] with ω htest hl hi
  exact (hasDerivAt_blockTilt htest hZ hl hi i).deriv

/-- Given positive known rates and conditionally independent exponential
observations, the block scores and relative derivatives satisfy `ScoreSpec`. -/
theorem ScoreSpec.of_exponentials [Fintype ι] {r : ι → Ω → ℝ}
    {U : (Σ i, Fin (l i)) → Ω → ℝ} (hR : R ≤ mΩ) (hf : MemLp f 2 μ)
    (hr : ∀ i, Measurable[R] (r i)) (hp : ∀ᵐ ω ∂μ, ∀ i, 0 < r i ω)
    (hU : ∀ u, Measurable (U u))
    (hlaw : ∀ᵐ ω ∂μ, ∀ u, HasLaw (U u) (expMeasure (r u.1 ω)) (condExpKernel μ R ω))
    (hind : ∀ᵐ ω ∂μ, iIndepFun U (condExpKernel μ R ω)) :
    ScoreSpec μ R l f
      (fun i ω ↦ (l i : ℝ) - r i ω * ∑ a : Fin (l i), U ⟨i, a⟩ ω)
      (tiltDerivative R μ l (fun u ω ↦ r u.1 ω * U u ω) f) := by
  let X (u : Σ i, Fin (l i)) (ω : Ω) := r u.1 ω * U u ω
  have he : ∀ᵐ ω ∂μ, ∀ u, X u =ᵐ[condExpKernel μ R ω] fun x ↦ r u.1 ω * U u x := by
    filter_upwards [ae_all_iff.mpr fun i ↦ known_in_kernel (μ := μ) hR (hr i)] with ω h
    exact fun u ↦ (h u.1).mono fun x hx ↦ congrArg (· * U u x) hx
  have hX (u) : Measurable (X u) := ((hr u.1).mono hR le_rfl).mul (hU u)
  have hscore : blockScore l X =
      fun i ω ↦ (l i : ℝ) - r i ω * ∑ a : Fin (l i), U ⟨i, a⟩ ω :=
    funext (blockScore_mul l r U)
  rw [← hscore]
  refine ScoreSpec.of_independent hR hf hX ?_ ?_
  · filter_upwards [hp, he, hlaw] with ω hpos heq hl
    exact fun u ↦ (scaled_exponential (hpos u.1) (hl u)).congr (heq u)
  · filter_upwards [he, hind] with ω heq hi
    exact (iIndepFun_congr heq).mpr (hi.comp (fun u x ↦ r u.1 ω * x)
      (fun _ ↦ measurable_const.mul measurable_id))

end Channel

section Iteration

/-- Numerical recursion with a possibly sharper initial ratio `a` and
batch factors `c j ≤ a / (1 + j * a)`. Only steps before `n` are needed. -/
theorem iterate_ratio {V c : ℕ → ℝ} {a : ℝ} (n : ℕ) (ha : 0 ≤ a)
    (hv : ∀ j, 0 ≤ V j)
    (hc : ∀ j < n, c j ≤ a / (1 + j * a))
    (hstep : ∀ j < n, V j ≤ (1 + c j) * V (j + 1)) :
    V 0 / (1 + n * a) ≤ V n := by
  have h (k : ℕ) (hk : k ≤ n) : V 0 ≤ (1 + k * a) * V k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hpos : 0 < 1 + k * a := by positivity
      calc
        _ ≤ (1 + k * a) * V k := ih (Nat.le_of_succ_le hk)
        _ ≤ (1 + k * a) * ((1 + c k) * V (k + 1)) :=
          mul_le_mul_of_nonneg_left (hstep k hk) hpos.le
        _ ≤ (1 + k * a) * ((1 + a / (1 + k * a)) * V (k + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (add_le_add_right (hc k hk) _) (hv _)) hpos.le
        _ = _ := by rw [Nat.cast_succ]; field_simp; ring
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact h n le_rfl

variable {Ω : Type*} {A P U R : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℝ}

/-- A bound at the end of a batch gives the paper's bound after any prefix
whose information `P` is contained in the completed information `U`. -/
theorem within_batch (hPU : P ≤ U) (hU : U ≤ mΩ) (hF : MemLp F 2 μ) (j : ℕ)
    (hend : Var[F; μ] / (1 + ((j + 1 : ℕ) : ℝ)) ≤ μ[Var[F; μ | U]]) :
    Var[F; μ] / (2 + (j : ℝ)) ≤ μ[Var[F; μ | P]] := by
  rw [Nat.cast_succ, show (1 : ℝ) + (j + 1) = 2 + j by ring] at hend
  exact hend.trans (average_condVar_antitone hPU hU hF)

variable [StandardBorelSpace Ω]

/-- Averaging the pointwise contraction over the past `P` gives a one-step
recursion for expected conditional variances. -/
theorem average_contraction (hPU : P ≤ U) (hU : U ≤ mΩ) (hPR : P ≤ R) (hR : R ≤ mΩ)
    (hF : MemLp F 2 μ) (hFR : AEStronglyMeasurable[R] F μ) {c : ℝ} (hc : 0 ≤ c)
    (hg : Var[μ[μ[F | U] | R]; μ | P] ≤ᵐ[μ] c • μ[Var[μ[F | U]; μ | R] | P]) :
    μ[Var[F; μ | P]] ≤ (1 + c) * μ[Var[F; μ | U]] := by
  have h := condVar_contraction hPU hU hPR hR hF hFR hc hg
  have hi := integral_mono_ae integrable_condVar (integrable_condExp.smul (1 + c)) h
  simpa only [Pi.smul_apply, smul_eq_mul, integral_const_mul,
    integral_condExp (hPU.trans hU)] using hi

/-- Iteration for a filtration `G` of completed batches and radius information
`A`. A variance inequality for each projected test gives retention from any
initial past, with `a` bounding the initial ratios. -/
theorem retain_of_variance (G : Filtration ℕ mΩ) (n : ℕ) (hA : A ≤ mΩ)
    (hF : MemLp F 2 μ) (hFA : AEStronglyMeasurable[A] F μ)
    {a : ℝ} (ha : 0 ≤ a) {c : ℕ → ℝ}
    (hc : ∀ j < n, 0 ≤ c j) (hcap : ∀ j < n, c j ≤ a / (1 + j * a))
    (hg : ∀ j < n, Var[μ[μ[F | G (j + 1)] | G j ⊔ A]; μ | G j] ≤ᵐ[μ]
      c j • μ[Var[μ[F | G (j + 1)]; μ | G j ⊔ A] | G j]) :
    μ[Var[F; μ | G 0]] / (1 + n * a) ≤ μ[Var[F; μ | G n]] := by
  refine iterate_ratio (V := fun j ↦ μ[Var[F; μ | G j]]) n ha
    (fun j ↦ integral_nonneg_of_ae (condVar_nonneg μ (G j) F)) hcap ?_
  intro j hj
  exact average_contraction (G.mono (Nat.le_succ j)) (G.le _) le_sup_left
    (sup_le (G.le j) hA) hF (hFA.mono le_sup_right) (hc j hj) (hg j hj)

variable {ι : Type*} [Fintype ι] [Nonempty ι] {m l : ι → ℕ}
  {S D : ℕ → ι → Ω → ℝ}

/-- The full score-to-retention implication for arbitrary block sizes.
`S j` and `D j` satisfy the conditional score identities for the posterior
test and `hBL` is its conditional Brascamp–Lieb inequality. -/
theorem retain_of_scores_ratio (G : Filtration ℕ mΩ) (n : ℕ) (hA : A ≤ mΩ)
    (hF : MemLp F 2 μ) (hFA : AEStronglyMeasurable[A] F μ)
    (hm : ∀ i, 0 < m i) {a : ℝ} (ha : 0 ≤ a)
    (hl : ∀ i, (l i : ℝ) ≤ a * ((m i : ℝ) - 1))
    (hs : ∀ j < n, ScoreSpec μ (G j ⊔ A) l (μ[F | G (j + 1)]) (S j) (D j))
    (hBL : ∀ j < n, Var[μ[μ[F | G (j + 1)] | G j ⊔ A]; μ | G j] ≤ᵐ[μ]
      μ[energy m l j (D j) | G j]) :
    μ[Var[F; μ | G 0]] / (1 + n * a) ≤ μ[Var[F; μ | G n]] := by
  refine retain_of_variance G n hA hF hFA ha (c := maxFactor m l)
    (fun j _ ↦ maxFactor_nonneg hm l j) (fun j _ ↦ maxFactor_le_of_ratio ha hl j) ?_
  intro j hj
  exact (hs j hj).condVar_le (sup_le (G.le j) hA) (hF.condExp one_le_two) hm j (hBL j hj)

/-- With trivial initial past and at most `m i - 1` samples per block, the
expected conditional variance after `n` batches is at least `Var[F] / (1 + n)`. -/
theorem retain_of_scores (G : Filtration ℕ mΩ) (n : ℕ) (h₀ : G 0 = ⊥) (hA : A ≤ mΩ)
    (hF : MemLp F 2 μ) (hFA : AEStronglyMeasurable[A] F μ)
    (hl : ∀ i, l i + 1 ≤ m i)
    (hs : ∀ j < n, ScoreSpec μ (G j ⊔ A) l (μ[F | G (j + 1)]) (S j) (D j))
    (hBL : ∀ j < n, Var[μ[μ[F | G (j + 1)] | G j ⊔ A]; μ | G j] ≤ᵐ[μ]
      μ[energy m l j (D j) | G j]) :
    Var[F; μ] / (1 + (n : ℝ)) ≤ μ[Var[F; μ | G n]] := by
  have hm (i : ι) : 0 < m i := (Nat.succ_pos _).trans_le (hl i)
  have h (i : ι) : (l i : ℝ) ≤ 1 * ((m i : ℝ) - 1) := by
    rw [one_mul, le_sub_iff_add_le]
    exact_mod_cast hl i
  have hv := retain_of_scores_ratio G n hA hF hFA hm zero_le_one h hs hBL
  simpa [h₀, condVar_bot hF.aemeasurable] using hv

/-- Half-batches of independent conditional exponentials. The rates `r` are
positive and known from `A`. The only variance input `hBL` is Brascamp–Lieb
for the projected test, using the derivative under relative rate changes.
The initial past is trivial. -/
theorem retain_exponential (G : Filtration ℕ mΩ) (n : ℕ) (h₀ : G 0 = ⊥) (hA : A ≤ mΩ)
    (hF : MemLp F 2 μ) (hFA : AEStronglyMeasurable[A] F μ)
    (hm : ∀ i, 0 < m i) (hl : ∀ i, l i = m i / 2)
    {r : ι → Ω → ℝ} (hr : ∀ i, Measurable[A] (r i)) (hp : ∀ᵐ ω ∂μ, ∀ i, 0 < r i ω)
    {U : ℕ → (Σ i, Fin (l i)) → Ω → ℝ} (hU : ∀ j < n, ∀ u, Measurable (U j u))
    (hlaw : ∀ j < n, ∀ᵐ ω ∂μ, ∀ u,
      HasLaw (U j u) (expMeasure (r u.1 ω)) (condExpKernel μ (G j ⊔ A) ω))
    (hind : ∀ j < n, ∀ᵐ ω ∂μ, iIndepFun (U j) (condExpKernel μ (G j ⊔ A) ω))
    (hBL : ∀ j < n, Var[μ[μ[F | G (j + 1)] | G j ⊔ A]; μ | G j] ≤ᵐ[μ]
      μ[energy m l j (tiltDerivative (G j ⊔ A) μ l
        (fun u ω ↦ r u.1 ω * U j u ω) (μ[F | G (j + 1)])) | G j]) :
    Var[F; μ] / (1 + (n : ℝ)) ≤ μ[Var[F; μ | G n]] := by
  have hsize (i : ι) : l i + 1 ≤ m i := by
    rw [hl i]
    have := hm i
    omega
  refine retain_of_scores G n h₀ hA hF hFA hsize
    (S := fun j i ω ↦ (l i : ℝ) - r i ω * ∑ a : Fin (l i), U j ⟨i, a⟩ ω) ?_ hBL
  intro j hj
  exact ScoreSpec.of_exponentials (sup_le (G.le j) hA) (hF.condExp one_le_two)
    (fun i ↦ (hr i).mono le_sup_right le_rfl) hp (hU j hj) (hlaw j hj) (hind j hj)

end Iteration

end BlockMax.Retain
