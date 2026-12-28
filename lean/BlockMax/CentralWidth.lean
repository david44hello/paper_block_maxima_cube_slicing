-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.RelativeProof
public import BlockMax.ScaleDet
public import BlockMax.PrefixDefs
public import BlockMax.FixedRate

/-!
# A central event for the radii and widths at bounded signal

Version 1.00. The same window retains probability and controls the discarded
second moment for each block, uniformly over normalized admissible bodies.
-/

@[expose] public section
noncomputable section
namespace BlockMax.CentralWidth

open MeasureTheory ProbabilityTheory Filter Set Matrix

variable {k d : ℕ} {P : Set (Radii k)} {J R : ℝ}

/-- All radii and permitted widths lie within `J * FixedRate.step d` of one. -/
def good (P : Set (Radii k)) (d : ℕ) (J : ℝ) : Set (Radii k) :=
  {r | ∀ i, |r i - 1| ≤ J * FixedRate.step d ∧ |width P i r - 1| ≤ J * FixedRate.step d}

/-- Admissibility makes each section width measurable on the entire radius space. -/
private theorem width_measurable (hP : Admissible P) (i : Fin k) :
    Measurable (width P i) := by
  rw [Independent.width_eq_sectionWidth hP]
  exact (Independent.compactDownSet hP).measurable_width i

/-- For admissible `P`, the central event is measurable for every size and cutoff. -/
theorem measurableSet_good (hP : Admissible P) : MeasurableSet (good P d J) := by
  rw [good, ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  exact (measurableSet_le ((measurable_pi_apply i).sub_const _).abs measurable_const).inter
    (measurableSet_le ((width_measurable hP i).sub_const _).abs measurable_const)

open scoped MatrixOrder in
/-- For admissible `P` and positive `k,d`, the largest directional variance is at most
the sum of the coordinate variances, by Cauchy–Schwarz on a Gram factor. -/
private theorem sigma_sq_le_trace (hP : Admissible P) (hk : 1 ≤ k) (hd : 0 < d) :
    sigma P d ^ 2 ≤ (gamma P d).trace := by
  obtain ⟨_, u, hu, he, _⟩ := sigma_spec hk hP hd
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (gamma_positive hP hd).posSemidef.nonneg
  rw [← he, hB, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, trace_mul_comm]
  change (∑ i, (B i ⬝ᵥ u) * (B i ⬝ᵥ u)) ≤ ∑ i, (B * Bᵀ) i i
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B i) u
  rw [show ∑ j, u j ^ 2 = 1 from hu, mul_one] at h
  simpa only [dotProduct, Matrix.mul_apply, transpose_apply, sq] using h

/-- For a positive semidefinite matrix and nonnegative rate, a log determinant
bound controls every scaled eigenvalue and hence their sum. -/
private theorem rate_mul_trace_le {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (h : Real.log (1 + t • A).det ≤ R) :
    t * A.trace ≤ k * Real.exp R := by
  rw [ScaleDet.logdet_one_add_smul_eq_sum hA ht] at h
  have hn (i : Fin k) : 1 ≤ 1 + t * hA.isHermitian.eigenvalues i :=
    le_add_of_nonneg_right (mul_nonneg ht (hA.eigenvalues_nonneg i))
  have he (i : Fin k) : t * hA.isHermitian.eigenvalues i ≤ Real.exp R := by
    refine (le_add_of_nonneg_left zero_le_one).trans ?_
    apply (Real.log_le_iff_le_exp (zero_lt_one.trans_le (hn i))).mp
    exact (Finset.single_le_sum (fun j _ => Real.log_nonneg (hn j))
      (Finset.mem_univ i)).trans h
  rw [hA.isHermitian.trace_eq_sum_eigenvalues, Finset.mul_sum]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => he i).trans_eq (by simp)

/-- For positive block count, size and rate, bounded signal places the directional
scale of an admissible body within a fixed multiple of the midpoint step. -/
theorem sigma_le_step (hP : Admissible P) (hk : 1 ≤ k) (hd : 0 < d)
    (ht : 0 < FixedRate.rate d) (hR : signal P d ≤ R) :
    sigma P d ≤ Real.sqrt (k * Real.exp R) * FixedRate.step d := by
  have h := (mul_le_mul_of_nonneg_left (sigma_sq_le_trace hP hk hd) ht.le).trans
    (rate_mul_trace_le (gamma_positive hP hd).posSemidef ht.le hR)
  rw [FixedRate.step, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos_of_pos ht)]
  apply Real.le_sqrt_of_sq_le
  rwa [mul_pow, Real.sq_sqrt ht.le, mul_comm]

/-- For positive `k` and standard deviation bound `s`, a window about one that
allows for the mean shift and `√(4k) * s` has tail probability at most `1/(4k)`. -/
private theorem chebyshev_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (hk : 1 ≤ k)
    {s T : ℝ} (hs : 0 < s) (hv : Var[X; μ] ≤ s ^ 2)
    (hT : |μ[X] - 1| + Real.sqrt (4 * k) * s ≤ T) :
    μ.real {x | T < |X x - 1|} ≤ 1 / (4 * k : ℝ) := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hb : 0 < Real.sqrt (4 * k) * s := by positivity
  have h := meas_ge_le_variance_div_sq hX hb
  have hn : 0 ≤ Var[X; μ] / (Real.sqrt (4 * k) * s) ^ 2 :=
    div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  refine (measureReal_mono ?_).trans ((ENNReal.toReal_le_of_le_ofReal hn h).trans ?_)
  · intro x hx
    change T < |X x - 1| at hx
    change Real.sqrt (4 * k) * s ≤ |X x - μ[X]|
    linarith only [hT, hx, abs_sub_le (X x) μ[X] 1]
  · rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (div_le_div_of_nonneg_right hv (by positivity : 0 ≤ 4 * (k : ℝ) * s ^ 2)).trans_eq
      (by field_simp)

local notation "ν" => uniform (body P (equal k d))
local notation "σ" => sigma P d

/-- The common mean displacement bound plus a Chebyshev margin for the widths. -/
private def cutoff (k : ℕ) : ℝ :=
  Leverage.C k + k / Leverage.c k + 2 * Real.sqrt (4 * k)

/-- For `k ≥ 1` equal blocks of size at least two in a normalized admissible
body, the union of all radius and width tails has probability at most one half. -/
private theorem bad_le_half (hP : Admissible P) (h1 : AtOne P) (hk : 1 ≤ k) (hd : 2 ≤ d) :
    (ν).real (bad P d (cutoff k)) ≤ 1 / 2 := by
  have hd' : 0 < d := by omega
  have hm : ∀ i, 0 < equal k d i := fun _ => hd'
  let _ := hP.uniform_probability hm
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs := (sigma_spec hk hP hd').1
  obtain ⟨hscale, hr⟩ := Leverage.relinput hP h1 hk hd
  have hc := Leverage.c_pos k
  have hw := (Independent.blockData_atOne hP h1 (equal k d)).width_mean_le
    hk' hc hscale (fun j t ht => (Independent.cdf hP (equal k d) j t ht).le) hr
  let T := cutoff k * σ
  let E (i : Fin k) := {x : Point (equal k d) | T < |radius x i - 1|} ∪
    {x | T < |permitted P i x - 1|}
  have hcov : bad P d (cutoff k) ⊆ ⋃ i, E i := by
    rintro x ⟨i, hi⟩
    exact mem_iUnion.mpr ⟨i, lt_max_iff.mp hi⟩
  have htail (i : Fin k) : (ν).real (E i) ≤ 1 / (4 * k) + 1 / (4 * k) := by
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · have hX : MemLp (fun x => radius x i) 2 ν :=
        hP.continuous_l2 hm ((continuous_apply i).comp continuous_radius)
      apply chebyshev_one hX hk hs (Leverage.variance_radius_le hP hk hd' i)
      unfold T cutoff
      linarith only [hr i, mul_nonneg (div_nonneg hk'.le hc.le) hs.le,
        mul_nonneg (Real.sqrt_nonneg (4 * k)) hs.le]
    · have hv : Var[permitted P i; ν] ≤ (2 * σ) ^ 2 := by
        rw [variance_permitted hP hm i]
        exact (Real.sqrt_le_iff.mp (width_le_sigma hP hk hd i)).2
      apply chebyshev_one (hP.permitted_memLp hm i) hk (by positivity) hv
      unfold T cutoff
      linarith only [hw i]
  refine (measureReal_mono hcov).trans ((measureReal_iUnion_fintype_le E).trans
    ((Finset.sum_le_sum fun i _ => htail i).trans_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- A window containing the `L * sigma` window can discard only points in `bad P d L`. -/
private theorem preimage_compl_subset_bad {L : ℝ} (h : L * σ ≤ J * FixedRate.step d) :
    (radius (m := equal k d)) ⁻¹' (good P d J)ᶜ ⊆ bad P d L := by
  intro x hx
  by_contra hbad
  apply hx
  intro i
  have hi : max |radius x i - 1| |permitted P i x - 1| ≤ L * σ :=
    le_of_not_gt fun hi => hbad ⟨i, hi⟩
  exact max_le_iff.mp (hi.trans h)

/-- With fixed positive block count and signal bound, one cutoff works for all large
equal sizes and all admissible bodies normalized at one. The event has mass at least
one half and loses at most one sixteenth of the maximal variance for each width. -/
theorem central_event :
    ∀ k : ℕ, 1 ≤ k → ∀ R : ℝ, 0 < R → ∃ J : ℝ, 1 ≤ J ∧
      ∀ᶠ d : ℕ in atTop, ∀ P : Set (Radii k), Admissible P → AtOne P → signal P d ≤ R →
        let μ := PrefixLaw.radiiLaw P (equal k d)
        let S := good P d J
        1 / 2 ≤ μ.real S ∧ ∀ j : Fin k,
          (∫ r in Sᶜ, (width P j r - meanWidth P (equal k d) j) ^ 2 ∂μ) ≤
            (1 / 16) * maxVar P d := by
  intro k hk R _hR
  obtain ⟨L₀, hL₀, hcost⟩ := common_variance k hk (1 / 16) (by norm_num)
  let L := max L₀ (cutoff k)
  let J := max 1 (L * Real.sqrt (k * Real.exp R))
  refine ⟨J, le_max_left _ _, ?_⟩
  filter_upwards [hcost, FixedRate.eventually_rate] with d htail hrate
  obtain ⟨hd, ht, hstep, _⟩ := hrate
  have hd₂ : 2 ≤ d := by omega
  have hd' : 0 < d := by omega
  intro P hP h1 hsignal
  have hm : ∀ i, 0 < equal k d i := fun _ => hd'
  let _ := hP.uniform_probability hm
  have hrad := (continuous_radius (m := equal k d)).measurable
  have hS : MeasurableSet (good P d J) := measurableSet_good hP
  have hL : 0 < L := hL₀.trans_le (le_max_left _ _)
  have hfit {l : ℝ} (hl : l ≤ L) : l * sigma P d ≤ J * FixedRate.step d := by
    calc
      _ ≤ L * sigma P d := mul_le_mul_of_nonneg_right hl (sigma_spec hk hP hd').1.le
      _ ≤ L * (Real.sqrt (k * Real.exp R) * FixedRate.step d) :=
        mul_le_mul_of_nonneg_left (sigma_le_step hP hk hd' ht hsignal) hL.le
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hstep.le
  dsimp only
  constructor
  · rw [PrefixLaw.radiiLaw, map_measureReal_apply hrad hS]
    have hsub := preimage_compl_subset_bad (hfit (le_max_right L₀ (cutoff k)))
    have h := (measureReal_mono hsub).trans (bad_le_half hP h1 hk hd₂)
    rw [preimage_compl, probReal_compl_eq_one_sub (hS.preimage hrad)] at h
    linarith only [h]
  · intro j
    have hf : Measurable (fun r => (width P j r - meanWidth P (equal k d) j) ^ 2) :=
      ((width_measurable hP j).sub_const _).pow_const _
    rw [PrefixLaw.radiiLaw, setIntegral_map hS.compl hf.aestronglyMeasurable hrad.aemeasurable]
    have hi := ((hP.permitted_memLp hm j).sub (memLp_const (meanWidth P (equal k d) j))).integrable_sq
    have hsub := preimage_compl_subset_bad (hfit (le_max_left L₀ (cutoff k)))
    refine le_trans ?_ (htail P hP h1 j)
    exact setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
      hsub.eventuallySubset

end BlockMax.CentralWidth
