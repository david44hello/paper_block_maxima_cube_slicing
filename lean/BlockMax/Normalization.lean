-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Budget
public import BlockMax.MidpointLaw

@[expose] public section
noncomputable section
open MeasureTheory Matrix
namespace BlockMax

variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

def normalizer (P : Set (Radii k)) (m : Fin k → ℕ) :=
  ∑ i, (m i : ℝ) * Real.log (second P m i)

def pivotMean {ι : Type} [Fintype ι] [DecidableEq ι] (K : Set (ι → ℝ)) :=
  ∫ s, midDensity K s * Real.log ((3:ℝ) • cov (slice K s)).det

theorem combined_identity (hP : Admissible P) (hm : ∀ i, 0 < m i) :
    combined (body P m) = entropyGain (body P m) + covarianceGain (body P m) :=
  MidpointLaw.combined_eq_of_compact (hP.body_compact m) (hP.volume_pos hm)

lemma CovFormula.log_cov (hf : CovFormula P m) (hP : Admissible P) (hm : ∀ i, 0 < m i) :
    Real.log (cov (body P m)).det =
      normalizer P m - (Fintype.card (Coord m) : ℝ) * Real.log 3 := by
  rw [hf.logdet hP hm, normalizer, dimension, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => mul_sub _ _ _

lemma scaled_logdet {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : 0 < A.det) :
    Real.log ((3 : ℝ) • A).det = Fintype.card ι * Real.log 3 + Real.log A.det := by
  rw [Matrix.det_smul, Real.log_mul (by positivity) hA.ne', Real.log_pow]

theorem pivotMean_eq {ι : Type} [Fintype ι] [DecidableEq ι] {K : Set (ι → ℝ)}
    (hK : IsCompact K) (hV : 0 < volume K) :
    pivotMean K = (Fintype.card ι : ℝ) * Real.log 3 +
      ∫ s, midDensity K s * Real.log (cov (slice K s)).det := by
  have hconst := (MidpointLaw.integrable_midDensity hK hV).mul_const
    ((Fintype.card ι : ℝ) * Real.log 3)
  have hlog := MidpointLaw.integrable_midDensity_mul_log_det_cov_slice hK hV
  unfold pivotMean
  calc
    _ = ∫ s, midDensity K s * (Fintype.card ι * Real.log 3) +
          midDensity K s * Real.log (cov (slice K s)).det := by
      apply integral_congr_ae
      filter_upwards with s
      by_cases h : volume (slice K s) = 0
      · simp [midDensity,measureReal_def,h]
      have hd := MidpointLaw.cov_posDef (MidpointLaw.isCompact_slice hK s)
        (pos_of_ne_zero h)
      rw [scaled_logdet hd.det_pos, mul_add]
    _ = _ := by rw [integral_add hconst hlog, integral_mul_const,
      MidpointLaw.integral_midDensity hK hV, one_mul]

theorem normalized_gap (hP : Admissible P) (hm : ∀ i, 0 < m i) (hf : CovFormula P m) :
    gap (body P m) = 2 * (Real.log (volume.real (body P m)) -
      (Fintype.card (Coord m) : ℝ) * Real.log 2) - normalizer P m := by
  have h12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12:ℝ) = 2^2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Nat.cast_ofNat]
  rw [gap, hf.log_cov hP hm, h12]
  ring

theorem normalized_A (hP : Admissible P) (hm : ∀ i, 0 < m i) (hf : CovFormula P m) :
    entropyGain (body P m) =
      2 * midEntropy (body P m) - Fintype.card (Coord m) - normalizer P m := by
  have hd := MidpointLaw.cov_posDef (hP.body_compact m) (hP.volume_pos hm)
  rw [entropyGain, scaled_logdet hd.det_pos, hf.log_cov hP hm]
  ring

theorem normalized_B (hP : Admissible P) (hm : ∀ i, 0 < m i) (hf : CovFormula P m) :
    covarianceGain (body P m) =
      Fintype.card (Coord m) + pivotMean (body P m) - normalizer P m := by
  rw [covarianceGain, hf.log_cov hP hm, pivotMean_eq (hP.body_compact m) (hP.volume_pos hm)]
  ring

end BlockMax
