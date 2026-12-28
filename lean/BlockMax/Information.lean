-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.EntropyBudget
public import BlockMax.KernelMass
public import BlockMax.ScaleDet

@[expose] public section
noncomputable section

open MeasureTheory Matrix Filter Set
open scoped ENNReal
namespace BlockMax.EntropyTest
open PairLaw KernelMass PrefixLaw FaceDensity FixedRate
variable {k d : ℕ} {P : Set (Radii k)} {L C : ℝ}
local notation "m" => equal k d
local notation "ν" => pairs (body P (equal k d))

def waste (k : ℕ) : ℝ := budget k + k * (2*k*k + (k:ℝ)/2)

theorem price_lower (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d)
    (hL : L ≤ signal P d) {c : Input m → ℝ} (hc : Measurable c)
    (hv : Valid P c L C) (hn : ∀ᵐ z ∂ν, 0 ≤ c (run z))
    (hi : Integrable (fun z => c (run z)) ν) (hC : 0 ≤ C) :
    L + (Fintype.card (Coord m):ℝ)/2 ≤
      midEntropy (body P m) + (∫ z, c (run z) ∂ν) + C + waste k := by
  have h := actual_bound hP h1 hd hc hv hn hi hC
  let p := (labelsLaw m).real {A | distinct A}
  have hd' : 0 < d := by omega
  have hm : ∀ i, 0 < m i := fun _ => hd'
  let _ := labels_probability hm
  have hp : p ≤ 1 := by
    have he := measureReal_mono (μ := labelsLaw m) (subset_univ {A | distinct A})
    rwa [probReal_univ] at he
  have hq : 1-p ≤ k/(d:ℝ) := by
    have : 1 - (k:ℝ)/d ≤ p := prob_distinct k hd'
    linarith
  have hb : 0 ≤ budget k := by unfold budget; positivity
  have hl : L + (k:ℝ)*d/2 ≤ d*(2*k*k+(k:ℝ)/2) := by
    linarith only [hL,rough_signal hP h1 hd]
  have hu := (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hp)).trans
    (mul_le_mul_of_nonneg_right hq (by positivity))
  have he : (k:ℝ)/d * (d*(2*k*k+(k:ℝ)/2)) = k * (2*k*k+(k:ℝ)/2) := by field_simp
  have hcard : (Fintype.card (Coord m):ℝ) = k*(d:ℝ) := by
    have h' : Fintype.card (Coord m) = ∑ _ : Fin k,d := by
      rw [Fintype.card_sigma]
      exact Finset.sum_congr rfl fun _ _ => Fintype.card_fin d
    simp [h']
  rw [hcard]
  change p * (L + (k:ℝ)*d/2 - budget k) ≤ _ at h
  unfold waste
  linarith only [h,hu,he,mul_le_mul_of_nonneg_right hp hb]

def penalty (P : Set (Radii k)) (d : ℕ) (T : Point (equal k d) → Radii k)
    (z : Input (equal k d)) : ℝ :=
  Gaussian.energy (gamma P d) (rate d) (Ridge.average P d) (T z.2.2 - z.2.1) z.1 / 2

lemma penalty_meas (P : Set (Radii k)) {T : Point m → Radii k} (hT : Measurable T) :
    Measurable (penalty P d T) := by
  unfold penalty Gaussian.energy
  exact (((Ridge.quad_cont _).measurable.comp (measurable_fst.sub_const _)).add
    (measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ =>
      (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp ((hT.comp measurable_snd.snd).sub
          measurable_snd.fst))).pow_const 2)))).div_const _

theorem valid_penalty (hk : 1 ≤ k) (hP : Admissible P) (h1 : AtOne P)
    (hd : 2 ≤ d) (ht : 0 < rate d) (T : Point m → Radii k) :
    Valid P (penalty P d T) (signal P d / 2) (factor k) := by
  intro x
  have hm : ∀ i, 0 < m i := fun _ => show 0 < d by omega
  let _ := radii_probability hP hm
  refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal (factor k)) ?_) (by simp)
  intro s
  exact KernelMass.bound hk hP h1 hd ht (Ridge.average P d) (T x - s)

def estLoss (d : ℕ) (T : Point (equal k d) → Radii k)
    (p : Pair (Coord (equal k d))) :=
  rate d * ∑ i, (radius p.1 i + radius p.2 i - T (mid p) i)^2

/-- A uniformly bounded squared loss in units of the inverse information scale
suffices for the lower bound on differential entropy. -/
theorem entropy_lower (hk : 1 ≤ k) (hP : Admissible P) (h1 : AtOne P)
    (hd : 2 ≤ d) (ht : 0 < rate d) {T : Point m → Radii k} (hT : Measurable T)
    (hi : Integrable (estLoss d T) ν)
    (hl : (∫ p, estLoss d T p ∂ν) ≤ C) :
    signal P d - (k+C+2*(factor k + waste k)) ≤
      2 * midEntropy (body P m) - (Fintype.card (Coord m):ℝ) := by
  have hd' : 0 < d := by omega
  have hm : ∀ i, 0 < m i := fun _ => hd'
  let _ := hP.uniform_probability hm
  let G := gamma P d
  let F := fun x : Point m => Ridge.quad G (radius x - Ridge.average P d)
  have hF : Continuous F := (Ridge.quad_cont G).comp (continuous_radius.sub continuous_const)
  have hfi := (hP.continuous_l2 hm hF).integrable one_le_two
  have he : (∫ x, F x ∂uniform (body P m)) = k := by
    unfold F G
    rw [Ridge.trace_mean hP hd',nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (gamma_positive hP hd').det_pos.ne'),trace_one,Fintype.card_fin]
  have hf : Integrable (fun p => F p.1) ν := hfi.comp_fst _
  have he' : (∫ p, F p.1 ∂ν) = k := by
    rw [pairs,integral_fun_fst F,probReal_univ,one_smul,he]
  have hp : (fun p => penalty P d T (run p)) = fun p => (F p.1 + estLoss d T p)/2 := by
    funext p
    simp only [penalty,Gaussian.energy,run,Pi.sub_apply,estLoss,F,G,sub_sub_eq_add_sub]
  have hpi : Integrable (fun p => penalty P d T (run p)) ν := hp.symm ▸
    (show Integrable (fun p => (F p.1 + estLoss d T p)/2) ν from (hf.add hi).div_const 2)
  have hn : ∀ᵐ p ∂ν, 0 ≤ penalty P d T (run p) := by
    filter_upwards with p
    exact div_nonneg (add_nonneg (Ridge.nn (gamma_positive hP hd') _)
      (mul_nonneg ht.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (by norm_num)
  have hs : 0 ≤ signal P d := by
    change 0 ≤ Real.log (1 + rate d • gamma P d).det
    rw [ScaleDet.logdet_one_add_smul_eq_sum
      (gamma_positive hP hd').posSemidef ht.le]
    exact Finset.sum_nonneg fun i _ => Real.log_nonneg (le_add_of_nonneg_right
      (mul_nonneg ht.le ((gamma_positive hP hd').posSemidef.eigenvalues_nonneg _)))
  have hu := price_lower hP h1 hd (by linarith : signal P d/2 ≤ signal P d)
    (penalty_meas P hT) (valid_penalty hk hP h1 hd ht T) hn hpi (factor_pos k).le
  rw [hp,integral_div,integral_add hf hi,he'] at hu
  linarith only [hu,hl]

end BlockMax.EntropyTest
