-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.PairBlock
public import BlockMax.AverageError

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal
namespace BlockMax.ReadBlock
open PairLaw ConditionalCube FixedMoments
variable {k d : ℕ} {P : Set (Radii k)}
local notation "dim" => equal k d
local notation "μ" => uniform (body P (equal k d))
local notation "ν" => pairs (body P (equal k d))

abbrev Sample (d : ℕ) := ℝ × ℝ × Pair (Fin d)
def sample (P : Set (Radii k)) (d : ℕ) (i : Fin k) (p : Pair (Coord (equal k d))) :
    Sample d := (permitted P i p.1,permitted P i p.2,read i p.1,read i p.2)

def allowance (d : ℕ) (b c : ℝ) := 1 + (d:ℝ)^2 * ((b-1)^4 + (c-1)^4)
def budget (k : ℕ) := 1 + 2 * permittedFourthBound k

lemma budget_pos (k : ℕ) : 0 < budget k := by
  unfold budget permittedFourthBound radiusFourthBound
  positivity

lemma measurable_sample (hP : Admissible P) (i : Fin k) :
    Measurable (sample P d i) := by
  have hw := Independent.measurable_permitted (m := dim) hP i
  exact (hw.comp measurable_fst).prodMk
    ((hw.comp measurable_snd).prodMk (by unfold read; fun_prop))

private lemma mean_pair (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d) (i : Fin k)
    {C : ℝ} (hC : 0 ≤ C) (L A : ℝ) :
    let U := fun p : Pair (Coord dim) =>
      C * allowance d (permitted P i p.1) (permitted P i p.2) +
        L * ((permitted P i p.1 - 1) + (permitted P i p.2 - 1)) + A
    Integrable U ν ∧ (∫ p, U p ∂ν) ≤ C * budget k + L * (2*(meanWidth P dim i-1)) + A := by
  let _ := hP.uniform_probability (m := dim) (fun _ => show 0 < d by omega)
  let _ : IsProbabilityMeasure ν := by unfold pairs; infer_instance
  let f := fun x : Point dim => (permitted P i x-1)^4
  let a := fun x : Point dim => permitted P i x-1
  have hi : Integrable f μ := integrable_permitted_pow hP h1 i 4
  have ha : Integrable a μ := by simpa [a] using integrable_permitted_pow (d := d) hP h1 i 1
  have hp : Integrable (permitted P i) μ := by
    have h : Integrable (fun x => a x + 1) μ := ha.add (integrable_const _)
    simpa only [a,sub_add_cancel] using h
  let F := fun p : Pair (Coord dim) => f p.1 + f p.2
  let T := fun p : Pair (Coord dim) => a p.1 + a p.2
  have hF : Integrable F ν := (hi.comp_fst μ).add (hi.comp_snd μ)
  have hT : Integrable T ν := (ha.comp_fst μ).add (ha.comp_snd μ)
  have hu : Integrable (fun p => C * (1+(d:ℝ)^2 * F p)) ν :=
    ((integrable_const _).add (hF.const_mul _)).const_mul _
  have hs : Integrable (fun p => C * (1+(d:ℝ)^2 * F p) + L * T p) ν := hu.add (hT.const_mul L)
  refine ⟨hs.add (integrable_const A),?_⟩
  change (∫ p, C * (1+(d:ℝ)^2 * F p) + L * T p + A ∂ν) ≤ _
  rw [integral_add hs (integrable_const _),
    integral_const,probReal_univ,one_smul,integral_add hu (hT.const_mul _),
    integral_const_mul,integral_const_mul,integral_add (integrable_const _) (hF.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul]
  unfold F T
  rw [pairs,integral_add (hi.comp_fst μ) (hi.comp_snd μ),integral_fun_fst f,
    integral_fun_snd f,integral_add (ha.comp_fst μ) (ha.comp_snd μ),integral_fun_fst a,
    integral_fun_snd a,probReal_univ,one_smul]
  have he : (∫ x, a x ∂μ) = meanWidth P dim i - 1 := by
    rw [show a = fun x => permitted P i x - 1 from rfl,
      integral_sub hp (integrable_const _),integral_const,probReal_univ,one_smul]
    rfl
  rw [one_smul,he,← two_mul (meanWidth P dim i-1)]
  have h4 : (d:ℝ)^2*(∫ x, f x ∂μ) ≤ permittedFourthBound k := permitted_fourth_le hP h1 hd i
  exact add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (by unfold budget; linarith only [h4]) hC) _) _

/-- Lift a nonnegative two-cube test to the original draws. Its conditional
mean may contain a signed linear term as well as fourth powers. -/
theorem pair_average (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d) (i : Fin k)
    {g : Sample d → ℝ} (hg : Measurable g) (hn : ∀ z, 0 ≤ g z)
    {C : ℝ} (hC : 0 ≤ C) (L A : ℝ)
    (he : ∀ b c : ℝ, 0 < b → b ≤ k → 0 < c → c ≤ k →
      let D := (uniform (cube d b)).prod (uniform (cube d c))
      Integrable (fun z => g (b,c,z)) D ∧
        (∫ z, g (b,c,z) ∂D) ≤ C * allowance d b c + L * ((b-1)+(c-1)) + A) :
    Integrable (fun p => g (sample P d i p)) ν ∧
    (∫ p, g (sample P d i p) ∂ν) ≤ C * budget k + L * (2*(meanWidth P dim i-1)) + A := by
  have hm : ∀ i, 0 < dim i := fun _ => show 0 < d by omega
  let _ := hP.uniform_probability hm
  let U := fun p : Pair (Coord dim) =>
    C * allowance d (permitted P i p.1) (permitted P i p.2) +
      L * ((permitted P i p.1 - 1) + (permitted P i p.2 - 1)) + A
  obtain ⟨hU,hu⟩ := mean_pair hP h1 hd i hC L A
  change Integrable U ν at hU
  have hp : ∀ᵐ x ∂μ, 0 < permitted P i x ∧ permitted P i x ≤ k :=
    (Independent.ae_permitted_pos hP (hm i)).and ((hP.ae_body dim).mono
      fun _ hx => (permitted_bounds hP h1 i hx).2)
  have h0 : 0 ≤ᵐ[ν] U := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,
      Measure.quasiMeasurePreserving_snd.ae hp] with p hx hy
    exact (integral_nonneg fun _ => hn _).trans (he _ _ hx.1 hx.2 hy.1 hy.2).2
  have hb : (∫⁻ p, ENNReal.ofReal (g (sample P d i p)) ∂ν) ≤ ENNReal.ofReal (∫ p,U p ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hU h0]
    refine le_trans (le_of_eq (pair_block hP hm i hg.ennreal_ofReal)) ?_
    rw [pairs,lintegral_prod _ hU.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    apply lintegral_mono_ae
    filter_upwards [hp] with x hx
    apply lintegral_mono_ae
    filter_upwards [hp] with y hy
    obtain ⟨hi,hu'⟩ := he _ _ hx.1 hx.2 hy.1 hy.2
    exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => hn _)).symm.le.trans
      (ENNReal.ofReal_le_ofReal hu')
  have hi := (lintegral_ofReal_ne_top_iff_integrable
    (hg.comp (measurable_sample hP i)).aestronglyMeasurable
      (ae_of_all _ fun _ => hn _)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
  refine ⟨hi,le_trans ?_ hu⟩
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae h0)).mp
  change Integrable (fun p => g (sample P d i p)) ν at hi
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => hn _)]
  exact hb

end BlockMax.ReadBlock
