-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Definitions

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace BlockMax.Cutoff

variable {k : ℕ} {P K : Set (Radii k)} {p f g A : Radii k → ℝ}

/-- The part of P with every coordinate at least 1/(n+1). -/
def cut (P : Set (Radii k)) (n : ℕ) : Set (Radii k) :=
  P ∩ {x | ∀ i, 1 / ((n : ℝ) + 1) ≤ x i}

/-- Unnormalized integral of the weight p over K. -/
def mass (K : Set (Radii k)) (p : Radii k → ℝ) : ℝ :=
  ∫ x in K, p x

/-- The law on K obtained by dividing p by its mass. -/
def law (K : Set (Radii k)) (p : Radii k → ℝ) : Measure (Radii k) :=
  (volume.restrict K).withDensity (fun x => ENNReal.ofReal (p x / mass K p))

/-- Every cutoff is contained in the original domain. -/
theorem cut_subset (P : Set (Radii k)) (n : ℕ) : cut P n ⊆ P :=
  inter_subset_left

/-- All coordinates are positive on every cutoff. -/
theorem pos_of_mem_cut {n : ℕ} {x : Radii k} (hx : x ∈ cut P n) (i : Fin k) :
    0 < x i :=
  lt_of_lt_of_le (by positivity) (hx.2 i)

/-- Intersecting a compact P with the closed coordinate constraints preserves compactness. -/
theorem isCompact_cut (hP : IsCompact P) (n : ℕ) : IsCompact (cut P n) :=
  hP.inter_right (isClosed_Ici (a := fun _ : Fin k => 1 / ((n : ℝ) + 1)))

/-- Intersecting a convex P with the coordinate constraints preserves convexity. -/
theorem convex_cut (hP : Convex ℝ P) (n : ℕ) : Convex ℝ (cut P n) :=
  hP.inter (convex_Ici (fun _ : Fin k => 1 / ((n : ℝ) + 1)))

/-- Each strictly positive point of P lies in all sufficiently large cutoffs. -/
theorem eventually_mem_cut {x : Radii k} (hx : x ∈ P) (hxpos : ∀ i, 0 < x i) :
    ∀ᶠ n in atTop, x ∈ cut P n := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ i, 1 / ((n : ℝ) + 1) ≤ x i :=
    eventually_all.mpr fun i =>
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds (hxpos i))
  exact he.mono fun _ hn => ⟨hx, hn⟩

/-- The coordinate faces omitted by the cutoffs are null for volume on admissible P. -/
theorem ae_mem_pos (hP : Admissible P) :
    ∀ᵐ x ∂volume.restrict P, x ∈ P ∧ ∀ i, 0 < x i := by
  have h : (Set.pi univ fun _ => Ioi (0 : ℝ)) =ᵐ[volume] Ici (0 : Radii k) :=
    Measure.univ_pi_Ioi_ae_eq_Ici (μ := fun _ => volume) (f := (0 : Radii k))
  filter_upwards [ae_restrict_mem hP.compact.measurableSet, ae_restrict_of_ae h] with x hx he
  have hx' : x ∈ Set.pi univ (fun _ => Ioi (0 : ℝ)) :=
    he.mpr (hP.nonneg x hx)
  exact ⟨hx, fun i => hx' i (mem_univ i)⟩

/-- Dominated convergence on admissible P for any integrable test, dominated by its norm. -/
theorem tendsto_setIntegral_cut (hP : Admissible P) (hf : IntegrableOn f P) :
    Tendsto (fun n => ∫ x in cut P n, f x) atTop (𝓝 (∫ x in P, f x)) := by
  have hm (n : ℕ) := (isCompact_cut hP.compact n).measurableSet
  have hi (n : ℕ) : (∫ x in cut P n, f x) = ∫ x in P, (cut P n).indicator f x := by
    rw [setIntegral_indicator (hm n), inter_eq_self_of_subset_right (cut_subset P n)]
  simp_rw [hi]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => hf.aestronglyMeasurable.indicator (hm n)) hf.norm
    (fun _ => ae_of_all _ fun x => norm_indicator_le_norm_self f x) ?_
  filter_upwards [ae_mem_pos hP] with x hx
  exact tendsto_const_nhds.congr' ((eventually_mem_cut hx.1 hx.2).mono
    fun _ hn => (indicator_of_mem hn f).symm)

/-- A continuous weight on admissible P has convergent cutoff masses. -/
theorem tendsto_mass_cut (hP : Admissible P) (hp : ContinuousOn p P) :
    Tendsto (fun n => mass (cut P n) p) atTop (𝓝 (mass P p)) :=
  tendsto_setIntegral_cut hP (hp.integrableOn_compact hP.compact)

/-- A continuous weight positive on the strictly positive part of admissible P has positive mass. -/
theorem mass_pos (hP : Admissible P) (hp : ContinuousOn p P)
    (hp' : ∀ x ∈ P, (∀ i, 0 < x i) → 0 < p x) : 0 < mass P p := by
  have ha : ∀ᵐ x ∂volume.restrict P, 0 < p x :=
    (ae_mem_pos hP).mono fun x hx => hp' x hx.1 hx.2
  have hs : Function.support p =ᵐ[volume.restrict P] univ := by
    filter_upwards [ha] with x hx
    exact iff_of_true hx.ne' (mem_univ x)
  rw [mass, integral_pos_iff_support_of_nonneg_ae (ha.mono fun _ hx => hx.le)
    (hp.integrableOn_compact hP.compact), measure_congr hs, Measure.restrict_apply_univ]
  exact Measure.measure_pos_of_nonempty_interior _ hP.interior

/-- Continuity and strict positivity off the coordinate faces give eventual positive mass. -/
theorem eventually_mass_cut_pos (hP : Admissible P) (hp : ContinuousOn p P)
    (hp' : ∀ x ∈ P, (∀ i, 0 < x i) → 0 < p x) :
    ∀ᶠ n in atTop, 0 < mass (cut P n) p :=
  (tendsto_mass_cut hP hp).eventually (lt_mem_nhds (mass_pos hP hp hp'))

section Normalization

variable (hK : MeasurableSet K) (hp : ContinuousOn p K) (hp0 : ∀ x ∈ K, 0 ≤ p x)

include hK hp hp0

/-- On measurable K, continuous nonnegative p gives the raw integral formula for any test. -/
theorem integral_law (f : Radii k → ℝ) :
    (∫ x, f x ∂law K p) = (∫ x in K, p x * f x) / mass K p := by
  have hm : 0 ≤ mass K p := setIntegral_nonneg hK hp0
  rw [law, integral_withDensity_eq_integral_toReal_smul₀
    ((hp.aemeasurable hK).div_const _).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hK] with x hx
  rw [ENNReal.toReal_ofReal (div_nonneg (hp0 x hx) hm), smul_eq_mul, div_mul_eq_mul_div]

/-- At positive mass, integrability under the law is integrability after weighting by p. -/
theorem integrable_law_iff (hm : 0 < mass K p) :
    Integrable f (law K p) ↔ IntegrableOn (fun x => p x * f x) K := by
  rw [law, integrable_withDensity_iff_integrable_smul₀'
    ((hp.aemeasurable hK).div_const _).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), IntegrableOn,
    ← integrable_mul_const_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero hm.ne'))
      (fun x => p x * f x)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem hK] with x hx
  rw [ENNReal.toReal_ofReal (div_nonneg (hp0 x hx) hm.le), smul_eq_mul, div_mul_eq_mul_div,
    div_eq_mul_inv]

/-- A continuous nonnegative weight of positive mass on measurable K normalizes to probability. -/
theorem isProbabilityMeasure_law_of_mass_pos (hm : 0 < mass K p) :
    IsProbabilityMeasure (law K p) := by
  rw [isProbabilityMeasure_iff_real]
  have h := integral_law hK hp hp0 (fun _ => 1)
  rw [integral_const, smul_eq_mul, mul_one] at h
  simp only [mul_one] at h
  exact h.trans (div_self hm.ne')

/-- A measurable test with finite weighted second moment is in L² of the normalized law. -/
theorem memLp_two_law (hm : 0 < mass K p) (hg : AEMeasurable g (volume.restrict K))
    (hg2 : IntegrableOn (fun x => p x * g x ^ 2) K) : MemLp g 2 (law K p) := by
  have hgm : AEMeasurable g (law K p) := hg.mono_ac (withDensity_absolutelyContinuous _ _)
  exact (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).mpr
    ((integrable_law_iff hK hp hp0 hm).mpr hg2)

/-- For positive mass and a measurable test with finite weighted second moment,
variance is the difference of the normalized raw moments. -/
theorem variance_law (hm : 0 < mass K p) (hg : AEMeasurable g (volume.restrict K))
    (hg2 : IntegrableOn (fun x => p x * g x ^ 2) K) :
    variance g (law K p) = (∫ x in K, p x * g x ^ 2) / mass K p -
      ((∫ x in K, p x * g x) / mass K p) ^ 2 := by
  have : IsProbabilityMeasure (law K p) := isProbabilityMeasure_law_of_mass_pos hK hp hp0 hm
  have hgL := memLp_two_law hK hp hp0 hm hg hg2
  rw [variance_eq_sub hgL, integral_law hK hp hp0 (g ^ 2), integral_law hK hp hp0 g]
  rfl

end Normalization

section Limit

variable (hP : Admissible P) (hp : ContinuousOn p P) (hp0 : ∀ x ∈ P, 0 ≤ p x)
  (hp' : ∀ x ∈ P, (∀ i, 0 < x i) → 0 < p x)

include hP hp hp0 hp'

/-- A continuous nonnegative weight positive off the coordinate faces defines a probability on P. -/
theorem isProbabilityMeasure_law : IsProbabilityMeasure (law P p) :=
  isProbabilityMeasure_law_of_mass_pos hP.compact.measurableSet hp hp0 (mass_pos hP hp hp')

/-- Under the same weight assumptions the cutoff laws are eventually probabilities. -/
theorem eventually_isProbabilityMeasure_law_cut :
    ∀ᶠ n in atTop, IsProbabilityMeasure (law (cut P n) p) := by
  filter_upwards [eventually_mass_cut_pos hP hp hp'] with n hn
  exact isProbabilityMeasure_law_of_mass_pos (isCompact_cut hP.compact n).measurableSet
    (hp.mono (cut_subset P n)) (fun x hx => hp0 x hx.1) hn

/-- For a test integrable after weighting by p, normalized cutoff integrals converge. -/
theorem tendsto_integral_law_cut (hf : IntegrableOn (fun x => p x * f x) P) :
    Tendsto (fun n => ∫ x, f x ∂law (cut P n) p) atTop (𝓝 (∫ x, f x ∂law P p)) := by
  rw [integral_law hP.compact.measurableSet hp hp0]
  apply ((tendsto_setIntegral_cut hP hf).div (tendsto_mass_cut hP hp)
    (mass_pos hP hp hp').ne').congr
  intro n
  exact (integral_law (isCompact_cut hP.compact n).measurableSet
    (hp.mono (cut_subset P n)) (fun x hx => hp0 x hx.1) f).symm

/-- Measurability on P and a finite weighted second moment suffice for variance convergence. -/
theorem tendsto_variance_law_cut (hg : AEMeasurable g (volume.restrict P))
    (hg2 : IntegrableOn (fun x => p x * g x ^ 2) P) :
    Tendsto (fun n => variance g (law (cut P n) p)) atTop (𝓝 (variance g (law P p))) := by
  have hK := hP.compact.measurableSet
  have hm := mass_pos hP hp hp'
  have : IsProbabilityMeasure (law P p) := isProbabilityMeasure_law hP hp hp0 hp'
  have hgL := memLp_two_law hK hp hp0 hm hg hg2
  have hg1 := (integrable_law_iff hK hp hp0 hm).mp (hgL.integrable one_le_two)
  have h1 := tendsto_integral_law_cut hP hp hp0 hp' hg1
  have h2 := tendsto_integral_law_cut (f := fun x => g x ^ 2) hP hp hp0 hp' hg2
  rw [variance_eq_sub hgL]
  apply (h2.sub (h1.pow 2)).congr'
  filter_upwards [eventually_mass_cut_pos hP hp hp', eventually_isProbabilityMeasure_law_cut
    hP hp hp0 hp'] with n hn hprob
  have hgLn := memLp_two_law (isCompact_cut hP.compact n).measurableSet
    (hp.mono (cut_subset P n)) (fun x hx => hp0 x hx.1) hn
    (hg.mono_set (cut_subset P n)) (hg2.mono_set (cut_subset P n))
  exact (variance_eq_sub hgLn).symm

/-- Pass an eventual variance inequality to P given integrable p times g² and p times A. -/
theorem variance_le_of_cut_of_integrable (hg : AEMeasurable g (volume.restrict P))
    (hg2 : IntegrableOn (fun x => p x * g x ^ 2) P)
    (hA : IntegrableOn (fun x => p x * A x) P)
    (hcut : ∀ᶠ n in atTop, variance g (law (cut P n) p) ≤ ∫ x, A x ∂law (cut P n) p) :
    variance g (law P p) ≤ ∫ x, A x ∂law P p :=
  le_of_tendsto_of_tendsto (tendsto_variance_law_cut hP hp hp0 hp' hg hg2)
    (tendsto_integral_law_cut hP hp hp0 hp' hA) hcut

/-- Local measurability on P and bounds on its strictly positive part suffice for the limit. -/
theorem variance_le_of_cut_of_bound {C D : ℝ}
    (hg : AEMeasurable g (volume.restrict P)) (hA : AEMeasurable A (volume.restrict P))
    (hgb : ∀ x ∈ P, (∀ i, 0 < x i) → |g x| ≤ C)
    (hAb : ∀ x ∈ P, (∀ i, 0 < x i) → |A x| ≤ D)
    (hcut : ∀ᶠ n in atTop, variance g (law (cut P n) p) ≤ ∫ x, A x ∂law (cut P n) p) :
    variance g (law P p) ≤ ∫ x, A x ∂law P p := by
  have hi := (hp.integrableOn_compact (μ := volume) hP.compact).integrable
  apply variance_le_of_cut_of_integrable hP hp hp0 hp' hg _ _ hcut
  · apply hi.mul_bdd (c := C ^ 2) (hg.pow_const 2).aestronglyMeasurable
    filter_upwards [ae_mem_pos hP] with x hx
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgb x hx.1 hx.2) _
  · apply hi.mul_bdd (c := D) hA.aestronglyMeasurable
    filter_upwards [ae_mem_pos hP] with x hx
    rw [Real.norm_eq_abs]
    exact hAb x hx.1 hx.2

/-- Section 2 cutoff for a continuous nonnegative weight positive off the coordinate faces.
The measurable tests g and A need bounds only where every coordinate is positive. -/
theorem variance_le_of_cut (hg : Measurable g) (hA : Measurable A)
    (hgb : ∃ C : ℝ, ∀ x ∈ P, (∀ i, 0 < x i) → |g x| ≤ C)
    (hAb : ∃ D : ℝ, ∀ x ∈ P, (∀ i, 0 < x i) → |A x| ≤ D)
    (hcut : ∀ᶠ n in atTop, variance g (law (cut P n) p) ≤ ∫ x, A x ∂law (cut P n) p) :
    variance g (law P p) ≤ ∫ x, A x ∂law P p := by
  obtain ⟨_, hgb⟩ := hgb
  obtain ⟨_, hAb⟩ := hAb
  exact variance_le_of_cut_of_bound hP hp hp0 hp' hg.aemeasurable hA.aemeasurable hgb hAb hcut

end Limit

end BlockMax.Cutoff
