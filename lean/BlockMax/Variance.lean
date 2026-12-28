-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.BLCompact
public import BlockMax.Cutoff
public import BlockMax.SecantTaylor

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace BlockMax
open BlockMax.Tilt Cutoff SecantTaylor

variable {k : ℕ} {P : Set (Radii k)} {g p : Radii k → ℝ}

/-- The diagonal inverse-Hessian variance inequality on the positive part of a convex
down-set. Cutoffs are removed under finite weighted second moment and energy. -/
theorem diagonal_variance (hP : Admissible P) {α : Radii k} (hα : ∀ i, 0 < α i)
    (hp : ContinuousOn p P) (hp₀ : ∀ x ∈ P, 0 ≤ p x)
    (hp' : ∀ x ∈ P, (∀ i, 0 < x i) → 0 < p x)
    (l : Radii k) (c : ℝ)
    (hlog : ∀ x ∈ P, (∀ i, 0 < x i) → Real.log (p x) = profile α l c x)
    (hg : ContDiffOn ℝ 2 g {x | ∀ i, 0 < x i}) (hgm : Measurable g)
    (h2 : IntegrableOn (fun x => p x * g x ^ 2) P)
    (hE : IntegrableOn (fun x => p x * energy α (D g) x) P) :
    variance g (law P p) ≤ ∫ x, energy α (D g) x ∂law P p := by
  apply variance_le_of_cut_of_integrable hP hp hp₀ hp' hgm.aemeasurable h2 hE
  filter_upwards [eventually_mass_cut_pos hP hp hp'] with n hn
  have hc := isCompact_cut hP.compact n
  have hv := convex_cut hP.convex n
  have hpos (x) (hx : x ∈ cut P n) : ∀ i, 0 < x i := pos_of_mem_cut hx
  obtain ⟨C,hsec⟩ := exists_secant hc hv hpos hα hg
  exact compact_variance hc hv hpos hα (hp.mono (cut_subset P n))
    (fun x hx => hp' x hx.1 (hpos x hx)) hn l c (fun x hx => hlog x hx.1 (hpos x hx))
    (hg.continuousOn.mono hpos) hgm (continuousOn_energy hpos hg α)
    (measurable_energy _ _) hsec

/-- Density before normalizing, with powers from the block dimensions and past counts. -/
def posteriorWeight (m q : Fin k → ℕ) (l : Radii k) (x : Radii k) : ℝ :=
  ∏ i, (x i ^ (m i + q i - 1) * Real.exp (-l i * x i))

def power (m q : Fin k → ℕ) : Radii k := fun i => (m i + q i - 1 : ℕ)

lemma weight_continuous (m q : Fin k → ℕ) (l : Radii k) :
    Continuous (posteriorWeight m q l) := by
  unfold posteriorWeight
  fun_prop

lemma weight_pos (m q : Fin k → ℕ) (l x : Radii k) (hx : ∀ i, 0 < x i) :
    0 < posteriorWeight m q l x :=
  Finset.prod_pos fun i _ => mul_pos (pow_pos (hx i) _) (Real.exp_pos _)

lemma weight_nonneg (m q : Fin k → ℕ) (l x : Radii k) (hx : 0 ≤ x) :
    0 ≤ posteriorWeight m q l x :=
  Finset.prod_nonneg fun i _ => mul_nonneg (pow_nonneg (hx i) _) (Real.exp_pos _).le

lemma weight_profile (m q : Fin k → ℕ) (l x : Radii k) (hx : ∀ i, 0 < x i) :
    Real.log (posteriorWeight m q l x) = profile (power m q) l 0 x := by
  unfold posteriorWeight profile power
  rw [Real.log_prod (fun i _ => (mul_pos (pow_pos (hx i) _) (Real.exp_pos _)).ne'),zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_mul (pow_pos (hx i) _).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
  ring

/-- Section 2 variance inequality for every posterior of the printed product form,
including the original radius law when q and l are zero. -/
theorem posterior_variance (hP : Admissible P) {m : Fin k → ℕ}
    (hm : ∀ i, 2 ≤ m i) (q : Fin k → ℕ) (l : Radii k)
    (hg : ContDiffOn ℝ 2 g {x | ∀ i, 0 < x i}) (hgm : Measurable g)
    (h2 : IntegrableOn (fun x => posteriorWeight m q l x * g x ^ 2) P)
    (hE : IntegrableOn (fun x => posteriorWeight m q l x * energy (power m q) (D g) x) P) :
    variance g (law P (posteriorWeight m q l)) ≤
      ∫ x, energy (power m q) (D g) x ∂law P (posteriorWeight m q l) :=
  diagonal_variance hP (fun i => Nat.cast_pos.mpr (by have := hm i; omega))
    (weight_continuous m q l).continuousOn (fun x hx => weight_nonneg m q l x (hP.nonneg _ hx))
    (fun x _ hx => weight_pos m q l x hx) l 0 (fun x _ hx => weight_profile m q l x hx)
    hg hgm h2 hE

end BlockMax
