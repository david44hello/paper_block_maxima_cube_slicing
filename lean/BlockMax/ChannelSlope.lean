-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Bump
public import BlockMax.Score
public import BlockMax.Channel

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace BlockMax.Symbols
open Channel

def area : ℝ := ∫ t, bump t
def moment : ℝ := ∫ t, t * bump t

def slope (j : ℕ) : ℝ := mesh j / 4 * (area / 2 - mesh j * moment)

def intercept (j : ℕ) : ℝ := (mesh j)^2 * (1+moment) / 4

/-- The positive symbol law on the central interval, before replacing the denominator. -/
lemma central_mass {n j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ scales n) {b d : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hb' : |b-1| ≤ mesh j/4) (hd' : |d-1| ≤ mesh j/4) :
    (∫ u, symbolMass n j u * Scalar.f b d u) =
      ((mesh j)^2 + ((mesh j)^2 * moment + mesh j * area * (b+d-2)/2)/(b*d))/4 := by
  let χ := fun u : ℝ => bump ((1-u)/mesh j)
  have hχ : Continuous χ := bump_continuous.comp (by fun_prop)
  have hf := (Scalar.integrable_trapezoid hb hd).1
  have hi : Integrable (fun u => χ u * Scalar.f b d u) := by
    refine hf.mono' (by unfold Scalar.f Scalar.ℓ Scalar.R Scalar.H χ bump; simp only [posPart_def]; fun_prop) ?_
    refine ae_of_all _ fun u => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (bump_nonneg _) (Scalar.f_nonneg hb hd _))]
    exact mul_le_of_le_one_left (Scalar.f_nonneg hb hd u) (bump_le_one _)
  have he : (∫ u, χ u * Scalar.f b d u) =
      ((mesh j)^2 * moment + mesh j * area * (b+d-2)/2)/(b*d) := by
    simp only [Scalar.f, Scalar.ℓ, Scalar.R, Scalar.H, posPart_def, ← mul_div_assoc, χ]
    exact Bump.ramp hb hd (mesh_pos j) (mesh_le_one_div_sixteen h1)
      hb' hd' bump bump_continuous bump_eq_zero
  have hh : ∀ u, symbolMass n j u * Scalar.f b d u =
      ((mesh j)^2 * Scalar.f b d u + χ u * Scalar.f b d u)/4 := by
    intro u
    simp only [symbolMass,ite_eq_right (show j ≠ 0 by omega),ite_eq_left hj,positiveMass,χ]
    ring
  simp_rw [hh]
  rw [integral_div,integral_add (hf.const_mul _) hi,integral_const_mul,
    (Scalar.trapezoid hb hd).1,he,mul_one]

variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)}

def first (P : Set (Radii k)) (i : Fin k) (x : Trial m) :=
  permitted P i x.1.1 / meanWidth P m i
def secondWidth (P : Set (Radii k)) (i : Fin k) (x : Trial m) :=
  permitted P i x.1.2 / meanWidth P m i
def sumSignal (P : Set (Radii k)) (i : Fin k) (x : Trial m) :=
  first P i x + secondWidth P i x - 2

def central (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (δ : ℝ) : Set (Trial m) :=
  {x | |first P i x - 1| ≤ δ ∧ |secondWidth P i x - 1| ≤ δ}

/-- Each in-range positive symbol carries the same order of information. -/
theorem slope_bounds (P : Set (Radii k)) (t : Coord m) {j : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ scales (m t.1)) {δ : ℝ} (hδ : δ ≤ mesh j/4)
    {x : Trial m} (hx : x ∈ central P m t.1 δ) :
    prob P t j x ≤ 2 * (mesh j)^2 ∧ mesh j * area / 16 ≤ slope j ∧
      |prob P t j x - intercept j - slope j * sumSignal P t.1 x| ≤
        8 * mesh j * δ * (|first P t.1 x-1| + |secondWidth P t.1 x-1|) := by
  let b := first P t.1 x
  let d := secondWidth P t.1 x
  have hbm : |b-1| ≤ δ := hx.1
  have hdm : |d-1| ≤ δ := hx.2
  have hmax := mesh_le_one_div_sixteen h1
  have hb : 0 < b := by linarith [(abs_le.mp hbm).1]
  have hd : 0 < d := by linarith [(abs_le.mp hdm).1]
  have he : prob P t j x =
      ((mesh j)^2 + ((mesh j)^2 * moment + mesh j * area * (b+d-2)/2)/(b*d))/4 :=
    central_mass h1 hj hb hd (hbm.trans hδ) (hdm.trans hδ)
  rw [he]
  exact (Score.central_symbol_probability_estimate hbm hdm hδ (mesh_pos j)
    hmax integral_bump_pos integral_bump_le_one integral_mul_bump_mem.1
    integral_mul_bump_mem.2).2

end BlockMax.Symbols
