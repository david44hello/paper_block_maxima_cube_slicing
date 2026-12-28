-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.UniformAverage

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
namespace BlockMax.FaceChannel
open Symbols Channel UniformAverage

/-- A coordinate is either free on the face or fixed at a signed endpoint. -/
def unit (a : Option Bool) (x : ℝ) : ℝ :=
  match a with
  | none => x
  | some true => 1
  | some false => -1

lemma smooth_unit (a : Option Bool) : ContDiff ℝ 2 (unit a) := by
  rcases a with _ | (_|_) <;> first | exact contDiff_id | exact contDiff_const

lemma unit_le (a : Option Bool) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    |unit a x| ≤ 1 := by
  rcases a with _ | (_|_) <;> simp [unit,abs_le]
  exact hx

def input (a b : Option Bool) (r s : ℝ) (z : ℝ × ℝ) : ℝ :=
  (r * unit a z.1 + s * unit b z.2) / 2

def mass (d j : ℕ) (a b : Option Bool) (r s : ℝ) : ℝ :=
  ∫ z, symbolMass d j (input a b r s z) ∂U.prod U

def velocity (d j : ℕ) (a b : Option Bool) (r s : ℝ) : ℝ :=
  r * deriv (fun x => mass d j a b x s) r

def block := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1

lemma compact_block : IsCompact block := isCompact_Icc.prod isCompact_Icc

lemma ae_block : ∀ᵐ z ∂U.prod U, z ∈ block :=
  (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually UniformAverage.support).and
    (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually UniformAverage.support)

lemma mass_integrable (d j : ℕ) (a b : Option Bool) (r s : ℝ) :
    Integrable (fun z => symbolMass d j (input a b r s z)) (U.prod U) := by
  apply CompactMean.integrable compact_block ae_block
  exact (continuous_symbolMass _ _).comp
    (((continuous_const.mul ((smooth_unit a).continuous.comp continuous_fst)).add
      (continuous_const.mul ((smooth_unit b).continuous.comp continuous_snd))).div_const 2)

lemma mass_smooth (d j : ℕ) (a b : Option Bool) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => mass d j a b p.1 p.2) := by
  apply CompactMean.smooth compact_block ae_block
    (f := fun (p : ℝ × ℝ) z => symbolMass d j (input a b p.1 p.2 z))
  let G := fun p : (ℝ × ℝ) × ℝ × ℝ => input a b p.1.1 p.1.2 p.2
  have h : ContDiff ℝ 2 G := by
    have ha := smooth_unit a
    have hb := smooth_unit b
    unfold G input
    fun_prop
  exact (smooth_mass d j).comp h

lemma mass_deriv (d j : ℕ) (a b : Option Bool) (r s : ℝ) :
    HasDerivAt (fun x => mass d j a b x s) (deriv (fun x => mass d j a b x s) r) r :=
  (((mass_smooth d j a b).comp (contDiff_id.prodMk contDiff_const)).differentiable
    (by norm_num) r).hasDerivAt

lemma floor {d j : ℕ} (hj : j ≤ scales d) (a b : Option Bool) (r s : ℝ) :
    mesh j ^ 2 / 4 ≤ mass d j a b r s := by
  unfold mass
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono (integrable_const (mesh j ^ 2 / 4)) (mass_integrable d j a b r s)
      (fun _ => symbolMass_lower hj _)

lemma mass_pos {d j : ℕ} (hj : j ≤ scales d) (a b : Option Bool) (r s : ℝ) :
    0 < mass d j a b r s :=
  lt_of_lt_of_le (div_pos (sq_pos_of_pos (mesh_pos _)) (by norm_num)) (floor hj a b r s)

lemma total (d : ℕ) (a b : Option Bool) (r s : ℝ) :
    ∑ j ∈ Finset.range (scales d + 1), mass d j a b r s = 1 := by
  unfold mass
  rw [← integral_finsetSum _ (fun j _ => mass_integrable d j a b r s)]
  simp [sum_symbolMass]

lemma centered (d : ℕ) (a b : Option Bool) (r s : ℝ) :
    ∑ j ∈ Finset.range (scales d + 1), velocity d j a b r s = 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.range (scales d + 1))
    (fun j _ => mass_deriv d j a b r s)
  simp only [total] at h
  unfold velocity
  rw [← Finset.mul_sum,h.unique (hasDerivAt_const _ _),mul_zero]

private def sectionMass (d j : ℕ) (b : Option Bool) (s x : ℝ) :=
  ∫ y, symbolMass d j ((x + s * unit b y)/2) ∂U

private lemma section_continuous (d j : ℕ) (b : Option Bool) (s : ℝ) :
    Continuous (sectionMass d j b s) := by
  exact (CompactMean.smooth isCompact_Icc UniformAverage.support
    (f := fun x y => symbolMass d j ((x + s * unit b y)/2))
    ((smooth_mass d j).comp ((contDiff_fst.add (contDiff_const.mul
      ((smooth_unit b).comp contDiff_snd))).div_const 2))).continuous

private lemma eq_avg (d j : ℕ) (b : Option Bool) (s : ℝ) :
    (fun r => mass d j none b r s) = avg (sectionMass d j b s) := by
  funext r
  rw [mass,integral_prod _ (mass_integrable d j none b r s)]
  rfl

private lemma section_band {d j : ℕ} (hj : j < scales d) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    sectionMass d (j+1) none s x ∈ Icc (mesh (j+1)^2 / 4)
      (mesh (j+1)^2/4 + mesh (j+1)/s) := by
  let h := mesh (j+1)
  let g := fun y : ℝ => bump ((1 - (x + s*y)/2)/h)
  have hi : Integrable g U := UniformAverage.integrable (bump_continuous.comp (by fun_prop))
  have h0 : 0 ≤ ∫ y, g y ∂U := integral_nonneg fun _ => bump_nonneg _
  have hu : (∫ y, g y ∂U) ≤ h/s := shifted_bump (j+1) x hs
  have he : sectionMass d (j+1) none s x = (h^2 + ∫ y, g y ∂U)/4 := by
    unfold sectionMass
    simp only [symbolMass_succ hj,positiveMass,unit]
    rw [integral_div,integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  rw [he]
  change _ ∈ Icc (h^2/4) (h^2/4+h/s)
  exact ⟨by linarith,by linarith⟩

/-- At an ordinary position the derivative is of order mesh divided by
the second radius. This avoids a derivative of the bump itself. -/
theorem ordinary {d j : ℕ} (hj : j < scales d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    |velocity d (j+1) none none r s| ≤ mesh (j+1)/s := by
  rw [velocity,eq_avg]
  exact (derivative_le (section_continuous _ _ _ _) hr (section_band hj hs)).trans_eq
    (by ring)

end BlockMax.FaceChannel
