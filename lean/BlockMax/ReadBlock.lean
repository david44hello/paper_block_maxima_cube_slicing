-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.PairLaw
public import BlockMax.PairSlice
public import BlockMax.ConditionalCube
public import BlockMax.Independent
public import BlockMax.BlockEstimator

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace BlockMax.ReadBlock
open PairLaw ConditionalCube
variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}
local notation "μ" => uniform (body P m)

def read (i : Fin k) (x : Point m) : Block m i := fun j => x ⟨i,j⟩

@[fun_prop] theorem measurable_read (i : Fin k) : Measurable (read (m := m) i) := by
  unfold read
  fun_prop

lemma read_mid (i : Fin k) (x : Pair (Coord m)) :
    read i (mid x) = (2:ℝ)⁻¹ • (read i x.1 + read i x.2) := rfl

lemma read_assemble (i : Fin k) (u : Block m i) (y : Rest m i) :
    read i (assemble i u y) = u := funext fun j => assemble_same i u y j

/-- The midpoint coordinates of a whole block are conditionally independent
when the two permitted radii are fixed. -/
theorem conditional (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (i : Fin k) {g : ℝ × ℝ × Block m i → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, g (permitted P i p.1,permitted P i p.2,read i (mid p)) ∂pairs (body P m)) =
      ∫⁻ x, ∫⁻ y, ∫⁻ z, g (permitted P i x,permitted P i y,z)
        ∂BlockEstimator.law (m i) (permitted P i x) (permitted P i y) ∂μ ∂μ := by
  let _ := hP.uniform_probability hm
  have hν (b : ℝ) : SFinite (uniform (cube (m i) b)) := by unfold uniform; infer_instance
  have hw := Independent.measurable_permitted (m := m) hP i
  have hF : Measurable (fun p : Pair (Coord m) =>
      g (permitted P i p.1,permitted P i p.2,read i (mid p))) :=
    hg.comp ((hw.comp measurable_fst).prodMk
      ((hw.comp measurable_snd).prodMk ((measurable_read i).comp meas_split.fst)))
  rw [pairs,lintegral_prod _ hF.aemeasurable,lintegral_cube hP i hF.lintegral_prod_right']
  apply lintegral_congr_ae
  filter_upwards [Independent.ae_permitted_pos hP (hm i)] with x hx
  simp only [read_mid,permitted_assemble_rest,read_assemble]
  have hG : Measurable (fun p : Block m i × Point m =>
      g (permitted P i x,permitted P i p.2,(2:ℝ)⁻¹ • (p.1+read i p.2))) :=
    hg.comp (measurable_const.prodMk ((hw.comp measurable_snd).prodMk (by fun_prop)))
  rw [lintegral_lintegral_swap (f := fun (u : Block m i) (y : Point m) =>
      g (permitted P i x,permitted P i y,(2:ℝ)⁻¹ • (u+read i y))) hG.aemeasurable,
    lintegral_cube hP i hG.lintegral_prod_left']
  apply lintegral_congr_ae
  filter_upwards [Independent.ae_permitted_pos hP (hm i)] with y hy
  simp only [permitted_assemble_rest, read_assemble]
  let F := fun z : Block m i => g (permitted P i x,permitted P i y,z)
  have hfm : Measurable F := hg.comp (measurable_const.prodMk
    (measurable_const.prodMk measurable_id))
  have hQ : Measurable (fun p : Block m i × Block m i => F (mid p)) :=
    hfm.comp meas_split.fst
  refine (lintegral_prod_symm _ hQ.aemeasurable).symm.trans ?_
  rw [← lintegral_map hfm (show Measurable (mid (ι := Fin (m i))) from meas_split.fst)]
  have he : ((uniform (cube (m i) (permitted P i x))).prod
      (uniform (cube (m i) (permitted P i y)))).map mid =
      BlockEstimator.law (m i) (permitted P i x) (permitted P i y) :=
    PairSlice.map_midpoint_pi (a := fun _ => permitted P i x) (b := fun _ => permitted P i y)
      (fun _ => hx) (fun _ => hy)
  rw [he]

end BlockMax.ReadBlock
