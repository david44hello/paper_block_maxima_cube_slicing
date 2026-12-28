-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.ReadBlock

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace BlockMax.ReadBlock
open PairLaw ConditionalCube
variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}
local notation "μ" => uniform (body P m)

/-- Resample one whole block in each draw. The conditional law keeps
both the midpoint and the half-difference available to a test. -/
theorem pair_block (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (i : Fin k) {g : ℝ × ℝ × Block m i × Block m i → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, g (permitted P i p.1,permitted P i p.2,read i p.1,read i p.2) ∂pairs (body P m)) =
      ∫⁻ x, ∫⁻ y, ∫⁻ z, g (permitted P i x,permitted P i y,z)
        ∂(uniform (cube (m i) (permitted P i x))).prod (uniform (cube (m i) (permitted P i y)))
        ∂μ ∂μ := by
  let _ := hP.uniform_probability hm
  have hν (b : ℝ) : SFinite (uniform (cube (m i) b)) := by unfold uniform; infer_instance
  have hw := Independent.measurable_permitted (m := m) hP i
  have hF : Measurable (fun p : Pair (Coord m) =>
      g (permitted P i p.1,permitted P i p.2,read i p.1,read i p.2)) :=
    hg.comp ((hw.comp measurable_fst).prodMk
      ((hw.comp measurable_snd).prodMk (by fun_prop)))
  rw [pairs,lintegral_prod _ hF.aemeasurable,lintegral_cube hP i hF.lintegral_prod_right']
  refine lintegral_congr fun x => ?_
  simp only [permitted_assemble_rest,read_assemble]
  have hG : Measurable (fun p : Block m i × Point m =>
      g (permitted P i x,permitted P i p.2,p.1,read i p.2)) :=
    hg.comp (measurable_const.prodMk ((hw.comp measurable_snd).prodMk (by fun_prop)))
  rw [lintegral_lintegral_swap (f := fun (u : Block m i) (y : Point m) =>
      g (permitted P i x,permitted P i y,u,read i y)) hG.aemeasurable,
    lintegral_cube hP i hG.lintegral_prod_left']
  refine lintegral_congr fun y => ?_
  simp only [permitted_assemble_rest,read_assemble]
  have hQ : Measurable (fun q : Block m i × Block m i =>
      g (permitted P i x,permitted P i y,q)) :=
    hg.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  exact (lintegral_prod_symm _ hQ.aemeasurable).symm

end BlockMax.ReadBlock
