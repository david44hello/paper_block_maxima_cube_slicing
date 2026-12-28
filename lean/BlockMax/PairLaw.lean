-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.MidpointLaw

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace BlockMax.PairLaw
open MidpointLaw
variable {ι : Type} {K : Set (ι → ℝ)}

abbrev Pair (ι : Type) := (ι → ℝ) × (ι → ℝ)

def mid (p : Pair ι) := (2:ℝ)⁻¹ • (p.1+p.2)
def dif (p : Pair ι) := (2:ℝ)⁻¹ • (p.1-p.2)
def join (p : Pair ι) : Pair ι := (p.1+p.2,p.1-p.2)
def split (p : Pair ι) : Pair ι := (mid p,dif p)

@[simp] lemma split_join (p : Pair ι) : split (join p) = p := by
  ext i <;> simp [split,join,mid,dif] <;> ring

@[simp] lemma join_split (p : Pair ι) : join (split p) = p := by
  ext i <;> simp [split,join,mid,dif] <;> ring

lemma meas_split : Measurable (split (ι := ι)) := by unfold split mid dif; fun_prop
lemma meas_join : Measurable (join (ι := ι)) := by unfold join; fun_prop

variable [Fintype ι]

def kernel (hK : MeasurableSet K) : Kernel (ι → ℝ) (ι → ℝ) where
  toFun s := uniform (slice K s)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro T hT
    let E := {p : Pair ι | p.2 ∈ T ∧ p.1 + p.2 ∈ K ∧ p.1 - p.2 ∈ K}
    have he : MeasurableSet E :=
      (measurable_snd hT).inter (((measurable_fst.add measurable_snd) hK).inter
        ((measurable_fst.sub measurable_snd) hK))
    simp only [uniform,smul_apply,Measure.restrict_apply hT,smul_eq_mul]
    exact (measurable_volume_slice hK).inv.mul
      (measurable_measure_prodMk_left (ν := volume) he)

instance finite_kernel (hK : MeasurableSet K) : IsFiniteKernel (kernel hK) := by
  refine ⟨1, ENNReal.one_lt_top, fun s => ?_⟩
  change uniform (slice K s) univ ≤ 1
  rw [uniform,smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul]
  exact ENNReal.inv_mul_le_one _

def pairs (K : Set (ι → ℝ)) := (uniform K).prod (uniform K)

theorem split_law (hK : IsCompact K) (hV : 0 < volume K) :
    (pairs K).map split = midLaw K ⊗ₘ kernel hK.measurableSet := by
  let _ := midLaw_probability hK hV
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf meas_split, pairs,
    lintegral_uniform_prod hK hV (F := fun p => f (split p)) (hf.comp meas_split), Measure.lintegral_compProd hf]
  change (∫⁻ s, ∫⁻ t, f (split (join (s,t))) ∂uniform (slice K s) ∂midLaw K) = _
  simp only [split_join]
  rfl

theorem join_law (hK : IsCompact K) (hV : 0 < volume K) :
    (midLaw K ⊗ₘ kernel hK.measurableSet).map join = pairs K := by
  rw [← split_law hK hV, Measure.map_map meas_join meas_split,
    show join ∘ split (ι := ι) = id by ext p : 1; exact join_split p, Measure.map_id]

theorem integral_pairs (hK : IsCompact K) (hV : 0 < volume K)
    {f : Pair ι → ℝ} (hme : Measurable f) (hf : Integrable f (pairs K)) :
    Integrable (fun s => ∫ t, f (join (s,t)) ∂uniform (slice K s)) (midLaw K) ∧
    (∫ p, f p ∂pairs K) = ∫ s, ∫ t, f (join (s,t)) ∂uniform (slice K s) ∂midLaw K := by
  let _ := midLaw_probability hK hV
  have hm : MeasurePreserving join (midLaw K ⊗ₘ kernel hK.measurableSet) (pairs K) :=
    ⟨meas_join,join_law hK hV⟩
  have hcomp := hm.integrable_comp_of_integrable hf
  have hmeas := hcomp.aestronglyMeasurable
  obtain ⟨_,hnorm⟩ := (Measure.integrable_compProd_iff hmeas).mp hcomp
  constructor
  · refine hnorm.mono' ?_ ?_
    · exact (measurable_uniform_slice_integral hK.measurableSet (g := f ∘ join)
        (hme.comp meas_join)).aestronglyMeasurable
    · exact ae_of_all _ fun _ => norm_integral_le_integral_norm _
  · refine Eq.trans ?_ (Measure.integral_compProd hcomp)
    have hfm : AEStronglyMeasurable f ((midLaw K ⊗ₘ kernel hK.measurableSet).map join) := by
      rw [join_law hK hV]
      exact hf.aestronglyMeasurable
    have he := integral_map meas_join.aemeasurable hfm
    rw [join_law hK hV] at he
    exact he

end BlockMax.PairLaw
