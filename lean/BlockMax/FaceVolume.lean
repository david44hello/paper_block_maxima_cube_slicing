-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.FaceLower
public import BlockMax.Polytope
public import BlockMax.FaceWeight
import all BlockMax.Leverage

@[expose] public section
noncomputable section

open MeasureTheory Set Module Filter
namespace BlockMax.FaceScale
variable {k d : ℕ} {P : Set (Radii k)}

local notation "w" => RadialLaw.weight (equal k d)

def jac (b : Basis (Fin k) ℝ (Radii k)) :=
  |LinearMap.det b.equivFun.symm.toLinearMap|

lemma jac_pos (b : Basis (Fin k) ℝ (Radii k)) : 0 < jac b := by
  rw [jac,← LinearEquiv.coe_det]
  exact abs_pos.mpr (Units.ne_zero _)

def rect (b : Basis (Fin k) ℝ (Radii k)) (I : Finset (Fin k))
    (d : ℕ) (a c : ℝ) := place b '' Icc (fun i => a * size I d i) (fun i => c * size I d i)

lemma rect_compact (b : Basis (Fin k) ℝ (Radii k)) (I : Finset (Fin k))
    (d : ℕ) (a c : ℝ) : IsCompact (rect b I d a c) :=
  isCompact_Icc.image (continuous_const.add b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional)

lemma rect_mem (b : Basis (Fin k) ℝ (Radii k)) (I : Finset (Fin k))
    (d : ℕ) (a c : ℝ) (r : Radii k) :
    r ∈ rect b I d a c ↔ ∀ i,
      a * size I d i ≤ coeff b i (r-1) ∧ coeff b i (r-1) ≤ c * size I d i := by
  constructor
  · rintro ⟨x,hx,rfl⟩ i
    change _ ≤ b.equivFun (1+b.equivFun.symm x-1) i ∧
      b.equivFun (1+b.equivFun.symm x-1) i ≤ _
    rw [add_sub_cancel_left,LinearEquiv.apply_symm_apply]
    exact ⟨hx.1 i,hx.2 i⟩
  · intro h
    refine ⟨b.equivFun (r-1),⟨fun i => (h i).1,fun i => (h i).2⟩,?_⟩
    rw [place,LinearEquiv.symm_apply_apply,add_sub_cancel]

lemma rect_volume (b : Basis (Fin k) ℝ (Radii k)) (I : Finset (Fin k))
    (hd : 0 < d) {a c : ℝ} (hac : a ≤ c) :
    volume.real (rect b I d a c) = jac b * (c-a)^k * ∏ i, size I d i := by
  let S := Icc (fun i => a * size I d i) (fun i => c * size I d i)
  have he : (fun r : Radii k => 1 + r) ⁻¹' rect b I d a c =
      b.equivFun.symm.toLinearMap '' S := by
    ext r
    simp only [rect,place,mem_preimage,mem_image,add_right_inj]
    rfl
  rw [measureReal_def,← measure_preimage_add volume (1 : Radii k),he,
    Measure.addHaar_image_linearMap,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  unfold S
  rw [Real.volume_Icc_pi,ENNReal.toReal_prod]
  have h (i) : (ENNReal.ofReal (c * size I d i - a * size I d i)).toReal =
      (c-a) * size I d i := by
    rw [← sub_mul, ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hac) (size_pos I hd i).le)]
  simp_rw [h,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact (mul_assoc _ _ _).symm

lemma weight_int (hP : Admissible P) (d : ℕ) :
    IntegrableOn (RadialLaw.weight (equal k d)) P := by
  apply ContinuousOn.integrableOn_compact hP.compact
  unfold RadialLaw.weight
  fun_prop

theorem lower_mass (hP : Admissible P) (b : Basis (Fin k) ℝ (Radii k))
    (I : Finset (Fin k)) {ε : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hin : ∀ x ∈ Icc 0 (fun i => ε * size I d i), place b x ∈ P ∧ 1/2 ≤ w (place b x)) :
    jac b * ε^k / 2 * (∏ i, size I d i) ≤ ∫ r in P, w r := by
  let S := rect b I d 0 ε
  have hs := rect_compact b I d 0 ε
  have h (r) (hr : r ∈ S) : r ∈ P ∧ 1/2 ≤ w r := by
    obtain ⟨x,hx,rfl⟩ := hr
    exact hin x ⟨fun i => by simpa using hx.1 i,hx.2⟩
  have hsub : S ⊆ P := fun r hr => (h r hr).1
  have hw := weight_int hP d
  have hi : IntegrableOn (fun _ => (1/2:ℝ)) S := integrableOn_const hs.measure_lt_top.ne
  calc
    _ = ∫ _r in S, (1/2:ℝ) := by
      rw [setIntegral_const,smul_eq_mul,rect_volume b I hd hε.le,sub_zero]
      ring
    _ ≤ ∫ r in S, w r := setIntegral_mono_on hi (hw.mono_set hsub) hs.measurableSet
      (fun r hr => (h r hr).2)
    _ ≤ _ := setIntegral_mono_set hw
      ((ae_restrict_mem hP.compact.measurableSet).mono fun r hr =>
        Leverage.weight_nonneg (hP.nonneg _ hr)) (Filter.Eventually.of_forall hsub)

lemma ratio_eq (hP : Admissible P) (I : Finset (Fin k)) (hI : I.card = faceDim P)
    (hd : 0 < d) : volumeRatio P d = (∫ r in P, w r) / (∏ i, size I d i) := by
  have he : Fintype.card (Coord (equal k d)) = k * d := by
    unfold Coord
    rw [Fintype.card_sigma]
    trans ∑ _i : Fin k, d
    · exact Finset.sum_congr rfl fun _ _ => Fintype.card_fin d
    · simp
  have hm : ∀ i, 0 < equal k d i := fun _ => hd
  rw [volumeRatio, RadialLaw.volumeReal_body hm hP, he,← hI,← scale_cancel I hd]
  simp_rw [RadialLaw.density_eq,integral_const_mul]
  simp only [equal,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,← pow_mul]
  rw [Nat.mul_comm d k,mul_assoc,mul_div_mul_left _ _ (by positivity),
    mul_div_mul_left _ _ (by positivity)]

end BlockMax.FaceScale
