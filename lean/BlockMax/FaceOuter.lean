-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.FaceVolume
public import BlockMax.Reductions
import all BlockMax.Leverage

@[expose] public section
noncomputable section

open MeasureTheory Set Module Filter
namespace BlockMax.FaceScale
variable {k d : ℕ} {P : Set (Radii k)}
local notation "w" => RadialLaw.weight (equal k d)

def Control (P : Set (Radii k)) (b : Basis (Fin k) ℝ (Radii k)) (I : Finset (Fin k))
    (C : ℝ) (d : ℕ) : Prop :=
  ∀ r ∈ P, ∀ i, RadialLaw.weight (equal k d) r * (coeff b i (r-1))^2 ≤
    C * size I d i ^ 2 * RadialLaw.weight (equal k d) (contract r)

theorem upper_mass (hP : Admissible P) (h1 : AtOne P) (b : Basis (Fin k) ℝ (Radii k))
    (I : Finset (Fin k)) {C : ℝ} (hC : 0 < C) (hd : 0 < d)
    (hc : Control P b I C d) :
    let B := 1 + 2 * 2^k * C
    (∫ r in P, w r) ≤ 2 * jac b * (2 * B)^k * (∏ i, size I d i) := by
  let K := 2 * (2:ℝ)^k
  have hk : 0 < K := by unfold K; positivity
  intro B
  have hb : 0 < B := by unfold B; positivity
  let S := rect b I d (-B) B
  have hs : IsCompact S := rect_compact _ _ _ _ _
  have hh (r) (hr : r ∈ P) : K * w r ≤ K * S.indicator (1 : Radii k → ℝ) r + w (contract r) := by
    have hw : 0 ≤ w r := Leverage.weight_nonneg (hP.nonneg _ hr)
    have ha : 0 ≤ w (contract r) :=
      Leverage.weight_nonneg (hP.nonneg _ (Leverage.halfway_mem hP h1.1 hr))
    by_cases hx : r ∈ S
    · rw [indicator_of_mem hx,Pi.one_apply]
      exact (mul_le_mul_of_nonneg_left (Leverage.weight_le_one hP h1 hr) hk.le).trans
        (le_add_of_nonneg_right ha)
    rw [indicator_of_notMem hx,mul_zero,zero_add]
    have hout : ∃ i, B * size I d i < |coeff b i (r-1)| := by
      by_contra! h
      apply hx
      rw [rect_mem]
      exact fun i => by rw [neg_mul]; exact abs_le.mp (h i)
    obtain ⟨i,hi⟩ := hout
    have hsi := size_pos I hd i
    have hq := pow_le_pow_left₀ (by positivity) hi.le 2
    rw [mul_pow,sq_abs] at hq
    have he := (mul_le_mul_of_nonneg_left hq hw).trans (hc _ hr i)
    have hu : K*C ≤ B^2 := by
      change K*C ≤ (1+K*C)^2
      nlinarith [sq_nonneg (K*C),mul_pos hk hC]
    apply le_of_mul_le_mul_left _ hC
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hsi)
    linarith only [he,mul_le_mul_of_nonneg_right hu (mul_nonneg hw (sq_nonneg (size I d i)))]
  have hmi := hP.compact.measure_lt_top (μ := volume)
  let _ : IsFiniteMeasure (volume.restrict P) := ⟨by rw [Measure.restrict_apply_univ]; exact hmi⟩
  have hi : IntegrableOn (S.indicator (1 : Radii k → ℝ)) P :=
    (integrable_const (1:ℝ)).indicator hs.measurableSet
  have hw : Continuous w := by unfold RadialLaw.weight; fun_prop
  have ht : Continuous (contract (k := k)) := by unfold contract; fun_prop
  have ha : IntegrableOn (fun r => w (contract r)) P := (hw.comp ht).continuousOn.integrableOn_compact (μ := volume) hP.compact
  have hp := setIntegral_mono_on ((weight_int hP d).const_mul K)
    ((hi.const_mul K).add ha) hP.compact.measurableSet hh
  have hm : (∫ r in P, S.indicator (1 : Radii k → ℝ) r) ≤
      jac b * (2 * B)^k * ∏ i, size I d i := by
    rw [integral_indicator_one hs.measurableSet,measureReal_restrict_apply hs.measurableSet]
    refine (measureReal_mono inter_subset_left hs.measure_lt_top.ne).trans_eq ?_
    rw [rect_volume _ _ hd (by linarith : -B ≤ B),sub_neg_eq_add,two_mul]
  have hmid := Leverage.integral_halfway_le hP h1.1 hw
    (fun r hr => Leverage.weight_nonneg (hP.nonneg r hr))
  change (∫ r in P, K * w r) ≤ ∫ r in P, K * S.indicator (1 : Radii k → ℝ) r + w (contract r) at hp
  rw [integral_const_mul,integral_add (hi.const_mul K) ha,integral_const_mul] at hp
  change (∫ r in P, w (contract r)) ≤ _ at hmid
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^k by positivity)
  unfold K at hp
  linarith only [hp,hmid,mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2:ℝ)^k)]

end BlockMax.FaceScale

namespace BlockMax
open FaceScale

/-- The volume of the block body after removing the exact two-scale Jacobian
stays between positive constants for each fixed normalized polytope. -/
theorem polytope_volume : FaceVolume := by
  intro k hk P hP h1 hp
  obtain ⟨b,I,hI,hb,hface,hrest⟩ := FaceBasis.exists_face_basis hP h1
  obtain ⟨ε,hε,hinner⟩ := inner_box hP h1 hb hface
  obtain ⟨C,hC,houter⟩ := outer_control hP h1 hp b I hrest
  have hj := jac_pos b
  refine ⟨jac b * ε^k / 2, 2 * jac b * (2 * (1 + 2 * 2^k * C))^k,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hd' : 0 < d := by omega
  have hu := Finset.prod_pos (s := Finset.univ) fun i _ => size_pos I hd' i
  rw [ratio_eq hP I hI hd',le_div_iff₀ hu,div_le_iff₀ hu]
  exact ⟨lower_mass hP b I hε hd' (hinner d hd'),upper_mass hP h1 b I hC hd' (houter d hd)⟩

end BlockMax
