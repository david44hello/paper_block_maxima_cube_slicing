-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.HighLevel
public import BlockMax.AdaptedDet
import all BlockMax.FaceWeight
import all BlockMax.Leverage

@[expose] public section
noncomputable section

open MeasureTheory Set Module Matrix
namespace BlockMax.HighLevel
open FaceScale AdaptedDet
variable {k d : ℕ} {P : Set (Radii k)}
local notation "w" => RadialLaw.weight (equal k d)

lemma inner_mass (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d)
    (b : Basis (Fin k) ℝ (Radii k)) (hb : ∀ i, 1 + b i ∈ region P d) :
    jac b * ((k:ℝ)+1)⁻¹ ^ k * Real.exp (-1) ≤ ∫ r in P, w r := by
  let t := ((k:ℝ)+1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  let S := rect b ∅ 1 0 t
  have hS : IsCompact S := rect_compact _ _ _ _ _
  have hu (r) (hr : r ∈ S) : r ∈ region P d := by
    obtain ⟨x,hx,rfl⟩ := hr
    have hbox : 0 ≤ x := fun i => by simpa using hx.1 i
    have hsum : ∑ i,x i ≤ 1 := by
      have he (i) : x i ≤ t := by simpa [size] using hx.2 i
      refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => he i).trans ?_
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,t,
        ← div_eq_mul_inv]
      exact (div_le_one (by positivity)).mpr (by linarith)
    let a : Option (Fin k) → ℝ := fun i => i.elim (1 - ∑ j, x j) x
    let v : Option (Fin k) → Radii k := fun i => i.elim 0 b
    have ha : ∀ i ∈ Finset.univ, 0 ≤ a i := by
      rintro (_|i) _
      · exact sub_nonneg.mpr hsum
      · exact hbox i
    have ha1 : ∑ i, a i = 1 := by rw [Fintype.sum_option]; exact sub_add_cancel _ _
    have hv : ∀ i ∈ Finset.univ, v i ∈ (fun r => 1+r) ⁻¹' region P d := by
      rintro (_|i) _
      · change (1:Radii k) + 0 ∈ region P d
        rw [add_zero]
        exact one h1 d
      · exact hb i
    have hh := ((convex hP hd).translate_preimage_right 1).sum_mem ha ha1 hv
    simpa [Fintype.sum_option,a,v,Option.elim,place,Basis.equivFun_symm_apply] using hh
  have hsub : S ⊆ P := fun r hr => (hu r hr).1
  have hi := weight_int hP d
  calc
    _ = ∫ _r in S, Real.exp (-1) := by
      rw [setIntegral_const,smul_eq_mul,rect_volume b ∅ (by decide : 0 < 1) ht.le]
      simp [size,t]
    _ ≤ ∫ r in S, w r :=
      setIntegral_mono_on (integrableOn_const hS.measure_lt_top.ne) (hi.mono_set hsub)
        hS.measurableSet (fun r hr => (hu r hr).2)
    _ ≤ _ := setIntegral_mono_set hi
      ((ae_restrict_mem hP.compact.measurableSet).mono fun r hr =>
        Leverage.weight_nonneg (hP.nonneg _ hr)) (Filter.Eventually.of_forall hsub)

def dualBound (k : ℕ) : ℝ := 34 * 2^k

theorem coordinate_variance (hP : Admissible P) (h1 : AtOne P) (hd : 2 ≤ d)
    (b : Basis (Fin k) ℝ (Radii k))
    (hu : ∀ r ∈ region P d, ∀ i, |coeff b i (r-1)| ≤ 1) (i : Fin k) :
    row b i ⬝ᵥ (gamma P d *ᵥ row b i) ≤ dualBound k := by
  have hd' : 0 < d := by omega
  have hfix (j : Fin k) : 34*(d:ℝ)^2 * size ∅ d j ^ 2 = 34 := by
    simp only [size,Finset.notMem_empty,ite_false,inv_pow]
    field_simp
  have hc : Control P b ∅ (34*(d:ℝ)^2) d := by
    intro r hr j
    rw [hfix]
    have hw := Leverage.weight_nonneg (d := d) (hP.nonneg _ hr)
    have hh : 0 ≤ w (contract r) :=
      Leverage.weight_nonneg (hP.nonneg _ (Leverage.halfway_mem hP h1.1 hr))
    rcases hw.eq_or_lt with hz|hz
    · rw [← hz,zero_mul]; positivity
    have hs := coeff_bound hP h1 hd b hu hr hz j
    have hc := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at hc
    have hx : Real.sqrt (w r) ≤ w (contract r) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨hh,?_⟩
      have h := Leverage.weight_halfway (d := d) (hP.nonneg _ h1.1) (hP.nonneg _ hr)
      rwa [show w 1 = 1 by simp [RadialLaw.weight],mul_one] at h
    have ht : (coeff b j (r-1))^2 ≤ 2*(1+(-Real.log (w r))^2) := by
      linarith only [hc,sq_nonneg (1 + Real.log (w r))]
    linarith only [mul_le_mul_of_nonneg_left ht hw,
      weight_log_sq hw (Leverage.weight_le_one hP h1 hr),hx]
  refine (dual_upper hP h1 b ∅ (by positivity : 0 < 34*(d:ℝ)^2)
    hd' hc i _ (row_dotProduct b i)).trans_eq ?_
  rw [mul_right_comm,hfix,dualBound]

end BlockMax.HighLevel
