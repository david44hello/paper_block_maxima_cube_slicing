-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.PrefixDefs
public import BlockMax.PriorMoments

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace BlockMax.PrefixMoment
open PrefixLaw Symbols PriorMoments
variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)} {t : Coord m}

def forecast (P : Set (Radii k)) (t : Coord m) (f : Code t → ℝ)
    (A : Labels m) (r s : Radii k) :=
  FiniteFisher.mean (pmf P t A r s) f

def prediction (P : Set (Radii k)) (t : Coord m) (f : Code t → ℝ)
    (A : Labels m) (r : Radii k) :=
  ∫ s, forecast P t f A r s ∂law P m

def risk (P : Set (Radii k)) (t : Coord m) (f : Code t → ℝ)
    (A : Labels m) (r : Radii k) :=
  ∫ s, PrefixLaw.loss P t f A r s ∂law P m

lemma total (P : Set (Radii k)) (t : Coord m) (A : Labels m) (r s : Radii k)
    (u : Seen t) : ∑ j, pmf P t A r s u j = 1 := by
  unfold pmf
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun j => FaceChannel.mass _ j _ _ _ _)]
  exact FaceChannel.total _ _ _ _ _

lemma positive_mass (P : Set (Radii k)) (t : Coord m) (A : Labels m) (r s : Radii k)
    (u : Seen t) (j : Fin (scales (m u.val.1)+1)) : 0 < pmf P t A r s u j :=
  FaceChannel.mass_pos (Nat.le_of_lt_succ j.isLt) _ _ _ _

lemma nn (P : Set (Radii k)) (t : Coord m) (A : Labels m) (r s : Radii k)
    (z : Code t) : 0 ≤ FiniteFisher.joint (pmf P t A r s) z :=
  Finset.prod_nonneg fun u _ => (positive_mass P t A r s u _).le

lemma smooth_joint (P : Set (Radii k)) (t : Coord m) (A : Labels m) (z : Code t) :
    ContDiff ℝ 2 (fun x : Radii k × Radii k => FiniteFisher.joint (pmf P t A x.1 x.2) z) := by
  unfold FiniteFisher.joint
  refine contDiff_prod (f := fun (u : Seen t) (x : Radii k × Radii k) =>
    pmf P t A x.1 x.2 u (z u)) (fun u _ => ?_)
  let i := u.val.1
  have h : ContDiff ℝ 2 (fun x : Radii k × Radii k =>
      (x.1 i / meanWidth P m i, x.2 i / meanWidth P m i)) := by fun_prop
  have hh := (FaceChannel.mass_smooth (m i) (z u) (label A.1 u.val) (label A.2 u.val)).comp h
  exact hh

lemma smooth_forecast (P : Set (Radii k)) (t : Coord m) (f : Code t → ℝ) (A : Labels m) :
    ContDiff ℝ 2 (Function.uncurry (forecast P t f A)) := by
  unfold forecast FiniteFisher.mean
  exact ContDiff.sum fun z _ => (smooth_joint P t A z).mul contDiff_const

lemma smooth_prediction (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (t : Coord m) (f : Code t → ℝ) (A : Labels m) :
    ContDiff ℝ 2 (prediction P t f A) := by
  let _ := probability hP hm
  exact CompactMean.smooth hP.compact (support hP m) (smooth_forecast P t f A)

lemma signal_eq (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (r s : Radii k) :
    PrefixLaw.signal P m i r s = deviation P m i r + deviation P m i s := by
  unfold PrefixLaw.signal deviation
  ring

lemma measurable_loss (hP : Admissible P) (t : Coord m) (f : Code t → ℝ) (A : Labels m) :
    Measurable (Function.uncurry (PrefixLaw.loss P t f A)) := by
  have hw := measurable_deviation hP m t.1
  have hs : Measurable (Function.uncurry (PrefixLaw.signal P m t.1)) := by
    change Measurable (fun rs : Radii k × Radii k => PrefixLaw.signal P m t.1 rs.1 rs.2)
    simp only [signal_eq]
    exact (hw.comp measurable_fst).add (hw.comp measurable_snd)
  unfold PrefixLaw.loss FiniteFisher.mean
  exact Finset.measurable_fun_sum _ fun z _ =>
    (smooth_joint P t A z).continuous.measurable.mul
      ((measurable_const.sub hs).pow_const 2)

lemma loss_nn (P : Set (Radii k)) (t : Coord m) (f : Code t → ℝ)
    (A : Labels m) (r s : Radii k) : 0 ≤ PrefixLaw.loss P t f A r s :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (nn _ _ _ _ _ _) (sq_nonneg _)

lemma loss_bound (hP : Admissible P) (hm : ∀ i, 0 < m i) (t : Coord m) (f : Code t → ℝ) :
    ∃ C : ℝ, ∀ A : Labels m, ∀ r ∈ P, ∀ s ∈ P, ‖PrefixLaw.loss P t f A r s‖ ≤ C := by
  obtain ⟨B,hB⟩ := hP.upper t.1
  let M := meanWidth P m t.1
  have hM : 0 < M := hP.meanWidth_pos hm t.1
  have hw (r) (hr : r ∈ P) : |width P t.1 r / M| ≤ B / M := by
    rw [abs_of_nonneg (div_nonneg ((hP.nonneg _ hr t.1).trans (hP.le_width hr _)) hM.le)]
    exact div_le_div_of_nonneg_right (by simpa using hB _ (hP.width_mem hr t.1)) hM.le
  obtain ⟨C,hC⟩ := (Set.finite_range (fun z => |f z|)).bddAbove
  refine ⟨(C + 2 * (B/M) + 2)^2,?_⟩
  intro A r hr s hs
  rw [Real.norm_of_nonneg (loss_nn _ _ _ _ _ _)]
  let p := pmf P t A r s
  have hsum : ∑ z, FiniteFisher.joint p z = 1 := FiniteFisher.total (total P t A r s)
  calc
    _ ≤ ∑ z, FiniteFisher.joint p z * (C+2*(B/M)+2)^2 := by
      refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (nn _ _ _ _ _ _)
      dsimp only
      rw [← sq_abs (f z - _)]
      apply pow_le_pow_left₀ (abs_nonneg _) _ 2
      have hc := abs_le.mp (show |f z| ≤ C from hC ⟨z,rfl⟩)
      have ha := abs_le.mp (hw r hr)
      have hb := abs_le.mp (hw s hs)
      change |f z - (width P t.1 r / M + width P t.1 s / M - 2)| ≤ _
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    _ = _ := by rw [← Finset.sum_mul,hsum,one_mul]

lemma loss_int (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (t : Coord m) (f : Code t → ℝ) (A : Labels m) {r : Radii k} (hr : r ∈ P) :
    Integrable (PrefixLaw.loss P t f A r) (law P m) := by
  let _ := probability hP hm
  obtain ⟨C,hC⟩ := loss_bound hP hm t f
  exact Integrable.of_bound ((measurable_loss hP t f A).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
    ((support hP m).mono fun _ hs => hC A r hr _ hs)

lemma risk_int (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (t : Coord m) (f : Code t → ℝ) (A : Labels m) :
    Integrable (risk P t f A) (law P m) := by
  let _ := probability hP hm
  obtain ⟨C,hC⟩ := loss_bound hP hm t f
  have h : Integrable (Function.uncurry (PrefixLaw.loss P t f A)) ((law P m).prod (law P m)) := by
    refine Integrable.of_bound (measurable_loss hP t f A).aestronglyMeasurable C ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (support hP m),
      Measure.quasiMeasurePreserving_snd.ae (support hP m)] with z hz₁ hz₂
    exact hC A z.1 hz₁ z.2 hz₂
  exact h.integral_prod_left

end BlockMax.PrefixMoment
