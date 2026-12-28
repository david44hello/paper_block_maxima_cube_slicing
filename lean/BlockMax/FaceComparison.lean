-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.ProductAffinity
public import BlockMax.RampGain

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Real
open scoped Classical ENNReal
namespace BlockMax.PivotGain
open FaceDensity FaceAffinity PrefixLaw FixedRate PairLaw
variable {k d : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}
local notation "dim" => equal k d

def term (P : Set (Radii k)) (a : Coord m) (r s : Radii k) (x : Point m) :=
  risk (Scalar.ℓ (width P a.1 r) (width P a.1 s) (x a)) (predict P a x)

def riskAt (P : Set (Radii k)) (A : Labels m) (a : Coord m) (r s : Radii k) :=
  ∫ x, dens A r s x * term P a r s x

lemma width_meas (hP : Admissible P) (j : Fin k) : Measurable (width P j) := by
  rw [Independent.width_eq_sectionWidth hP]
  exact (Independent.compactDownSet hP).measurable_width j

lemma term_meas (hP : Admissible P) (a : Coord m) :
    Measurable (fun p : Radii k × Radii k × Point m => term P a p.1 p.2.1 p.2.2) := by
  have hw := width_meas hP a.1
  have hq := meas_predict hP a
  unfold term risk Scalar.ℓ Scalar.R Scalar.H
  simp only [posPart_def]
  fun_prop

lemma riskAt_int (hP : Admissible P) (A : Labels m) {r s : Radii k}
    (hr : ∀ j, 0 < r j) (hs : ∀ j, 0 < s j) (a : Coord m) :
    Integrable (fun x => dens A r s x * term P a r s x) := by
  have hm := (term_meas hP a).comp (show Measurable (fun x : Point m => (r,s,x)) by fun_prop)
  simp only [Function.comp_def] at hm
  have hf : Measurable (fun x => dens A r s x * term P a r s x) := (measurable_dens A r s).mul hm
  refine (integrable_dens A hr hs).mono' hf.aestronglyMeasurable ?_
  filter_upwards with x
  have hx := dens_nonneg A hr hs x
  have ht : 0 ≤ term P a r s x := risk_nn _ _
  rw [Real.norm_of_nonneg (mul_nonneg hx ht)]
  exact mul_le_of_le_one_right hx (risk_le _ _)

def coord (A : Labels m) (r s : Radii k) (a : Coord m) :=
  scalar (label A.1 a) (label A.2 a) (r a.1) (s a.1)

def central (P : Set (Radii k)) (u : ℝ) (r : Radii k) :=
  ∀ i, |r i - 1| ≤ u ∧ |width P i r - 1| ≤ u

lemma central_pos {u : ℝ} {r : Radii k} (hr : central P u r) (hu : u ≤ 1/8) (i : Fin k) :
    0 < r i := by linarith only [hu,(abs_le.mp (hr i).1).1]

lemma compare (hP : Admissible P) {A : Labels dim} (hA : distinct A)
    (i : Coord dim) (hi : label A.1 i = none ∧ label A.2 i = none)
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/8) {r r' s : Radii k}
    (hr : central P u r) (hr' : central P u r') (hs : central P u s)
    {c : ℝ} (hc : 0 ≤ c)
    (ha : c ≤ ∏ j ∈ Finset.univ.erase i,
      (∫ x, √(coord A r s j x) * √(coord A r' s j x))) :
    (width P i.1 r - width P i.1 r')^2 / 1024 * (c^2/2 * ∫ x, ramp u x) ≤
      riskAt P A i r s + riskAt P A i r' s := by
  have hp := central_pos hr hu'
  have hp' := central_pos hr' hu'
  have hq := central_pos hs hu'
  have hf (j : Coord dim) : Integrable (coord A r s j) :=
    integrable_scalar _ _ (hp _) (hq _)
  have hg (j : Coord dim) : Integrable (coord A r' s j) :=
    integrable_scalar _ _ (hp' _) (hq _)
  have hf0 (j : Coord dim) (x : ℝ) : 0 ≤ coord A r s j x :=
    scalar_nonneg _ _ (hp _) (hq _) x
  have hg0 (j : Coord dim) (x : ℝ) : 0 ≤ coord A r' s j x :=
    scalar_nonneg _ _ (hp' _) (hq _) x
  obtain ⟨hm,hb⟩ := weighted_overlap i (ramp_int hu) (fun x => ramp_nn _ x hu) hf hg hf0 hg0
    (fun j => integral_scalar (free hA j) (hp _) (hq _))
    (fun j => integral_scalar (free hA j) (hp' _) (hq _))
    (fun j => integrable_scalar_affinity _ _ (hp _) (hq _) (hp' _) (hq _)) hc ha
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  unfold riskAt
  rw [← integral_const_mul,← integral_add (riskAt_int hP A hp hq i) (riskAt_int hP A hp' hq i)]
  apply integral_mono (hm.const_mul _) ((riskAt_int hP A hp hq i).add (riskAt_int hP A hp' hq i))
  intro x
  have he (b : Radii k) : dens A b s x = Scalar.f (b i.1) (s i.1) (x i) *
      ∏ j ∈ Finset.univ.erase i, coord A b s j (x j) := by
    change (∏ j, coord A b s j (x j)) = _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [coord,hi.1,hi.2,scalar]
  simp only [prodAt,Pi.add_apply,he]
  exact ramp_testing hu hu' (hr i.1).2 (hr' i.1).2 (hr i.1).1 (hr' i.1).1
    (hs i.1).1 (hs i.1).2 (Finset.prod_nonneg fun j _ => hf0 j _)
    (Finset.prod_nonneg fun j _ => hg0 j _) (predict P i x)


lemma riskAt_meas (hP : Admissible P) (A : Labels m) (a : Coord m) :
    Measurable (Function.uncurry (riskAt P A a)) := by
  have h := ((measurable_dens_joint A).mul (term_meas hP a)).comp
    (show Measurable (fun p : (Radii k × Radii k) × Point m =>
      (p.1.1,p.1.2,p.2)) by fun_prop)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma riskAt_mem (hP : Admissible P) {A : Labels m} (hA : distinct A)
    (a : Coord m) (r s : Radii k) (hr : ∀ j, 0 < r j) (hs : ∀ j, 0 < s j) :
    riskAt P A a r s ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg fun x => mul_nonneg (dens_nonneg A hr hs x) (risk_nn _ _),?_⟩
  exact (integral_mono (riskAt_int hP A hr hs a) (integrable_dens A hr hs)
    (fun x => mul_le_of_le_one_right (dens_nonneg A hr hs x) (risk_le _ _))).trans_eq
      (integral_dens hA hr hs)

theorem compare_eventually (k : ℕ) {J : ℝ} (hJ : 1 ≤ J) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ d : ℕ in atTop,
      ∀ P : Set (Radii k), Admissible P → ∀ A : Labels (equal k d), distinct A →
      ∀ i : Coord (equal k d), label A.1 i = none ∧ label A.2 i = none →
      ∀ r r' s : Radii k, central P (J*step d) r → central P (J*step d) r' →
      central P (J*step d) s →
      B * log d * (width P i.1 r - width P i.1 r')^2 ≤
        riskAt P A i r s + riskAt P A i r' s := by
  obtain ⟨C,hC,he⟩ := eventually_scalar_affinity hJ
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hf := factor_pos k C
  refine ⟨factor k C ^ 2 / 8192,by positivity,?_⟩
  filter_upwards [he,eventually_ramp hJ,hn.eventually (eventually_ge_atTop (2*C)),
    eventually_gt_atTop 0] with d hd hu hdc hd'
  intro P hP A hA i hi r r' s hr hr' hs
  have hle : C / d ≤ (1:ℝ)/2 := (div_le_iff₀ (by positivity : (0:ℝ)<d)).mpr (by linarith)
  have ha : factor k C ≤ ∏ j ∈ Finset.univ.erase i, (∫ x, √(coord A r s j x) *
      √(coord A r' s j x)) := by
    refine (prod_cost hC hd' A i).trans (Finset.prod_le_prod₀ (fun j _ => (exp_pos _).le) ?_)
    intro j _
    exact (exp_pair _ (by positivity) hle _ _).trans
      (hd (central_pos hr hu.2.1 j.1) (central_pos hs hu.2.1 j.1)
        (central_pos hr' hu.2.1 j.1) (central_pos hs hu.2.1 j.1)
        (hr j.1).1 (hs j.1).1 (hr' j.1).1 (hs j.1).1 _ _ (free hA j))
  refine le_trans ?_ (compare hP hA i hi hu.1 hu.2.1 hr hr' hs hf.le ha)
  linarith only [mul_le_mul_of_nonneg_left hu.2.2 (by positivity :
    0 ≤ (width P i.1 r - width P i.1 r')^2 * factor k C^2)]

end BlockMax.PivotGain
