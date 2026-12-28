-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Gaussian
public import BlockMax.LocationMix
public import BlockMax.TriangleCost
public import BlockMax.Independent

@[expose] public section
noncomputable section

open MeasureTheory Matrix Set
open scoped ENNReal
namespace BlockMax.MixedReference
open PairLaw LocationMix TriangleCost
variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ} {a : ℝ}
abbrev Raw (m : Fin k → ℕ) := Pair (Coord m)
abbrev Trial (m : Fin k → ℕ) := Raw m × Radii k

def experiment (P : Set (Radii k)) (m : Fin k → ℕ) : Measure (Trial m) :=
  (pairs (body P m)).prod (offsets k)

def center (P : Set (Radii k)) (x : Raw m) (i : Fin k) :=
  Scalar.R (permitted P i x.1) (permitted P i x.2)

def location (P : Set (Radii k)) (a : ℝ) (x : Raw m) : Radii k :=
  a⁻¹ • center P x

def scalarScore (P : Set (Radii k)) (a : ℝ) (t : Coord m) (z : Trial m) :=
  cost a (center P z.1 t.1 + a * z.2 t.1) (mid z.1 t)

def gaussianScore (P : Set (Radii k)) (a : ℝ) (S : Matrix (Fin k) (Fin k) ℝ)
    (c : Radii k) (z : Trial m) :=
  Gaussian.price S c (location P a z.1 + z.2)

def envelope (m : Fin k → ℕ) (a : ℝ) (S : Matrix (Fin k) (Fin k) ℝ)
    (c : Radii k) (s : Point m) (y : Radii k) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-Gaussian.price S c y)) *
    ENNReal.ofReal (∏ t : Coord m, ref (max a (a*y t.1)) (s t))

lemma envelope_meas (m : Fin k → ℕ) (a : ℝ) (S : Matrix (Fin k) (Fin k) ℝ) (c : Radii k) :
    Measurable (Function.uncurry (envelope m a S c)) := by
  have hh := Gaussian.measurable_price S c
  change Measurable (fun z : Point m × Radii k => envelope m a S c z.1 z.2)
  unfold envelope ref
  simp only [posPart_def]
  fun_prop

lemma envelope_mass (m : Fin k → ℕ) (ha : 0 < a) {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosDef) (c : Radii k) :
    (∫⁻ y, ∫⁻ s, envelope m a S c s y) = 1 := by
  refine Eq.trans ?_ (Gaussian.norm_price_nn hS c)
  apply lintegral_congr
  intro y
  let f := fun (t : Coord m) => ref (max a (a*y t.1))
  have he : (∫ s : Point m, ∏ t, f t (s t)) = 1 := by
    rw [volume_pi,integral_fintype_prod_eq_prod f]
    exact Finset.prod_eq_one fun i _ => integral_ref (lt_of_lt_of_le ha (le_max_left _ _))
  have hi := Integrable.of_integral_ne_zero (he.trans_ne one_ne_zero)
  have hn : 0 ≤ᵐ[volume] (fun s : Point m => ∏ t, f t (s t)) :=
    ae_of_all _ fun s => Finset.prod_nonneg fun _ _ => div_nonneg (posPart_nonneg _) (sq_nonneg _)
  unfold envelope
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hi hn,he,ENNReal.ofReal_one,mul_one]

lemma measurable_center (hP : Admissible P) (m : Fin k → ℕ) :
    Measurable (center (m := m) P) := by
  refine Measurable.of_eval fun i => ?_
  have hw := Independent.measurable_permitted (m := m) hP i
  exact ((hw.comp measurable_fst).add (hw.comp measurable_snd)).div_const _

lemma measurable_location (hP : Admissible P) (m : Fin k → ℕ) (a : ℝ) :
    Measurable (location (m := m) P a) :=
  (measurable_const (a := a⁻¹)).smul (measurable_center hP m)

lemma midpoint_le (hP : Admissible P) {x : Raw m}
    (hx : x.1 ∈ body P m) (hy : x.2 ∈ body P m) (t : Coord m) :
    |mid x t| ≤ center P x t.1 := by
  have hb (p : Point m) (hp : p ∈ body P m) : |p t| ≤ permitted P t.1 p := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (fun j => p ⟨t.1,j⟩) t.2).trans (hP.le_width hp t.1)
  change |(2:ℝ)⁻¹ * (x.1 t + x.2 t)| ≤ (permitted P t.1 x.1 + permitted P t.1 x.2)/2
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2⁻¹)]
  linarith only [abs_add_le (x.1 t) (x.2 t),hb _ hx,hb _ hy]

theorem reference_on_sample (hP : Admissible P) (ha : 0 < a)
    (S : Matrix (Fin k) (Fin k) ℝ) (c : Radii k) {z : Trial m}
    (hx : z.1.1 ∈ body P m) (hy : z.1.2 ∈ body P m)
    (hu : z.2 ∈ Icc 1 (fun _ => 2)) :
    ENNReal.ofReal (Real.exp (-(gaussianScore P a S c z + ∑ t, scalarScore P a t z))) =
      envelope m a S c (mid z.1) (location P a z.1 + z.2) := by
  have he (t : Coord m) : Real.exp (-scalarScore P a t z) =
      ref (max a (a*(location P a z.1 + z.2) t.1)) (mid z.1 t) := by
    have hl : a ≤ a*z.2 t.1 := le_mul_of_one_le_right ha.le (hu.1 _)
    have hb := midpoint_le hP (x := z.1) hx hy t
    rw [show a*(location P a z.1+z.2) t.1 = center P z.1 t.1 + a*z.2 t.1 by
      simp only [location,Pi.smul_apply,smul_eq_mul,Pi.add_apply,mul_add,
        mul_inv_cancel_left₀ ha.ne'], max_eq_right (by linarith [abs_nonneg (mid z.1 t)])]
    exact exp_neg_cost_eq_ref ha (by linarith)
  rw [neg_add,Real.exp_add,← Finset.sum_neg_distrib,Real.exp_sum,ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [he]
  rfl

theorem upper (hP : Admissible P) (hm : ∀ i, 0 < m i) (ha : 0 < a)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (c : Radii k)
    (hg : Integrable (gaussianScore P a S c) (experiment P m))
    (hi : ∀ t, Integrable (scalarScore P a t) (experiment P m)) :
    midEntropy (body P m) ≤ (∫ z, gaussianScore P a S c z ∂experiment P m) +
      ∑ t, ∫ z, scalarScore P a t z ∂experiment P m := by
  let _ := hP.uniform_probability hm
  have hs : Integrable (fun z => ∑ t, scalarScore P a t z) (experiment P m) :=
    integrable_finsetSum _ (fun t _ => hi t)
  rw [← integral_finsetSum _ (fun t _ => hi t),← integral_add hg hs]
  refine entropy_upper (hP.body_compact _) (hP.volume_pos hm) _ (envelope_meas m a S c)
    (envelope_mass m ha hS c).le _ (measurable_location hP m a) (hg.add hs) ?_
  have hxy : ∀ᵐ p ∂pairs (body P m), p.1 ∈ body P m ∧ p.2 ∈ body P m :=
    (Measure.quasiMeasurePreserving_fst.ae (hP.ae_body m)).and
      (Measure.quasiMeasurePreserving_snd.ae (hP.ae_body m))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hxy,
    Measure.quasiMeasurePreserving_snd.ae (LocationMix.support k)] with z hz hu
  exact (reference_on_sample hP ha S c hz.1 hz.2 hu).le

end BlockMax.MixedReference
