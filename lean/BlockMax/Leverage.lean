-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Gamma
public import BlockMax.Independent
public import BlockMax.RadialLaw

/-!
# Elementary bounds for the scale and means of block radii

For equal blocks we contract the radial law halfway toward a point of at least
half the maximum weight. The Jacobian is `2⁻ᵏ` and the weight drops by at most
a factor of two. Applying this comparison to the centered second moment bounds
the displacement of the point from the mean. The all-ones vector and a point
lower by `1/(2d)` in one coordinate then give the lower bound on the scale.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Set
open scoped Pointwise
namespace BlockMax.Leverage

variable {k d : ℕ} {P : Set (Radii k)}

local notation "μ" => uniform (body P (equal k d))
local notation "w" => RadialLaw.weight (equal k d)

/-- The midpoint map for the contraction toward `a`. -/
private def halfway (a r : Radii k) : Radii k :=
  (2 : ℝ)⁻¹ • r + (2 : ℝ)⁻¹ • a

private lemma halfway_apply (a r : Radii k) (i : Fin k) :
    halfway a r i = (r i + a i) / 2 := by
  simp only [halfway, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma halfway_mem (hP : Admissible P) {a r : Radii k} (ha : a ∈ P) (hr : r ∈ P) :
    halfway a r ∈ P :=
  hP.convex hr ha (by norm_num) (by norm_num) (by norm_num)

private lemma weight_nonneg {r : Radii k} (hr : 0 ≤ r) :
    0 ≤ w r :=
  Finset.prod_nonneg fun i _ => pow_nonneg (hr i) _

private lemma weight_le_one (hP : Admissible P) (h1 : AtOne P) {r : Radii k}
    (hr : r ∈ P) : w r ≤ 1 := by
  simp only [RadialLaw.weight, equal, Finset.prod_pow]
  exact pow_le_one₀ (Finset.prod_nonneg fun i _ => hP.nonneg _ hr i) (h1.2 r hr)

/-- Coordinatewise AM–GM gives midpoint log-concavity even on the boundary. -/
private lemma weight_halfway {a r : Radii k} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    w r * w a ≤ w (halfway a r) ^ 2 := by
  unfold RadialLaw.weight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (pow_nonneg (hr i) _)
    (pow_nonneg (ha i) _)) fun i _ => ?_
  rw [← mul_pow, pow_right_comm, halfway_apply]
  exact pow_le_pow_left₀ (mul_nonneg (hr i) (ha i)) (by nlinarith [sq_nonneg (r i - a i)]) _

/-- A contraction toward a point of weight at least `1/2` loses at most a factor two
in weight on a product-normalized admissible set. -/
private lemma weight_comparison (hP : Admissible P) (h1 : AtOne P) {a r : Radii k}
    (ha : a ∈ P) (hwa : 1 / 2 ≤ w a) (hr : r ∈ P) :
    w r ≤ 2 * w (halfway a r) := by
  have hwr : 0 ≤ w r := weight_nonneg (hP.nonneg _ hr)
  have hmid : 0 ≤ w (halfway a r) := weight_nonneg (hP.nonneg _ (halfway_mem hP ha hr))
  have hlog : w r * w a ≤ w (halfway a r) ^ 2 :=
    weight_halfway (hP.nonneg _ ha) (hP.nonneg _ hr)
  have hmax : w r ≤ 1 := weight_le_one hP h1 hr
  nlinarith [mul_le_mul_of_nonneg_left hwa hwr, mul_le_mul_of_nonneg_left hmax hwr]

/-- The half-scale change of variables costs `2^k` for a nonnegative integrand
on an admissible set containing the center. -/
private lemma integral_halfway_le (hP : Admissible P) {a : Radii k} (ha : a ∈ P)
    {g : Radii k → ℝ} (hg : Continuous g) (hg0 : ∀ r ∈ P, 0 ≤ g r) :
    (∫ r in P, g (halfway a r)) ≤ 2 ^ k * ∫ r in P, g r := by
  let z := (2 : ℝ)⁻¹ • a
  let S := (2 : ℝ)⁻¹ • P
  have hsub : (· + z) '' S ⊆ P := by
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact halfway_mem hP ha hr
  have hnn : 0 ≤ᵐ[volume.restrict P] g :=
    (ae_restrict_mem hP.compact.measurableSet).mono fun r hr => hg0 r hr
  calc
    _ = ((2 : ℝ)⁻¹ ^ Module.finrank ℝ (Radii k))⁻¹ • ∫ y in S, g (y + z) :=
      Measure.setIntegral_comp_smul_of_pos volume (fun y => g (y + z)) P (by norm_num)
    _ = 2 ^ k * ∫ y in (· + z) '' S, g y := by
      rw [(measurePreserving_add_right volume z).setIntegral_image_emb
        (Homeomorph.addRight z).measurableEmbedding]
      simp only [Radii, Module.finrank_pi, Fintype.card_fin, inv_pow, inv_inv, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (hg.continuousOn.integrableOn_compact hP.compact) hnn
        hsub.eventuallySubset) (by positivity)

/-- On a normalized admissible body with positive equal block sizes, contraction
toward a point of weight at least `1/2` controls every nonnegative continuous test. -/
private lemma expectation_halfway_le (hP : Admissible P) (h1 : AtOne P) (hd : 0 < d)
    {a : Radii k} (ha : a ∈ P) (hwa : 1 / 2 ≤ w a)
    {f : Radii k → ℝ} (hf : Continuous f) (hf0 : ∀ r, 0 ≤ f r) :
    (∫ x, f (halfway a (radius x)) ∂μ) ≤ 2 * 2 ^ k * ∫ x, f (radius x) ∂μ := by
  have hm : ∀ i, 0 < equal k d i := fun _ => hd
  have hw : Continuous w := by unfold RadialLaw.weight; fun_prop
  have hc : Continuous (halfway a) := by unfold halfway; fun_prop
  have hg : Continuous (fun r => w r * f r) := hw.mul hf
  have hg0 (r : Radii k) (hr : r ∈ P) : 0 ≤ w r * f r :=
    mul_nonneg (weight_nonneg (hP.nonneg _ hr)) (hf0 r)
  rw [RadialLaw.integral_uniform_weight hm hP (f := fun r => f (halfway a r))
      (hf.comp hc).measurable,
    RadialLaw.integral_uniform_weight hm hP hf.measurable, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (RadialLaw.integral_weight_pos hm hP).le
  calc
    _ ≤ ∫ r in P, 2 * (w (halfway a r) * f (halfway a r)) := by
      refine setIntegral_mono_on (f := fun r => w r * f (halfway a r))
        (g := fun r => 2 * (w (halfway a r) * f (halfway a r)))
        ((hw.mul (hf.comp hc)).continuousOn.integrableOn_compact hP.compact)
        ((continuous_const.mul (hg.comp hc)).continuousOn.integrableOn_compact hP.compact)
        hP.compact.measurableSet fun r hr => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (weight_comparison hP h1 ha hwa hr) (hf0 _)
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (integral_halfway_le hP ha hg hg0) (by norm_num)

/-- For positive equal block sizes, the variance of any one radius of an admissible
body is bounded by the square of the maximal directional standard deviation. -/
theorem variance_radius_le (hP : Admissible P) (hk : 1 ≤ k) (hd : 0 < d) (i : Fin k) :
    Var[fun x => radius x i; μ] ≤ sigma P d ^ 2 := by
  obtain ⟨_, _, _, _, hmax⟩ := sigma_spec hk hP hd
  have hunit : Pi.single i (1 : ℝ) ∈ directions k := by
    simp [directions, Pi.single_apply]
  have h := hmax _ hunit
  rw [single_dotProduct, one_mul, mulVec, dotProduct_single, mul_one] at h
  change covariance (fun x => radius x i) (fun x => radius x i) μ ≤ _ at h
  have hi : Continuous (fun x : Point (equal k d) => radius x i) :=
    (continuous_apply i).comp continuous_radius
  rwa [covariance_self hi.aemeasurable] at h

/-- For positive equal blocks, the mean of a contracted centered radius is
half the displacement from its original mean to the center. -/
private lemma mean_halfway (hP : Admissible P) (hd : 0 < d) (a : Radii k) (i : Fin k) :
    (∫ x, halfway a (radius x) i - (∫ y, radius y i ∂μ) ∂μ) =
      (a i - (∫ y, radius y i ∂μ)) / 2 := by
  have hm : ∀ i, 0 < equal k d i := fun _ => hd
  let _ := hP.uniform_probability hm
  have hi : Integrable (fun x => radius x i) μ :=
    (hP.continuous_l2 hm ((continuous_apply i).comp continuous_radius)).integrable
      (by norm_num)
  have hi' : Integrable (fun x => (radius x i + a i) / 2) μ :=
    (hi.add (integrable_const _)).div_const _
  simp_rw [halfway_apply]
  rw [integral_sub hi' (integrable_const _),
    integral_div, integral_add hi (integrable_const _), integral_const, integral_const,
    probReal_univ, one_smul, one_smul]
  ring

/-- Displacement constant for the radial mean in dimension `k`. -/
def C (k : ℕ) : ℝ := Real.sqrt (8 * 2 ^ k)

/-- Positive lower bound on the product of block size and scale. -/
def c (k : ℕ) : ℝ := 1 / (4 * C k)

/-- The displacement constant is positive for every block count. -/
theorem C_pos (k : ℕ) : 0 < C k := by unfold C; positivity

/-- The scale constant is positive for every block count. -/
theorem c_pos (k : ℕ) : 0 < c k := by
  unfold c
  exact one_div_pos.mpr (mul_pos (by norm_num) (C_pos k))

/-- In a normalized admissible body with positive equal blocks, every point
of weight at least `1/2` is near the mean in each coordinate. -/
theorem mean_radius_sub_le_of_weight (hP : Admissible P) (h1 : AtOne P)
    (hk : 1 ≤ k) (hd : 0 < d) {a : Radii k} (ha : a ∈ P) (hwa : 1 / 2 ≤ w a)
    (i : Fin k) :
    |(∫ x, radius x i ∂μ) - a i| ≤ C k * sigma P d := by
  have hm : ∀ i, 0 < equal k d i := fun _ => hd
  let _ := hP.uniform_probability hm
  let M := ∫ x, radius x i ∂μ
  let F := fun x : Point (equal k d) => halfway a (radius x) i - M
  have hR : Continuous (fun x : Point (equal k d) => radius x i) :=
    (continuous_apply i).comp continuous_radius
  have hF : Continuous F := by
    unfold F
    have hc : Continuous (halfway a) := by unfold halfway; fun_prop
    exact ((continuous_apply i).comp (hc.comp continuous_radius)).sub continuous_const
  have hsq : ((a i - M) / 2) ^ 2 ≤ 2 * 2 ^ k * sigma P d ^ 2 := by
    calc
      _ = (∫ x, F x ∂μ) ^ 2 := congrArg (· ^ 2) (mean_halfway hP hd a i).symm
      _ ≤ ∫ x, F x ^ 2 ∂μ := by
        have hv := variance_nonneg F μ
        rw [variance_eq_sub (hP.continuous_l2 hm hF)] at hv
        exact sub_nonneg.mp hv
      _ ≤ 2 * 2 ^ k * ∫ x, (radius x i - M) ^ 2 ∂μ :=
        expectation_halfway_le hP h1 hd ha hwa (f := fun r => (r i - M) ^ 2)
          (by fun_prop) (fun _ => sq_nonneg _)
      _ ≤ _ := by
        have hv := variance_radius_le hP hk hd i
        rw [variance_eq_integral hR.aemeasurable] at hv
        exact mul_le_mul_of_nonneg_left hv (by positivity)
  have hs := (sigma_spec hk hP hd).1
  refine (sq_le_sq₀ (abs_nonneg _) (mul_pos (C_pos k) hs).le).mp ?_
  rw [sq_abs, mul_pow, C, Real.sq_sqrt (by positivity)]
  change (M - a i) ^ 2 ≤ _
  linarith only [hsq]

/-- For a product-normalized admissible body with positive equal block sizes,
each mean radius differs from one by at most `C k * sigma P d`. -/
theorem mean_radius_sub_one_le (hP : Admissible P) (h1 : AtOne P)
    (hk : 1 ≤ k) (hd : 0 < d) (i : Fin k) :
    |(∫ x, radius x i ∂μ) - 1| ≤ C k * sigma P d := by
  refine mean_radius_sub_le_of_weight hP h1 hk hd h1.1 ?_ i
  norm_num [RadialLaw.weight]

/-- In the normalized unit cube, moving a single coordinate down by `1/(2d)`
retains at least half the weight for any positive equal block size. -/
private lemma shifted_point (hP : Admissible P) (h1 : AtOne P)
    (hd : 0 < d) (i : Fin k) :
    ∃ a ∈ P, 1 / 2 ≤ w a ∧ a i = 1 - 1 / (2 * (d : ℝ)) := by
  let b : ℝ := 1 - 1 / (2 * (d : ℝ))
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : (0 : ℝ) < 2 * d := by positivity
  have hb : 0 ≤ b := sub_nonneg.mpr ((div_le_one ht).mpr (by linarith))
  have hb' : b ≤ 1 := sub_le_self _ (by positivity)
  refine ⟨Function.update 1 i b, hP.down 1 h1.1 _ ?_ ?_, ?_, Function.update_self ..⟩
  · exact le_update_iff.mpr ⟨hb, fun _ _ => zero_le_one⟩
  · exact update_le_iff.mpr ⟨hb', fun _ _ => le_rfl⟩
  · simp only [RadialLaw.weight, equal, Finset.prod_pow,
      Finset.prod_update_of_mem (Finset.mem_univ i), Pi.one_apply, Finset.prod_const_one,
      mul_one]
    have hle : (↑(d - 1) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
    have hfrac : (↑(d - 1) : ℝ) / (2 * d) ≤ 1 / 2 :=
      (div_le_iff₀ ht).mpr (by linarith)
    refine le_trans ?_ (one_add_mul_sub_le_pow (a := b) (by linarith) (d - 1))
    rw [show b - 1 = -(1 / (2 * (d : ℝ))) by unfold b; ring, mul_neg, mul_one_div]
    linarith

/-- In positive dimension, the scale of a product-normalized admissible body
with positive equal block sizes is at least `c k / d`. -/
theorem c_le_mul_sigma (hP : Admissible P) (h1 : AtOne P)
    (hk : 1 ≤ k) (hd : 0 < d) :
    c k ≤ d * sigma P d := by
  let i : Fin k := ⟨0, hk⟩
  obtain ⟨a, ha, hwa, hai⟩ := shifted_point hP h1 hd i
  have hleft := (abs_le.mp (mean_radius_sub_one_le hP h1 hk hd i)).1
  have hright := (abs_le.mp (mean_radius_sub_le_of_weight hP h1 hk hd ha hwa i)).2
  rw [hai] at hright
  have hdist : 1 / (2 * (d : ℝ)) ≤ 2 * (C k * sigma P d) := by
    linarith only [hleft, hright]
  have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * d)).mp hdist
  exact (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) (C_pos k))).mpr
    (by linarith only [h])

/-- The elementary inputs for a normalized admissible body with `k ≥ 1` blocks
of size `d ≥ 2`, in the form used by `Independent.relativeInputs`. -/
theorem relinput (hP : Admissible P) (h1 : AtOne P) (hk : 1 ≤ k) (hd : 2 ≤ d) :
    c k ≤ d * sigma P d ∧
      ∀ i, |(∫ x, radius x i ∂μ) - 1| ≤ C k * sigma P d :=
  ⟨c_le_mul_sigma hP h1 hk (by omega), mean_radius_sub_one_le hP h1 hk (by omega)⟩

end BlockMax.Leverage
