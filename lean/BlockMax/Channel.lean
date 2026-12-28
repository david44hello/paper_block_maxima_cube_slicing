-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Symbols

/-! # The finite symbol channel of Section 5

The positive symbols occupy consecutive half-open intervals of the unit interval.
The remaining closed interval gives symbol zero, also when there are no scales.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace BlockMax.Channel
open Symbols

/-! ## Bump and moments -/

/-- The cubic bump is continuous on the whole line. -/
theorem bump_continuous : Continuous bump := by
  unfold bump
  fun_prop

/-- The bump is nonnegative at every input. -/
theorem bump_nonneg (x : ℝ) : 0 ≤ bump x :=
  pow_nonneg (le_max_left _ _) _

/-- The bump is bounded by one at every input. -/
theorem bump_le_one (x : ℝ) : bump x ≤ 1 := by
  apply pow_le_one₀ (le_max_left _ _)
  exact max_le zero_le_one (by nlinarith [sq_nonneg (x - 3 / 2)])

/-- The bump is positive exactly in the interior of [1,2]. -/
theorem bump_pos_iff {x : ℝ} : 0 < bump x ↔ x ∈ Ioo (1 : ℝ) 2 := by
  constructor
  · intro h
    have hp : 0 < (x - 1) * (2 - x) := by
      by_contra! hn
      simp [bump, max_eq_left hn] at h
    rcases mul_pos_iff.mp hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨sub_pos.mp h₁, sub_pos.mp h₂⟩
    · linarith
  · intro h
    exact pow_pos (lt_max_of_lt_right (mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2))) _

/-- The nonzero set is the open interval from one to two. -/
theorem bump_support : Function.support bump = Ioo (1 : ℝ) 2 := by
  ext x
  exact (ne_iff_lt_or_gt.trans (or_iff_right (not_lt.mpr (bump_nonneg x)))).trans bump_pos_iff

/-- The closed support of the bump is exactly the unit-length interval [1,2]. -/
theorem bump_tsupport : tsupport bump = Icc (1 : ℝ) 2 := by
  rw [tsupport, bump_support, closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)]

/-- Outside [1,2] the bump vanishes, as required for the ramp integral. -/
theorem bump_eq_zero (x : ℝ) (hx : x ∉ Icc (1 : ℝ) 2) : bump x = 0 := by
  by_contra h
  have hs : x ∈ Function.support bump := h
  rw [bump_support] at hs
  exact hx (Ioo_subset_Icc_self hs)

/-- The bump has compact support. -/
theorem bump_hasCompactSupport : HasCompactSupport bump := by
  change IsCompact (tsupport bump)
  rw [bump_tsupport]
  exact isCompact_Icc

/-- Lebesgue integrability of the bump. -/
theorem bump_integrable : Integrable bump :=
  bump_continuous.integrable_of_hasCompactSupport bump_hasCompactSupport

/-- Lebesgue integrability of the first moment. -/
theorem mul_bump_integrable : Integrable (fun t => t * bump t) := by
  apply (continuous_id.mul bump_continuous).integrable_of_hasCompactSupport
  exact bump_hasCompactSupport.mul_left

/-- The integral B is positive, witnessed by the midpoint of the support. -/
theorem integral_bump_pos : 0 < ∫ t, bump t :=
  bump_continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    bump_hasCompactSupport bump_nonneg
    (bump_pos_iff.mpr (show (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 by constructor <;> norm_num)).ne'

/-- The integral B is bounded by the length of the support. -/
theorem integral_bump_le_one : (∫ t, bump t) ≤ 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero bump_eq_zero]
  calc
    _ ≤ ∫ _t : ℝ in Icc (1 : ℝ) 2, (1 : ℝ) :=
      integral_mono bump_integrable.integrableOn (integrable_const _) bump_le_one
    _ = 1 := by norm_num [setIntegral_const, Real.volume_real_Icc]

/-- The first moment A lies between B and twice B. -/
theorem integral_mul_bump_mem :
    (∫ t, t * bump t) ∈ Icc (∫ t, bump t) (2 * ∫ t, bump t) := by
  constructor
  · refine integral_mono bump_integrable mul_bump_integrable fun t => ?_
    by_cases ht : t ∈ Icc (1 : ℝ) 2
    · exact le_mul_of_one_le_left (bump_nonneg t) ht.1
    · simp [bump_eq_zero t ht]
  · rw [← integral_const_mul]
    refine integral_mono mul_bump_integrable (bump_integrable.const_mul 2) fun t => ?_
    by_cases ht : t ∈ Icc (1 : ℝ) 2
    · exact mul_le_mul_of_nonneg_right ht.2 (bump_nonneg t)
    · simp [bump_eq_zero t ht]

/-! ## Dyadic separation -/

/-- Every mesh size is positive, including the auxiliary mesh at zero. -/
theorem mesh_pos (j : ℕ) : 0 < mesh j := by
  unfold mesh
  positivity

/-- Successive mesh sizes halve. -/
theorem two_mul_mesh_succ (j : ℕ) : 2 * mesh (j + 1) = mesh j := by
  unfold mesh
  rw [show j + 1 + 3 = j + 3 + 1 by omega, pow_succ]
  field_simp

/-- Mesh sizes decrease with the scale index. -/
theorem mesh_antitone : Antitone mesh := by
  apply antitone_nat_of_succ_le
  intro j
  linarith [mesh_pos j, two_mul_mesh_succ j]

/-- For positive indices the largest mesh size is 1/16. -/
theorem mesh_le_one_div_sixteen {j : ℕ} (hj : 0 < j) : mesh j ≤ 1 / 16 := by
  apply (mesh_antitone (show 1 ≤ j from hj)).trans
  norm_num [mesh]

/-- Nonzero rescaled bumps require distance to one in the indicated open band. -/
theorem scaled_bump_mem {j : ℕ} {x : ℝ} (h : bump ((1 - x) / mesh j) ≠ 0) :
    1 - x ∈ Ioo (mesh j) (2 * mesh j) := by
  have ht := bump_pos_iff.mp ((bump_nonneg _).lt_of_ne h.symm)
  exact ⟨by simpa only [one_mul] using (lt_div_iff₀ (mesh_pos j)).mp ht.1,
    (div_lt_iff₀ (mesh_pos j)).mp ht.2⟩

/-- Distinct scales cannot both contribute a nonzero bump at a common input. -/
theorem scaled_bump_unique {i j : ℕ} {x : ℝ}
    (hi : bump ((1 - x) / mesh i) ≠ 0) (hj : bump ((1 - x) / mesh j) ≠ 0) :
    i = j := by
  have sep {a b : ℕ} (hab : a < b) : 2 * mesh b ≤ mesh a := by
    have hm := mesh_antitone (show a + 1 ≤ b from hab)
    linarith [two_mul_mesh_succ a]
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((sep h).not_gt ((scaled_bump_mem hi).1.trans (scaled_bump_mem hj).2))
  · exact h
  · exact False.elim ((sep h).not_gt ((scaled_bump_mem hj).1.trans (scaled_bump_mem hi).2))

/-- Disjoint nonzero sets bound the sum of the bump contributions by one. -/
theorem sum_scaled_bump_le_one (n : ℕ) (x : ℝ) :
    (∑ l ∈ Finset.range n, bump ((1 - x) / mesh (l + 1))) ≤ 1 := by
  by_cases h : ∃ i ∈ Finset.range n, bump ((1 - x) / mesh (i + 1)) ≠ 0
  · obtain ⟨i, hi, hne⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi]
    · exact bump_le_one _
    · intro j _ hji
      by_contra hj
      exact hji (Nat.succ.inj (scaled_bump_unique hj hne))
  · push Not at h
    rw [Finset.sum_eq_zero h]
    exact zero_le_one

/-- Each squared mesh is bounded by the drop in mesh, giving a telescoping sum. -/
theorem sum_mesh_sq_le_one (n : ℕ) :
    (∑ l ∈ Finset.range n, mesh (l + 1) ^ 2) ≤ 1 := by
  have aux : (∑ l ∈ Finset.range n, mesh (l + 1) ^ 2) + mesh n ≤ mesh 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h := mesh_le_one_div_sixteen (Nat.succ_pos n)
      have hs : mesh (n + 1) ^ 2 ≤ mesh (n + 1) := by
        rw [sq]
        exact mul_le_of_le_one_right (mesh_pos _).le (by linarith)
      linarith [two_mul_mesh_succ n]
  have h₀ : mesh 0 ≤ 1 := by norm_num [mesh]
  linarith [mesh_pos n]

/-! ## Probabilities and cumulative masses -/

/-- The square of the mesh supplies an input-independent probability floor. -/
theorem positiveMass_lower (j : ℕ) (x : ℝ) : mesh j ^ 2 / 4 ≤ positiveMass j x :=
  div_le_div_of_nonneg_right (le_add_of_nonneg_right (bump_nonneg _)) (by norm_num)

/-- Each positive-symbol interval has strictly positive length. -/
theorem positiveMass_pos (j : ℕ) (x : ℝ) : 0 < positiveMass j x :=
  (div_pos (pow_pos (mesh_pos j) 2) (by norm_num : (0 : ℝ) < 4)).trans_le
    (positiveMass_lower j x)

/-- The first sampling interval starts at zero. -/
theorem cumulative_zero (x : ℝ) : cumulative x 0 = 0 := by
  simp [cumulative]

/-- The next endpoint adds exactly one mass. -/
theorem cumulative_succ (x : ℝ) (j : ℕ) :
    cumulative x (j + 1) = cumulative x j + positiveMass (j + 1) x :=
  Finset.sum_range_succ _ j

/-- Sampling endpoints are strictly increasing for every scalar input. -/
theorem cumulative_strictMono (x : ℝ) : StrictMono (cumulative x) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [cumulative_succ]
  exact lt_add_of_pos_right _ (positiveMass_pos _ _)

/-- All endpoints are nonnegative. -/
theorem cumulative_nonneg (x : ℝ) (j : ℕ) : 0 ≤ cumulative x j := by
  simpa only [cumulative_zero] using (cumulative_strictMono x).monotone (Nat.zero_le j)

/-- The positive symbols together occupy at most half of the unit interval. -/
theorem cumulative_le_half (x : ℝ) (n : ℕ) : cumulative x n ≤ 1 / 2 := by
  unfold cumulative positiveMass
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith [sum_mesh_sq_le_one n, sum_scaled_bump_le_one n x]

/-- The zero mass is the residual after the last sampling endpoint. -/
theorem symbolMass_zero (d : ℕ) (x : ℝ) :
    symbolMass d 0 x = 1 - cumulative x (scales d) := by
  simp [symbolMass, cumulative]

/-- The zero symbol has probability at least one half for every dimension. -/
theorem symbolMass_zero_ge_half (d : ℕ) (x : ℝ) : 1 / 2 ≤ symbolMass d 0 x := by
  rw [symbolMass_zero]
  linarith [cumulative_le_half x (scales d)]

/-- On the positive part of the alphabet, the mass is the prescribed bump mixture. -/
theorem symbolMass_succ {d j : ℕ} (hj : j < scales d) (x : ℝ) :
    symbolMass d (j + 1) x = positiveMass (j + 1) x := by
  simp [symbolMass, Nat.succ_le_of_lt hj]

/-- Indices outside the alphabet have zero probability. -/
theorem symbolMass_of_lt {d j : ℕ} (hj : scales d < j) (x : ℝ) :
    symbolMass d j x = 0 := by
  simp [symbolMass, ((Nat.zero_le _).trans_lt hj).ne', hj.not_ge]

/-- If there are no positive scales, as for dimensions zero and one, all mass is at zero. -/
theorem symbolMass_of_scales_zero {d : ℕ} (hd : scales d = 0) (j : ℕ) (x : ℝ) :
    symbolMass d j x = if j = 0 then 1 else 0 := by
  cases j <;> simp [symbolMass, hd]

/-- The mesh floor holds throughout the alphabet, including index zero. -/
theorem symbolMass_lower {d j : ℕ} (hj : j ≤ scales d) (x : ℝ) :
    mesh j ^ 2 / 4 ≤ symbolMass d j x := by
  cases j with
  | zero => exact le_trans (by norm_num [mesh]) (symbolMass_zero_ge_half d x)
  | succ j =>
    rw [symbolMass_succ hj]
    exact positiveMass_lower _ _

/-- A common strictly positive floor for all symbols of a fixed dimension. -/
theorem symbolMass_uniform_lower {d j : ℕ} (hj : j ≤ scales d) (x : ℝ) :
    0 < mesh (scales d) ^ 2 / 4 ∧ mesh (scales d) ^ 2 / 4 ≤ symbolMass d j x := by
  have hm := mesh_pos (scales d)
  refine ⟨by positivity, le_trans ?_ (symbolMass_lower hj x)⟩
  gcongr
  exact mesh_antitone hj

/-- Every in-range symbol has positive mass, also for an alphabet of size one. -/
theorem symbolMass_pos {d j : ℕ} (hj : j ≤ scales d) (x : ℝ) : 0 < symbolMass d j x :=
  (symbolMass_uniform_lower hj x).1.trans_le (symbolMass_uniform_lower hj x).2

/-- All masses are nonnegative, with no restriction on the index. -/
theorem symbolMass_nonneg (d j : ℕ) (x : ℝ) : 0 ≤ symbolMass d j x := by
  rcases le_or_gt j (scales d) with hj | hj
  · exact (symbolMass_pos hj x).le
  · exact (symbolMass_of_lt hj x).ge

/-- Normalization includes symbol zero and allows an empty list of positive scales. -/
theorem sum_symbolMass (d : ℕ) (x : ℝ) :
    (∑ j ∈ Finset.range (scales d + 1), symbolMass d j x) = 1 := by
  rw [Finset.sum_range_succ', symbolMass_zero]
  have hs : (∑ j ∈ Finset.range (scales d), symbolMass d (j + 1) x) =
      cumulative x (scales d) :=
    Finset.sum_congr rfl fun _ hj => symbolMass_succ (Finset.mem_range.mp hj) x
  rw [hs, add_sub_cancel]

/-- Every symbol probability is at most one. -/
theorem symbolMass_le_one (d j : ℕ) (x : ℝ) : symbolMass d j x ≤ 1 := by
  rcases le_or_gt j (scales d) with hj | hj
  · rw [← sum_symbolMass d x]
    exact Finset.single_le_sum (fun i _ => symbolMass_nonneg d i x)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  · rw [symbolMass_of_lt hj x]
    exact zero_le_one

/-! ## Pointwise inverse sampling -/

private lemma interval_unique {x t : ℝ} {i j : ℕ}
    (hi : t ∈ Ico (cumulative x i) (cumulative x (i + 1)))
    (hj : t ∈ Ico (cumulative x j) (cumulative x (j + 1))) : i = j := by
  have hm := (cumulative_strictMono x).monotone
  exact le_antisymm
    (le_of_not_gt fun h => hj.2.not_ge ((hm (Nat.succ_le_of_lt h)).trans hi.1))
    (le_of_not_gt fun h => hi.2.not_ge ((hm (Nat.succ_le_of_lt h)).trans hj.1))

private lemma exists_interval {x t : ℝ} {n : ℕ} (ht : t ∈ Ico 0 (cumulative x n)) :
    ∃ j < n, t ∈ Ico (cumulative x j) (cumulative x (j + 1)) := by
  induction n with
  | zero => simp [cumulative_zero] at ht
  | succ n ih =>
    rcases lt_or_ge t (cumulative x n) with h | h
    · obtain ⟨j, hj, hmem⟩ := ih ⟨ht.1, h⟩
      exact ⟨j, Nat.lt_succ_of_lt hj, hmem⟩
    · exact ⟨n, Nat.lt_succ_self _, h, ht.2⟩

/-- In a half-open sampling interval precisely one summand of the observer is nonzero. -/
theorem observe_of_mem {d j : ℕ} {x t : ℝ} (hj : j < scales d)
    (ht : t ∈ Ico (cumulative x j) (cumulative x (j + 1))) :
    observe d x t = j + 1 := by
  classical
  unfold observe
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj), ite_eq_left ht]
  intro i _ hij
  exact ite_eq_right (fun hi => hij (interval_unique hi ht))

/-- Zero is returned precisely outside the union of positive-symbol intervals. -/
theorem observe_eq_zero_iff (d : ℕ) (x t : ℝ) :
    observe d x t = 0 ↔ t ∉ Ico 0 (cumulative x (scales d)) := by
  constructor
  · intro h ht
    obtain ⟨j, hj, hjt⟩ := exists_interval ht
    exact Nat.succ_ne_zero j ((observe_of_mem hj hjt).symm.trans h)
  · intro ht
    unfold observe
    refine Finset.sum_eq_zero fun j hj => ite_eq_right ?_
    intro h
    apply ht
    have hle := (cumulative_strictMono x).monotone (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    exact ⟨(cumulative_nonneg x j).trans h.1, h.2.trans_le hle⟩

/-- Exact positive-symbol event for any input and any real auxiliary value. -/
theorem observe_eq_succ_iff (d j : ℕ) (x t : ℝ) :
    observe d x t = j + 1 ↔
      j < scales d ∧ t ∈ Ico (cumulative x j) (cumulative x (j + 1)) := by
  constructor
  · intro h
    have ht : t ∈ Ico 0 (cumulative x (scales d)) := by
      by_contra hn
      exact Nat.succ_ne_zero j (h.symm.trans ((observe_eq_zero_iff d x t).mpr hn))
    obtain ⟨i, hi, hit⟩ := exists_interval ht
    have hij : i = j := Nat.succ.inj ((observe_of_mem hi hit).symm.trans h)
    exact hij ▸ And.intro hi hit
  · rintro ⟨hj, ht⟩
    exact observe_of_mem hj ht

/-- Even an auxiliary value outside [0,1] gives an in-range symbol. -/
theorem observe_le_scales (d : ℕ) (x t : ℝ) : observe d x t ≤ scales d := by
  cases h : observe d x t with
  | zero => exact Nat.zero_le _
  | succ j => exact Nat.succ_le_of_lt ((observe_eq_succ_iff d j x t).mp h).1

/-- The observation always belongs to the finite range used in the entropy sum. -/
theorem observe_mem_range (d : ℕ) (x t : ℝ) :
    observe d x t ∈ Finset.range (scales d + 1) :=
  Finset.mem_range.mpr (Nat.lt_succ_of_le (observe_le_scales d x t))

/-- Dimensions with no positive scales give the deterministic zero observation. -/
theorem observe_of_scales_zero {d : ℕ} (hd : scales d = 0) (x t : ℝ) :
    observe d x t = 0 :=
  Nat.eq_zero_of_le_zero ((observe_le_scales d x t).trans hd.le)

/-- The unit-interval fiber of zero includes both the last endpoint and one. -/
theorem observe_zero_inter_Icc (d : ℕ) (x : ℝ) :
    {t | observe d x t = 0} ∩ Icc 0 1 = Icc (cumulative x (scales d)) 1 := by
  ext t
  change (observe d x t = 0 ∧ t ∈ Icc 0 1) ↔ _
  rw [observe_eq_zero_iff]
  constructor
  · rintro ⟨hn, hlo, hhi⟩
    exact ⟨le_of_not_gt fun h => hn ⟨hlo, h⟩, hhi⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨fun h => hlo.not_gt h.2, (cumulative_nonneg _ _).trans hlo, hhi⟩

/-- For an in-range positive index, restriction to [0,1] preserves its whole interval. -/
theorem observe_succ_inter_Icc {d j : ℕ} (hj : j < scales d) (x : ℝ) :
    {t | observe d x t = j + 1} ∩ Icc 0 1 =
      Ico (cumulative x j) (cumulative x (j + 1)) := by
  ext t
  change (observe d x t = j + 1 ∧ t ∈ Icc 0 1) ↔ _
  rw [observe_eq_succ_iff]
  refine ⟨fun h => h.1.2, fun h => ⟨⟨hj, h⟩, (cumulative_nonneg x j).trans h.1, ?_⟩⟩
  exact h.2.le.trans ((cumulative_le_half _ _).trans (by norm_num))

/-- Uniform inverse sampling for every dimension, scalar input and natural index. -/
theorem measure_observe_eq (d j : ℕ) (x : ℝ) :
    (volume.restrict (Icc (0 : ℝ) 1)) {t | observe d x t = j} =
      ENNReal.ofReal (symbolMass d j x) := by
  rw [Measure.restrict_apply' measurableSet_Icc]
  cases j with
  | zero => rw [observe_zero_inter_Icc, Real.volume_Icc, symbolMass_zero]
  | succ j =>
    by_cases hj : j < scales d
    · rw [observe_succ_inter_Icc hj, Real.volume_Ico, cumulative_succ, add_sub_cancel_left,
        symbolMass_succ hj]
    · have hempty : {t | observe d x t = j + 1} = ∅ := by
        ext t
        simp [observe_eq_succ_iff, hj]
      rw [hempty, empty_inter, measure_empty,
        symbolMass_of_lt (Nat.lt_succ_of_le (le_of_not_gt hj)), ENNReal.ofReal_zero]

/-- Real-valued sampling identity, including zero and out-of-range symbols. -/
theorem measureReal_observe_eq (d j : ℕ) (x : ℝ) :
    (volume.restrict (Icc (0 : ℝ) 1)).real {t | observe d x t = j} = symbolMass d j x := by
  rw [measureReal_def, measure_observe_eq, ENNReal.toReal_ofReal (symbolMass_nonneg d j x)]

/-! ## Measurability and integration -/

/-- The input dependence of each positive mass is continuous. -/
theorem continuous_positiveMass (j : ℕ) : Continuous (positiveMass j) := by
  unfold positiveMass
  exact (continuous_const.add
    (bump_continuous.comp ((continuous_const.sub continuous_id).div_const _))).div_const _

/-- Each endpoint depends continuously on the scalar input. -/
theorem continuous_cumulative (j : ℕ) : Continuous (fun x => cumulative x j) :=
  continuous_finsetSum _ fun _ _ => continuous_positiveMass _

/-- All masses, including the residual mass, depend continuously on the input. -/
theorem continuous_symbolMass (d j : ℕ) : Continuous (symbolMass d j) := by
  cases j with
  | zero =>
    rw [show symbolMass d 0 = fun x => 1 - cumulative x (scales d) from funext (symbolMass_zero d)]
    exact continuous_const.sub (continuous_cumulative _)
  | succ j =>
    rcases lt_or_ge j (scales d) with hj | hj
    · rw [show symbolMass d (j + 1) = positiveMass (j + 1) from funext (symbolMass_succ hj)]
      exact continuous_positiveMass _
    · rw [show symbolMass d (j + 1) = fun _ => 0 from
        funext (symbolMass_of_lt (Nat.lt_succ_of_le hj))]
      exact continuous_const

/-- Sampling from measurable input and noise on any measurable space is measurable. -/
theorem measurable_observe_comp {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) {x t : Ω → ℝ}
    (hx : Measurable x) (ht : Measurable t) :
    Measurable (fun ω => observe d (x ω) (t ω)) := by
  classical
  unfold observe
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_le ((continuous_cumulative j).measurable.comp hx) ht).inter
    (measurableSet_lt ht ((continuous_cumulative (j + 1)).measurable.comp hx))

/-- Joint measurability in the scalar input and the noise. -/
theorem measurable_observe (d : ℕ) :
    Measurable (fun z : ℝ × ℝ => observe d z.1 z.2) :=
  measurable_observe_comp d measurable_fst measurable_snd

/-- Measurability with the scalar input held fixed. -/
theorem measurable_observe_right (d : ℕ) (x : ℝ) : Measurable (observe d x) :=
  measurable_observe_comp d measurable_const measurable_id

/-- The indicator form of inverse sampling for integration over the auxiliary uniform. -/
theorem integral_indicator_observe (d j : ℕ) (x : ℝ) :
    (∫ t in Icc (0 : ℝ) 1, {u | observe d x u = j}.indicator (1 : ℝ → ℝ) t) =
      symbolMass d j x := by
  have hs : MeasurableSet {t | observe d x t = j} :=
    measurableSet_eq.preimage (measurable_observe_right d x)
  rw [integral_indicator_one hs, measureReal_observe_eq]

/-- Under uniform sampling, any real test of the observation has the finite-sum mean. -/
theorem integral_observe (d : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    (∫ t in Icc (0 : ℝ) 1, f (observe d x t)) =
      ∑ j ∈ Finset.range (scales d + 1), symbolMass d j x * f j := by
  let g (j : ℕ) := {t | observe d x t = j}.indicator (fun _ : ℝ => f j)
  have hs (j : ℕ) : MeasurableSet {t | observe d x t = j} :=
    measurableSet_eq.preimage (measurable_observe_right d x)
  have hsum (t : ℝ) : f (observe d x t) = ∑ j ∈ Finset.range (scales d + 1), g j t := by
    rw [Finset.sum_eq_single_of_mem _ (observe_mem_range d x t)]
    · have ht : t ∈ {u | observe d x u = observe d x t} := rfl
      exact (Set.indicator_of_mem ht (fun _ => f (observe d x t))).symm
    · intro j _ hj
      have ht : t ∉ {u | observe d x u = j} := Ne.symm hj
      exact Set.indicator_of_notMem ht (fun _ => f j)
  have hi (j : ℕ) : IntegrableOn (g j) (Icc (0 : ℝ) 1) :=
    (integrable_const _).indicator (hs j)
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold g
  rw [integral_indicator_const _ (hs j), measureReal_observe_eq, smul_eq_mul]

/-! ## The experiment on a pair of body samples and a cube of uniforms -/

variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)}

/-- For any coordinate the midpoint observation is measurable on the trial space. -/
theorem measurable_symbol (P : Set (Radii k)) (t : Coord m) : Measurable (symbol P t) := by
  unfold symbol
  apply measurable_observe_comp
  · exact (((measurable_pi_apply t).comp (measurable_fst.comp measurable_fst)).add
      ((measurable_pi_apply t).comp (measurable_snd.comp measurable_fst))).div_const _
  · exact (measurable_pi_apply t).comp measurable_snd

/-- All coordinate observations belong to their prescribed finite alphabets. -/
theorem symbol_le_scales (P : Set (Radii k)) (t : Coord m) (x : Trial m) :
    symbol P t x ≤ scales (m t.1) :=
  observe_le_scales _ _ _

/-- Keeping preceding symbols and replacing all others by zero is measurable. -/
theorem measurable_history (P : Set (Radii k)) (t : Coord m) : Measurable (history P t) := by
  classical
  refine Measurable.of_eval fun s => ?_
  by_cases h : precedes s t
  · simpa only [history, ite_eq_left h] using measurable_symbol P s
  · simp only [history, ite_eq_right h]
    exact measurable_const

/-- The past sigma algebra is a subalgebra of the trial sigma algebra. -/
theorem past_le (P : Set (Radii k)) (t : Coord m) :
    past P t ≤ (inferInstance : MeasurableSpace (Trial m)) :=
  (measurable_history P t).comap_le

/-- Unit cube volume is one for any family of block sizes. -/
theorem cube_probability (m : Fin k → ℕ) :
    IsProbabilityMeasure (volume.restrict (Icc (0 : Point m) 1)) := by
  constructor
  simp [Measure.restrict_apply, Real.volume_Icc_pi]

/-- Admissibility and positive block sizes make the base trial law a probability law. -/
theorem base_probability (hP : Admissible P) (hm : ∀ i, 0 < m i) :
    IsProbabilityMeasure (base P m) := by
  have hbody := hP.uniform_probability hm
  have hcube := cube_probability m
  unfold base
  infer_instance

/-- The auxiliary cube carries independent copies of the uniform law on [0,1]. -/
theorem cube_eq_pi (m : Fin k → ℕ) :
    volume.restrict (Icc (0 : Point m) 1) =
      Measure.pi (fun _ : Coord m => volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [volume_pi, ← pi_univ_Icc, Measure.restrict_pi_pi]
  rfl

/-- With both body samples fixed, the probability of any finite symbol pattern
is the product of the individual channel masses. -/
theorem measureReal_symbol_finset (P : Set (Radii k)) (z : Point m × Point m)
    (s : Finset (Coord m)) (j : Coord m → ℕ) :
    (volume.restrict (Icc (0 : Point m) 1)).real
        {u | ∀ t ∈ s, symbol P t (z, u) = j t} =
      ∏ t ∈ s, symbolMass (m t.1) (j t) ((z.1 t + z.2 t) / (2 * meanWidth P m t.1)) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply, Real.volume_Icc]⟩
  let x (t : Coord m) := (z.1 t + z.2 t) / (2 * meanWidth P m t.1)
  let events (t : Coord m) := {u | observe (m t.1) (x t) u = j t}
  have he : {u | ∀ t ∈ s, symbol P t (z, u) = j t} = (s : Set (Coord m)).pi events := rfl
  rw [measureReal_def, cube_eq_pi, he, Measure.pi_pi_finset, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun t _ => measureReal_observe_eq (m t.1) (j t) (x t)

/-- With the two samples fixed, a single trial coordinate has the scalar channel law. -/
theorem measureReal_symbol (P : Set (Radii k)) (z : Point m × Point m)
    (t : Coord m) (j : ℕ) :
    (volume.restrict (Icc (0 : Point m) 1)).real {u | symbol P t (z, u) = j} =
      symbolMass (m t.1) j ((z.1 t + z.2 t) / (2 * meanWidth P m t.1)) := by
  simpa using measureReal_symbol_finset P z {t} (fun _ => j)

end BlockMax.Channel
