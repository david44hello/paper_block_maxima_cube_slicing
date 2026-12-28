-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import BlockMax.Gain
public import BlockMax.Symbols

@[expose] public section
noncomputable section
namespace BlockMax.Alphabet

open MeasureTheory ProbabilityTheory Filter Set
open BlockMax.Budget

variable {Ω : Type} {F U V D mΩ : MeasurableSpace Ω} {Q P : Measure Ω}
  [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {A : Set Ω}
  {Z : Ω → ℕ} {N : ℕ} {δ : ℝ}

/-- Indicator of observing the symbol `j`. -/
private def hit (Z : Ω → ℕ) (j : ℕ) : Ω → ℝ :=
  {x | Z x = j}.indicator (fun _ => 1)

/-- The indicators select the realized symbol when `hN` bounds its value. -/
private lemma sum_hit (hN : ∀ x, Z x < N) (x : Ω) (w : ℕ → ℝ) :
    (∑ j ∈ Finset.range N, w j * hit Z j x) = w (Z x) := by
  rw [Finset.sum_eq_single_of_mem (Z x) (Finset.mem_range.mpr (hN x))]
  · simp [hit]
  · intro j _ hj
    simp [hit, Ne.symm hj]

/-- A bounded, normalized version of the symbol probabilities given `D`. -/
private structure Forecast (P : Measure Ω) (D : MeasurableSpace Ω)
    (Z : Ω → ℕ) (N : ℕ) (δ : ℝ) (p : ℕ → Ω → ℝ) : Prop where
  meas : ∀ j ∈ Finset.range N, Measurable[D] (p j)
  bounds : ∀ j ∈ Finset.range N, ∀ x, p j x ∈ Icc δ 1
  eq : ∀ j ∈ Finset.range N, p j =ᵐ[P] P[hit Z j | D]
  total : ∀ x, (∑ j ∈ Finset.range N, p j x) = 1

/-- Given `hlow`, clip the conditional probabilities and replace exceptional
vectors by one fixed valid vector. The partition identity uses `hN`. -/
private lemma exists_forecast (hD : D ≤ mΩ) (hZ : Measurable Z) (hN : ∀ x, Z x < N)
    (hδ : δ ≤ 1) (hlow : ∀ j ∈ Finset.range N, ∀ᵐ x ∂P, δ ≤ P[hit Z j | D] x) :
    ∃ p, Forecast P D Z N δ p := by
  classical
  let u := fun j x => max δ (z P {y | Z y = j} D x)
  have hm (j : ℕ) : Measurable[D] (u j) :=
    measurable_const.max (z_meas _ _ _)
  have hb (j : ℕ) (x : Ω) : u j x ∈ Icc δ 1 :=
    ⟨le_max_left _ _, max_le hδ (z_range _ _ _ _).2⟩
  have he (j : ℕ) (hj : j ∈ Finset.range N) : u j =ᵐ[P] P[hit Z j | D] := by
    have hz : z P {y | Z y = j} D =ᵐ[P] P[hit Z j | D] :=
      z_eq (hZ (measurableSet_singleton j)) hD
    filter_upwards [hz, hlow j hj] with x hx hx'
    exact (congrArg (max δ) hx).trans (max_eq_right hx')
  have hi (j : ℕ) (_ : j ∈ Finset.range N) : Integrable (hit Z j) P :=
    (integrable_const _).indicator (hZ (measurableSet_singleton j))
  have hsum : (∑ j ∈ Finset.range N, hit Z j) = fun _ => (1 : ℝ) := by
    ext x
    simpa only [Finset.sum_apply, one_mul] using sum_hit hN x (fun _ => 1)
  have hc := condExp_finsetSum hi D
  rw [hsum, condExp_const hD] at hc
  let s := {x | (∑ j ∈ Finset.range N, u j x) = 1}
  have hs : MeasurableSet[D] s :=
    measurableSet_eq_fun ((Finset.range N).measurable_fun_sum (f := u) (fun j _ => hm j))
      measurable_const
  have hs' : ∀ᵐ x ∂P, x ∈ s := by
    have hall : ∀ᵐ x ∂P, ∀ j ∈ Finset.range N, u j x = P[hit Z j | D] x :=
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => he j hj
    filter_upwards [hall, hc] with x hx hx'
    rw [Finset.sum_apply] at hx'
    exact (Finset.sum_congr rfl hx).trans hx'.symm
  obtain ⟨x₀, hx₀⟩ := hs'.exists
  refine ⟨fun j => s.piecewise (u j) (fun _ => u j x₀), ?_⟩
  constructor
  · exact fun j _ => Measurable.piecewise hs (hm j) measurable_const
  · intro j _ x
    by_cases hx : x ∈ s
    · simpa only [piecewise_eq_of_mem _ _ _ hx] using hb j x
    · simpa only [piecewise_eq_of_notMem _ _ _ hx] using hb j x₀
  · intro j hj
    refine EventuallyEq.trans ?_ (he j hj)
    filter_upwards [hs'] with x hx
    exact piecewise_eq_of_mem _ _ _ hx
  · intro x
    by_cases hx : x ∈ s
    · simp only [piecewise_eq_of_mem _ _ _ hx]
      exact hx
    · simp only [piecewise_eq_of_notMem _ _ _ hx]
      exact hx₀

variable {p q : ℕ → Ω → ℝ}

/-- Contribution of symbol `j` to the log score of the observation. -/
private def score (Z : Ω → ℕ) (p : ℕ → Ω → ℝ) (j : ℕ) (x : Ω) : ℝ :=
  Real.log (p j x) * hit Z j x

/-- For a forecast `hp` bounded below by `hδ`, conditioning the log score
of symbol `j` on `D` gives its contribution to negative entropy. -/
private lemma Forecast.score_eq (hp : Forecast P D Z N δ p)
    (hD : D ≤ mΩ) (hZ : Measurable Z) (hδ : 0 < δ) (j : ℕ) (hj : j ∈ Finset.range N) :
    Integrable (score Z p j) P ∧ Integrable (fun x => Symbols.xlog (p j x)) P ∧
    (∫ x, score Z p j x ∂P) = ∫ x, Symbols.xlog (p j x) ∂P := by
  have hi : Integrable (hit Z j) P :=
    (integrable_const _).indicator (hZ (measurableSet_singleton j))
  have hm : Measurable[D] (fun x => Real.log (p j x)) := (hp.meas j hj).log
  have hs : Integrable (score Z p j) P := by
    refine hi.bdd_mul (c := -Real.log δ) (hm.mono hD le_rfl).aestronglyMeasurable ?_
    refine ae_of_all _ fun x => ?_
    obtain ⟨hl, hu⟩ := hp.bounds j hj x
    rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (hδ.le.trans hl) hu)]
    exact neg_le_neg (Real.log_le_log hδ hl)
  have hc : P[score Z p j | D] =ᵐ[P] fun x => Symbols.xlog (p j x) := by
    refine (condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable hs hi).trans ?_
    filter_upwards [hp.eq j hj] with x hx
    rw [Pi.mul_apply, ← hx, Symbols.xlog, mul_comm]
  exact ⟨hs, integrable_condExp.congr hc,
    (integral_condExp hD (f := score Z p j)).symm.trans (integral_congr_ae hc)⟩

/-- Stake on the ticket for symbol `j` with price `q j`. -/
private def stake (p q : ℕ → Ω → ℝ) (j : ℕ) (x : Ω) : ℝ :=
  p j x / q j x

/-- The likelihood ratio evaluated at the observed symbol. -/
private def ratio (Z : Ω → ℕ) (p q : ℕ → Ω → ℝ) (x : Ω) : ℝ :=
  stake p q (Z x) x

/-- Under `hp` and `hq`, the expected log ratio is the sum of the
differences of the symbol contributions at `V` and `F`. -/
private lemma integral_log_ratio (hp : Forecast P V Z N δ p) (hq : Forecast P F Z N δ q)
    (hV : V ≤ mΩ) (hF : F ≤ mΩ) (hZ : Measurable Z) (hN : ∀ x, Z x < N)
    (hδ : 0 < δ) :
    Integrable (fun x => Real.log (ratio Z p q x)) P ∧
    (∫ x, Real.log (ratio Z p q x) ∂P) =
      ∑ j ∈ Finset.range N, ∫ x, Symbols.xlog (p j x) - Symbols.xlog (q j x) ∂P := by
  let d := fun j x => score Z p j x - score Z q j x
  have hi (j : ℕ) (hj : j ∈ Finset.range N) : Integrable (d j) P :=
    (hp.score_eq hV hZ hδ j hj).1.sub (hq.score_eq hF hZ hδ j hj).1
  have he : (fun x => Real.log (ratio Z p q x)) =
      fun x => ∑ j ∈ Finset.range N, d j x := by
    funext x
    have hx := Finset.mem_range.mpr (hN x)
    have hpx := hδ.trans_le (hp.bounds _ hx x).1
    have hqx := hδ.trans_le (hq.bounds _ hx x).1
    simp only [d, score, ratio, stake, Finset.sum_sub_distrib, Real.log_div hpx.ne' hqx.ne']
    rw [sum_hit hN x (fun j => Real.log (p j x)), sum_hit hN x (fun j => Real.log (q j x))]
  rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hpi, hpx, hpe⟩ := hp.score_eq hV hZ hδ j hj
  obtain ⟨hqi, hqx, hqe⟩ := hq.score_eq hF hZ hδ j hj
  unfold d
  rw [integral_sub hpi hqi, integral_sub hpx hqx, hpe, hqe]

omit [IsProbabilityMeasure P] in
/-- Each stake is visible at `V` by `hFV` and uniformly bounded by `hδ`. -/
private lemma stake_spec (hp : Forecast P V Z N δ p) (hq : Forecast P F Z N δ q)
    (hFV : F ≤ V) (hδ : 0 < δ) (j : ℕ) (hj : j ∈ Finset.range N) :
    Measurable[V] (stake p q j) ∧ ∀ x, 0 < stake p q j x ∧ stake p q j x ≤ 1 / δ := by
  refine ⟨(hp.meas j hj).div ((hq.meas j hj).mono hFV le_rfl), fun x => ?_⟩
  obtain ⟨hl, hu⟩ := hp.bounds j hj x
  have hq' := (hq.bounds j hj x).1
  exact ⟨div_pos (hδ.trans_le hl) (hδ.trans_le hq'), div_le_div₀ zero_le_one hu hδ hq'⟩

omit [IsProbabilityMeasure P] in
/-- The observed ratio is positive and bounded even on `P`-null sets.
The observation `hZ` and the stakes are jointly measurable at `U ⊔ V`. -/
private lemma ratio_spec (hp : Forecast P V Z N δ p) (hq : Forecast P F Z N δ q)
    (hFV : F ≤ V) (hU : U ≤ mΩ) (hV : V ≤ mΩ) (hZ : Measurable[U] Z)
    (hN : ∀ x, Z x < N) (hδ : 0 < δ) :
    Measurable[U ⊔ V] (ratio Z p q) ∧ (∀ x, 0 < ratio Z p q x) ∧
      Integrable (ratio Z p q) Q := by
  have hs := stake_spec hp hq hFV hδ
  have hb (x : Ω) : 0 < ratio Z p q x ∧ ratio Z p q x ≤ 1 / δ :=
    (hs _ (Finset.mem_range.mpr (hN x))).2 x
  have hm : Measurable[U ⊔ V] (ratio Z p q) := by
    have he : ratio Z p q = fun x => ∑ j ∈ Finset.range N, stake p q j x * hit Z j x :=
      funext fun x => (sum_hit hN x (fun j => stake p q j x)).symm
    rw [he]
    refine Finset.measurable_fun_sum _ (f := fun j x => stake p q j x * hit Z j x) ?_
    intro j hj
    have hi : Measurable[U] (hit Z j) :=
      measurable_const.indicator (hZ (measurableSet_singleton j))
    exact ((hs j hj).1.mono le_sup_right le_rfl).mul (hi.mono le_sup_left le_rfl)
  refine ⟨hm, fun x => (hb x).1, Integrable.of_bound
    (hm.mono (sup_le hU hV) le_rfl).aestronglyMeasurable (1 / δ) ?_⟩
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (hb x).1.le]
    exact (hb x).2

omit [IsProbabilityMeasure P] in
/-- Normalization of `hp` makes the sum of the stake prices equal to one. -/
private lemma ratio_eq (hp : Forecast P V Z N δ p) (hq : Forecast P F Z N δ q)
    (hN : ∀ x, Z x < N) (hδ : 0 < δ) (x : Ω) :
    ratio Z p q x =
      1 + ∑ j ∈ Finset.range N, stake p q j x * (hit Z j x - q j x) := by
  have he : (∑ j ∈ Finset.range N, stake p q j x * q j x) = 1 := by
    refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) (hp.total x)
    exact div_mul_cancel₀ _ (hδ.trans_le (hq.bounds j hj x).1).ne'
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [sum_hit hN x (fun j => stake p q j x), he, add_sub_cancel, ratio]

/-- Under `h` and `hswap`, each centered ticket contributes zero on a
`V`-event `hs`. Their sum yields the conditional normalization of the ratio. -/
private lemma setIntegral_ratio (h : Conditioning Q P A)
    (hFU : F ≤ U) (hFV : F ≤ V) (hU : U ≤ mΩ) (hV : V ≤ mΩ)
    (hswap : ∀ f : Ω → ℝ, Integrable f Q → Measurable[U] f → Q[f | V] =ᵐ[Q] Q[f | F])
    (hp : Forecast P V Z N δ p) (hq : Forecast P F Z N δ q)
    (hZ : Measurable[U] Z) (hN : ∀ x, Z x < N) (hδ : 0 < δ)
    (s : Set Ω) (hs : MeasurableSet[V] s) :
    (∫ x in s, z Q A U x * ratio Z p q x ∂Q) = ∫ x in s, z Q A F x ∂Q := by
  have hF := hFV.trans hV
  have hz := z_int Q A hU
  have hbase : (∫ x in s, z Q A U x ∂Q) = ∫ x in s, z Q A F x ∂Q := by
    have hc : Q[z Q A U | V] =ᵐ[Q] z Q A F := by
      refine (hswap _ hz (z_meas Q A U)).trans ?_
      refine (condExp_congr_ae (z_eq h.measurable hU)).trans ?_
      exact (condExp_condExp_of_le hFU hU).trans (z_eq h.measurable hF).symm
    rw [← setIntegral_condExp hV hz hs]
    exact integral_congr_ae (ae_restrict_of_ae hc)
  let g := fun j x => z Q A U x * (stake p q j x * (hit Z j x - q j x))
  have hE (j : ℕ) : MeasurableSet[U] {x | Z x = j} := hZ (measurableSet_singleton j)
  have hqr (j : ℕ) (hj : j ∈ Finset.range N) (x : Ω) : q j x ∈ Icc (0 : ℝ) 1 :=
    ⟨hδ.le.trans (hq.bounds j hj x).1, (hq.bounds j hj x).2⟩
  have ha := stake_spec hp hq hFV hδ
  have hab (j : ℕ) (hj : j ∈ Finset.range N) (x : Ω) : |stake p q j x| ≤ 1 / δ := by
    obtain ⟨hl, hu⟩ := (ha j hj).2 x
    rwa [abs_of_pos hl]
  have hi (j : ℕ) (hj : j ∈ Finset.range N) : Integrable (g j) (Q.restrict s) := by
    have hb : Integrable (hit Z j) Q := (integrable_const _).indicator (hU _ (hE j))
    have hqi : Integrable (q j) Q := by
      refine Integrable.of_bound ((hq.meas j hj).mono hF le_rfl).aestronglyMeasurable 1 ?_
      exact ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (hqr j hj x).1]
        exact (hqr j hj x).2
    have hd := (hb.sub hqi).bdd_mul (((ha j hj).1.mono hV le_rfl).aestronglyMeasurable)
      (c := 1 / δ) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hab j hj x)
    refine (hd.bdd_mul ((z_meas Q A U).mono hU le_rfl).aestronglyMeasurable
      (c := 1) ?_).integrableOn
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (z_range _ _ _ _).1]
      exact (z_range _ _ _ _).2
  have hg (j : ℕ) (hj : j ∈ Finset.range N) : (∫ x in s, g j x ∂Q) = 0 := by
    have ht := Ticket.setIntegral_ticket h hFU hFV hU hV hswap (hE j)
      (q j) (stake p q j) (hq.meas j hj) (hqr j hj) (hq.eq j hj)
      (ha j hj).1 ⟨1 / δ, hab j hj⟩ hs
    simp only [mul_add, mul_one] at ht
    change (∫ x in s, z Q A U x + g j x ∂Q) = _ at ht
    rw [integral_add hz.integrableOn (hi j hj), hbase, add_eq_left] at ht
    exact ht
  have he (x : Ω) : z Q A U x * ratio Z p q x =
      z Q A U x + ∑ j ∈ Finset.range N, g j x := by
    rw [ratio_eq hp hq hN hδ, mul_add, mul_one, Finset.mul_sum]
  simp_rw [he]
  rw [integral_add hz.integrableOn (integrable_finsetSum _ hi), integral_finsetSum _ hi,
    Finset.sum_eq_zero hg, add_zero, hbase]

/-- Finite-alphabet entropy budget. Under conditioning `h` and the reference
projection identity `hswap`, the symbol `Z` observed at `U` (`hZ`, `hN`) has
information gain from `F` to `V` bounded by the mixed difference of `H`.
The conditional probability identity `hp` and uniform positive lower bound
`hpos` are required only almost everywhere under `P`. -/
theorem finite_gain (h : Conditioning Q P A)
    (hFU : F ≤ U) (hFV : F ≤ V) (hU : U ≤ mΩ) (hV : V ≤ mΩ)
    (hswap : ∀ f : Ω → ℝ, Integrable f Q → Measurable[U] f → Q[f | V] =ᵐ[Q] Q[f | F])
    (hZ : Measurable[U] Z) (hN : ∀ x, Z x < N)
    (hp : ∀ j < N, p j =ᵐ[P] P⟦{x | Z x = j} | V⟧)
    (hpos : ∃ δ : ℝ, 0 < δ ∧ ∀ j < N, ∀ᵐ x ∂P, δ ≤ p j x) :
    (∑ j ∈ Finset.range N, ∫ x, Symbols.xlog (p j x) - Symbols.xlog (P[p j | F] x) ∂P) ≤
      H Q P A (U ⊔ V) + H Q P A F - H Q P A U - H Q P A V := by
  obtain ⟨ε, hε, hlow⟩ := hpos
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hF := hFV.trans hV
  have hZm := hZ.mono hU le_rfl
  have hpV (j : ℕ) (hj : j ∈ Finset.range N) : p j =ᵐ[P] P[hit Z j | V] :=
    hp j (Finset.mem_range.mp hj)
  have hpF (j : ℕ) (hj : j ∈ Finset.range N) : P[p j | F] =ᵐ[P] P[hit Z j | F] :=
    (condExp_congr_ae (hpV j hj)).trans (condExp_condExp_of_le hFV hV)
  have hl (j : ℕ) (hj : j ∈ Finset.range N) : ∀ᵐ x ∂P, δ ≤ p j x :=
    (hlow j (Finset.mem_range.mp hj)).mono fun _ hx => (min_le_left ε 1).trans hx
  obtain ⟨pV, hV'⟩ := exists_forecast (P := P) hV hZm hN (min_le_right ε 1) (by
    intro j hj
    filter_upwards [hl j hj, hpV j hj] with x hx he
    exact hx.trans_eq he)
  obtain ⟨pF, hF'⟩ := exists_forecast (P := P) hF hZm hN (min_le_right ε 1) (by
    intro j hj
    have hi : Integrable (p j) P := integrable_condExp.congr (hpV j hj).symm
    have hm := condExp_mono (m := F) (integrable_const δ) hi (hl j hj)
    rw [condExp_const hF] at hm
    filter_upwards [hm, hpF j hj] with x hx he
    exact hx.trans_eq he)
  obtain ⟨hr, hrpos, hri⟩ := ratio_spec (Q := Q) hV' hF' hFV hU hV hZ hN hδ
  obtain ⟨hli, he⟩ := integral_log_ratio hV' hF' hV hF hZm hN hδ
  refine le_of_eq_of_le ?_ (h.test hFU hFV hU hV hr hrpos hri hli
    (setIntegral_ratio h hFU hFV hU hV hswap hV' hF' hZ hN hδ))
  rw [he]
  refine Finset.sum_congr rfl fun j hj => integral_congr_ae ?_
  filter_upwards [(hpV j hj).trans (hV'.eq j hj).symm,
    (hpF j hj).trans (hF'.eq j hj).symm] with x hx hy
  rw [hx, hy]

end BlockMax.Alphabet
