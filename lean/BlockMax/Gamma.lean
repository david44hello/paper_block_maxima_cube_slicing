-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Rigidity

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Set
namespace BlockMax
variable {k : ℕ} {P : Set (Radii k)} {d : ℕ}

lemma Admissible.continuous_l2 (hP : Admissible P) {m : Fin k → ℕ}
    (hm : ∀ i, 0 < m i) {f : Point m → ℝ} (hf : Continuous f) :
    MemLp f 2 (uniform (body P m)) := by
  let _ := hP.uniform_probability hm
  obtain ⟨C,hC⟩ := (hP.body_compact m).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C ((hP.ae_body m).mono hC)

/-- Covariance of the actual radii is positive definite for positive block sizes,
including when the block constraint is a box. -/
theorem gamma_positive (hP : Admissible P) (hd : 0 < d) : (gamma P d).PosDef := by
  let m := equal k d
  have hm : ∀ i, 0 < m i := fun _ => hd
  let μ := uniform (body P m)
  let _ : IsProbabilityMeasure μ := hP.uniform_probability hm
  let Z := fun (i : Fin k) (x : Point m) => radius x i
  have hl (i : Fin k) : MemLp (Z i) 2 μ :=
    hP.continuous_l2 hm ((continuous_apply i).comp continuous_radius)
  have hps : (gamma P d).PosSemidef := posSemidef_covariance (μ := μ) (Z := Z) hl
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hps.isHermitian fun w hw => ?_
  let f : Point m → ℝ := fun x => w ⬝ᵥ radius x
  have hf : Continuous f :=
    (dotProductBilin ℝ ℝ w).continuous_of_finiteDimensional.comp continuous_radius
  have he : variance f μ = w ⬝ᵥ (gamma P d *ᵥ w) :=
    variance_fun_sum_mul (μ := μ) (Z := Z) hl w
  rw [star_trivial, ← he]
  refine lt_of_le_of_ne' (variance_nonneg _ _) fun hz => ?_
  have ha := ae_eq_integral_of_variance_eq_zero (hP.continuous_l2 hm hf) hz
  have hs : body P m ⊆ {x | f x = ∫ y, f y ∂μ} :=
    hP.support hm (isClosed_eq hf continuous_const) ha
  have hc (r : Radii k) (hr : r ∈ P) : w ⬝ᵥ r = ∫ y, f y ∂μ := by
    have hh := radius_lift hm (hP.nonneg _ hr)
    have hx : (fun p => r p.1) ∈ body P m := by rwa [body,mem_preimage,hh]
    simpa only [mem_ofPred_eq,f,hh] using hs hx
  obtain ⟨a,ha',hpos,_⟩ := Level.exists_pos_prod_max hP.compact hP.interior hP.nonneg
  have hzero := hc 0 (hP.down a ha' 0 le_rfl (hP.nonneg _ ha'))
  rw [dotProduct_zero] at hzero
  apply hw
  ext i
  have hmem : Pi.single i (a i) ∈ P := by
    apply hP.down a ha'
    · intro j
      by_cases hj : j = i
      · subst j; simpa using (hpos i).le
      · simp [hj]
    · intro j
      by_cases hj : j = i
      · subst j; simp
      · simpa [hj] using (hpos j).le
  have ht := (hc _ hmem).trans hzero.symm
  rw [dotProduct_single] at ht
  exact (mul_eq_zero.mp ht).resolve_right (hpos i).ne'

def directions (k : ℕ) := {u : Radii k | (∑ i, u i ^ 2) = 1}

lemma directions_compact (k : ℕ) : IsCompact (directions k) := by
  refine (isCompact_Icc (a := (-1 : Radii k)) (b := 1)).of_isClosed_subset
    (isClosed_eq (by fun_prop : Continuous fun u : Radii k => ∑ i, u i ^ 2) continuous_const) ?_
  intro u hu
  have hsq (i : Fin k) : u i ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)).trans_eq hu
  exact ⟨fun i => by change -1 ≤ u i; nlinarith [hsq i],
    fun i => by change u i ≤ 1; nlinarith [hsq i]⟩

/-- The Rayleigh maximum is attained and strictly positive in positive dimension. -/
theorem sigma_spec (hk : 1 ≤ k) (hP : Admissible P) (hd : 0 < d) :
    0 < sigma P d ∧ ∃ u ∈ directions k, u ⬝ᵥ (gamma P d *ᵥ u) = sigma P d ^ 2 ∧
      ∀ w ∈ directions k, w ⬝ᵥ (gamma P d *ᵥ w) ≤ sigma P d ^ 2 := by
  let f := fun u : Radii k => ∑ i, ∑ j, u i * gamma P d i j * u j
  have hf : Continuous f := by unfold f; fun_prop
  have he (u : Radii k) : u ⬝ᵥ (gamma P d *ᵥ u) = f u := by
    simp [dotProduct, mulVec, f, Finset.mul_sum, mul_assoc]
  have hn : (directions k).Nonempty := by
    refine ⟨Pi.single (⟨0,hk⟩ : Fin k) 1, ?_⟩
    simp [directions, Pi.single_apply]
  obtain ⟨u,hu,hmax⟩ := (directions_compact k).exists_isMaxOn hn hf.continuousOn
  have hne : u ≠ 0 := by intro h; simp [h,directions] at hu
  have hpos : 0 < f u := by
    rw [← he]
    simpa using (gamma_positive hP hd).dotProduct_mulVec_pos hne
  have hs : sigma P d = Real.sqrt (f u) := by
    have hs' : IsGreatest (f '' directions k) (f u) :=
      ⟨⟨u,hu,rfl⟩,by rintro _ ⟨w,hw,rfl⟩; exact hmax hw⟩
    rw [sigma, ← hs'.csSup_eq]
    congr 2
    ext z
    exact exists_congr fun w => and_congr_right fun _ => eq_comm
  rw [hs, Real.sq_sqrt hpos.le]
  exact ⟨Real.sqrt_pos_of_pos hpos,u,hu,he u,fun w hw => (he w).trans_le (hmax hw)⟩

end BlockMax
