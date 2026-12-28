-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.SymbolStep
public import BlockMax.MidCalibration
public import BlockMax.MidBoxLaw

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace BlockMax.MidReference
open Budget PairLaw Symbols

variable {k : ℕ} {m : Fin k → ℕ} {P : Set (Radii k)} {R : ℝ}

theorem exists_allowed (hP : Admissible P) : ∃ R : ℝ, 0 < R ∧ allowed P R := by
  obtain ⟨C,hC⟩ := hP.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨max 1 C,lt_max_of_lt_left zero_lt_one,?_⟩
  intro r hr i
  exact (le_abs_self (r i)).trans ((norm_le_pi_norm r i).trans
    ((hC _ hr).trans (le_max_right _ _)))

/-- Difference of the initial and full potentials. The reference radius cancels
between the joint midpoint entropy and the sum of conditional scalar entropies. -/
theorem difference
    (hfull : H (ref m R) (base P m) (hit P m) ⊥ -
      H (ref m R) (base P m) (hit P m) (complete m) =
      midEntropy (body P m) - Fintype.card (Coord m) * Real.log (2 * R))
    (hloc : ∀ t : Coord m, H (ref m R) (base P m) (hit P m) (complete m ⊔ rest t) -
      H (ref m R) (base P m) (hit P m) (rest t) =
      Real.log (2 * R) - avgEntropy P m t.1) :
    value P m R ⊥ - value P m R (complete m) = surplus P m := by
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun t _ => hloc t)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at hsum
  have he : (∑ t : Coord m, avgEntropy P m t.1) =
      ∑ i, (m i : ℝ) * avgEntropy P m i := by
    rw [Fintype.sum_sigma]
    simp
  rw [he] at hsum
  simp only [value,potential,bot_sup_eq,surplus]
  linarith only [hsum,hfull]

theorem symbol_chain (hP : Admissible P) (hm : ∀ i, 0 < m i)
    (hR : 0 < R) (hr : allowed P R)
    (hrest : ∀ t : Coord m, (ref m R)⟦hit P m | rest t⟧ =ᵐ[base P m] fun x =>
      permitted P t.1 x.1.1 * permitted P t.1 x.1.2 / (2 * R^2))
    (hseen : ∀ t : Coord m, (ref m R)⟦hit P m | rest t ⊔ seen t⟧ =ᵐ[base P m] fun x =>
      Scalar.ℓ (permitted P t.1 x.1.1) (permitted P t.1 x.1.2) (mid x.1 t) / R)
    (hz : ∀ t : Coord m, ∀ j < scales (m t.1)+1, prob P t j =ᵐ[base P m]
      (base P m)⟦{x | symbol P t x = j} | rest t⟧)
    (hpos : ∀ t : Coord m, ∃ δ : ℝ, 0 < δ ∧ ∀ j < scales (m t.1)+1,
      ∀ᵐ x ∂base P m, δ ≤ prob P t j x) : Symbols.Chain P m := by
  let _ := MidBoxLaw.ref_probability m hR
  let _ := Channel.base_probability hP hm
  have hp := product_law (m := m) (MidBoxLaw.indep_block_rest hR)
  obtain ⟨hc,hmass⟩ := MidBoxLaw.ref_restrict_hit hP hm hR hr
  have he := full_log hP hm hR hc hmass (MidBoxLaw.cond_hit_complete hP hm hR hr)
  have ht := telescoping hc hp (local_le P)
    (fun t => one_symbol hc hp t (hz t) (hpos t))
  exact ht.trans_eq (difference he fun t => local_log hP hm hR hc t (hrest t) (hseen t))

end BlockMax.MidReference
