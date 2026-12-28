-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.SymbolOrder
public import BlockMax.Alphabet
public import BlockMax.Channel

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace BlockMax.MidReference
open Budget Symbols PairLaw
variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ} {R : ℝ}

lemma local_le (P : Set (Radii k)) (t : Coord m) : localData P t ≤ seen t := by
  apply Measurable.comap_le
  have he : Measurable[seen t] (read t) := Measurable.of_comap_le le_rfl
  have h := @Channel.measurable_observe_comp _ (seen t) (m t.1)
    (fun x => (read t x).1 / meanWidth P m t.1) (fun x => (read t x).2)
    (he.fst.div_const _) he.snd
  convert h using 1
  funext x
  unfold symbol read mid
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  congr 1
  ring

/-- The finite-alphabet part of the chain calculation. Here F contains only
observations of other coordinates and D is the next symbol. -/
theorem one_symbol [IsProbabilityMeasure (ref m R)] [IsProbabilityMeasure (base P m)]
    (hc : Conditioning (ref m R) (base P m) (hit P m))
    (hp : ProductLaw (ref m R) block rest) (t : Coord m)
    (hz : ∀ j < scales (m t.1)+1, prob P t j =ᵐ[base P m]
      (base P m)⟦{x | symbol P t x = j} | rest t⟧)
    (hpos : ∃ δ : ℝ, 0 < δ ∧ ∀ j < scales (m t.1)+1, ∀ᵐ x ∂base P m, δ ≤ prob P t j x) :
    info P t ≤ value P m R (past P t) - value P m R (past P t ⊔ localData P t) := by
  let F := past P t
  let D := localData P t
  have hf : F ≤ rest t := past_rest (local_le P) t
  have hd : D ≤ block t := (local_le P t).trans (seen_le t)
  have hswap (f : Trial m → ℝ) (hi : Integrable f (ref m R)) (hfm : Measurable[F ⊔ D] f) :
      (ref m R)[f | rest t] =ᵐ[ref m R] (ref m R)[f | F] := by
    rw [sup_comm] at hfm
    simpa only [bot_sup_eq] using Swap.condExp_swap (block_le t) (rest_le t)
      (hp.indep t) bot_le hd hf le_rfl hi hfm
  have hZ : Measurable[F ⊔ D] (symbol P t) := Measurable.of_comap_le le_sup_right
  have hN : ∀ x, symbol P t x < scales (m t.1)+1 :=
    fun x => Nat.lt_succ_of_le (Channel.symbol_le_scales P t x)
  have h := Alphabet.finite_gain hc (show F ≤ F ⊔ D from le_sup_left) hf
    (sup_le (hf.trans (rest_le t)) (hd.trans (block_le t))) (rest_le t)
    hswap hZ hN hz hpos
  rw [value,value,drop_eq hp t hd, sup_eq_right.mpr hf]
  exact h

end BlockMax.MidReference
