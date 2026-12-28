-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Reduction
public import BlockMax.Common
public import BlockMax.Leverage
public import BlockMax.Extra
public import BlockMax.Midpoint
public import BlockMax.Polytope

@[expose] public section
noncomputable section
open Filter
/-! Intermediate implications used to organize the proofs. The comparison
targets are proved in the modules listed in the claim map. -/
namespace BlockMax

/-- Costs of scalar covariance pivots in the midpoint experiment. -/
def PivotEstimate : Prop :=
  ∃ N : ℕ, ∀ k, 1 ≤ k → ∀ P : Set (Radii k), Admissible P →
    ∀ m : Fin k → ℕ, (∀ i, N ≤ m i) → Symbols.Pivots P m

/-- Entropy chain inequality for the interleaved finite-alphabet observations. -/
def SymbolBudget : Prop :=
  ∃ N : ℕ, ∀ k, 1 ≤ k → ∀ P : Set (Radii k), Admissible P →
    ∀ m : Fin k → ℕ, (∀ i, N ≤ m i) → Symbols.Chain P m

/-- The conditional gain for every coordinate in its prescribed order. -/
def SymbolGain : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ k, 1 ≤ k → ∀ P : Set (Radii k), Admissible P →
    ∀ m : Fin k → ℕ, (∀ i, N ≤ m i) → Symbols.Step P m c

/-- Relative tail estimate for one width, on the scale of the largest radial deviation. -/
def RelativeTail : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ A₀ C a : ℝ, 0 ≤ C ∧ 0 < a ∧ ∀ᶠ d : ℕ in atTop,
    ∀ P : Set (Radii k), Admissible P → AtOne P → OneBlockTails P d A₀ C a

def FixedEstimates : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∀ P : Set (Radii k), Admissible P → AtOne P → MidpointEstimates P d C

def BoundedSignal : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ R : ℝ, 0 < R → ∃ a B : ℝ, 0 < a ∧ ∀ᶠ d : ℕ in atTop,
    ∀ P : Set (Radii k), Admissible P → AtOne P → signal P d ≤ R → SmallGain P d a B

def FaceSpectrum : Prop :=
  ∀ k, 1 ≤ k → ∀ P : Set (Radii k), Admissible P → AtOne P → Polytope P → FaceScales P

def FaceVolume : Prop :=
  ∀ k, 1 ≤ k → ∀ P : Set (Radii k), Admissible P → AtOne P → Polytope P →
    ∃ a b : ℝ, 0 < a ∧ ∀ᶠ d : ℕ in atTop, a ≤ volumeRatio P d ∧ volumeRatio P d ≤ b

/-- Theorem 2.1, conditional on the weighted tail bound, the application of the variance
inequality to the observations, and the exponential information budget. -/
theorem direct (ht : TailEstimate) (hf : FilteredVariance) (hb : ExponentialBudget) :
    DirectClaim := direct_reduction ht hf hb

/-- Lemma 3.1, conditional on the one-block relative tail estimate. -/
theorem relative (ht : RelativeTail) : RelativeClaim := by
  apply relative_of_tails
  intro k hk
  obtain ⟨A₀,C,a,hC,ha,ht'⟩ := ht k hk
  refine ⟨Leverage.C k,A₀,C,a,Leverage.c k,hC,ha,Leverage.c_pos k,?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ),ht'] with d hd he
  intro P hP h1
  obtain ⟨hs,hr⟩ := Leverage.relinput hP h1 hk hd
  exact ⟨hs,hr,he P hP h1⟩

/-- Theorem 4.1, conditional on the fixed-block entropy, normalization, pivot
and bounded-signal estimates. -/
theorem midpoint (he : FixedEstimates) (hl : BoundedSignal) :
    MidpointClaim := midpoint_of_estimates he hl

/-- Corollary 4.2 from the midpoint comparison and the face volume and spectrum estimates. -/
theorem polytope (he : FixedEstimates) (hl : BoundedSignal)
    (hs : FaceSpectrum) (hv : FaceVolume) : PolytopeClaim := by
  apply polytope_of_scales (midpoint he hl)
  intro k hk P hP h1 hpoly
  obtain ⟨a,b,ha,hvol⟩ := hv k hk P hP h1 hpoly
  obtain ⟨C,hC,hest⟩ := he k hk
  refine ⟨hs k hk P hP h1 hpoly,a,b,C,ha,hC,?_⟩
  filter_upwards [hvol,hest,eventually_gt_atTop (0:ℕ)] with d hV hE hd
  obtain ⟨_,hn,_⟩ := hE P hP h1
  exact ⟨hV.1,hV.2,hn,ConditionalCube.covFormula hP (m := equal k d) (fun _ => hd)⟩

/-- Theorem 5.1, conditional on the weighted tail, the pivot bound, the symbol chain
and the gain per coordinate. Both equalities on boxes are unconditional. -/
theorem extra (ht : TailEstimate) (hp : PivotEstimate) (hb : SymbolBudget)
    (hg : SymbolGain) : ExtraClaim := by
  obtain ⟨C,N,hlog⟩ := log_of_weighted ht
  obtain ⟨N₁,h₁⟩ := hp
  obtain ⟨N₂,h₂⟩ := hb
  obtain ⟨c,hc,N₃,h₃⟩ := hg
  apply Symbols.extra_of_estimates (C := C) hc (max N (max N₁ (max N₂ N₃)))
  intro k hk P hP m hm
  exact ⟨h₁ k hk P hP m (fun i => by have := hm i; omega),
    hlog k hk P hP m (fun i => by have := hm i; omega),
    h₂ k hk P hP m (fun i => by have := hm i; omega),
    h₃ k hk P hP m (fun i => by have := hm i; omega)⟩

end BlockMax
