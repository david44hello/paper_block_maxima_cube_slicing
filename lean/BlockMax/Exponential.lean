-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.Budget
public import BlockMax.Inverse

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace BlockMax.Exponential
variable {k : ℕ}

def count (d : ℕ) : ℕ := 2 ^ (Nat.log 2 d / 4)
def size (d : ℕ) := d / 2
def batches (m : Fin k → ℕ) : ℕ := Finset.univ.sup (fun i => count (m i))

abbrev Slot (m : Fin k → ℕ) := Σ i : Fin k, Fin (batches m) × Fin (size (m i))
abbrev Experiment (m : Fin k → ℕ) := Point m × (Slot m → ℝ)

variable {m : Fin k → ℕ} {P : Set (Radii k)}

/-- A uniform point and an independent array of unit-rate exponential noises. -/
def law (P : Set (Radii k)) (m : Fin k → ℕ) : Measure (Experiment m) :=
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  (uniform (body P m)).prod (Measure.pi fun _ => expMeasure 1)

lemma law_probability (hP : Admissible P) (hm : ∀ i, 0 < m i) :
    IsProbabilityMeasure (law P m) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let _ := hP.uniform_probability hm
  unfold law
  infer_instance

def obs (P : Set (Radii k)) (t : Slot m) (x : Experiment m) : ℝ :=
  x.2 t / (radius x.1 t.1 / meanWidth P m t.1)

/-- Visit all blocks in increasing order in each batch. -/
def before (i : Fin k) (j a : ℕ) (t : Slot m) : Prop :=
  t.2.1.val < j ∨ (t.2.1.val = j ∧ (t.1 < i ∨ (t.1 = i ∧ t.2.2.val < a)))

def prefixValues (P : Set (Radii k)) (i : Fin k) (j a : ℕ)
    (x : Experiment m) (t : Slot m) : ℝ := by
  classical
  exact if before i j a t then obs P t x else 0

@[instance_reducible] def past (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (j a : ℕ) :
    MeasurableSpace (Experiment m) :=
  MeasurableSpace.comap (prefixValues P i j a) inferInstance

lemma past_le (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (j a : ℕ) :
    past P m i j a ≤ (inferInstance : MeasurableSpace (Experiment m)) := by
  apply Measurable.comap_le
  apply Measurable.of_eval
  intro t
  unfold prefixValues
  split
  · exact ((measurable_pi_apply t).comp measurable_snd).div
      ((((continuous_apply t.1).comp continuous_radius).measurable.comp measurable_fst).div_const _)
  · exact measurable_const

def priorSum (P : Set (Radii k)) (i : Fin k) (j a : ℕ) (x : Experiment m) : ℝ :=
  ∑ l : Fin (batches m), ∑ b : Fin (size (m i)), prefixValues P i j a x ⟨i,l,b⟩

def scaled (P : Set (Radii k)) (i : Fin k) (x : Experiment m) : ℝ :=
  permitted P i x.1 / meanWidth P m i

/-- Probability in the truncated rate law that the next exponential exceeds one. -/
def chance (P : Set (Radii k)) (i : Fin k) (j a : ℕ) (x : Experiment m) : ℝ :=
  Inverse.prob (m i) (j * size (m i) + a : ℕ) (priorSum P i j a x) (scaled P i x)

def contribution (P : Set (Radii k)) (m : Fin k → ℕ) (i : Fin k) (j a : ℕ) : ℝ :=
  2 * ∫ x, (Var[chance P i j a; law P m | past P m i j a]) x ∂law P m

/-- Information budget after retaining a single binary event from each selected observation. -/
def Chain (P : Set (Radii k)) (m : Fin k → ℕ) : Prop :=
  (∑ i, ∑ j ∈ Finset.range (count (m i)), ∑ a ∈ Finset.range (size (m i)),
    contribution P m i j a) ≤ dual P m

/-- A local lower bound for each of the observations used by its own block. -/
def Step (P : Set (Radii k)) (m : Fin k → ℕ) (c : ℝ) : Prop :=
  ∀ i, ∀ j < count (m i), ∀ a < size (m i),
    c * v P m i * (1 / ((j : ℝ) + 2)) ≤ contribution P m i j a

end BlockMax.Exponential
