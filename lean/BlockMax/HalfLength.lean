-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import BlockMax.PairLaw
public import BlockMax.Independent
public import BlockMax.Scalar
public import BlockMax.ConditionalCube

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace BlockMax
open ConditionalCube PairLaw

variable {k : ℕ} {P : Set (Radii k)} {m : Fin k → ℕ}

/-- Through any point of the body, a coordinate line cuts the symmetric interval
of radius given by that block's permitted radius. -/
theorem mem_replace (hP : Admissible P) {x : Point m} (hx : x ∈ body P m)
    (c : Coord m) (u : ℝ) :
    Function.update x c u ∈ body P m ↔ |u| ≤ permitted P c.1 x := by
  rcases c with ⟨i,j⟩
  let v := (splitBlock m i x).1
  let w := Function.update v j u
  have he : Function.update x (⟨i,j⟩ : Coord m) u = assemble i w (rest i x) := by
    funext c
    rcases c with ⟨l,a⟩
    by_cases hl : l = i
    · subst l
      by_cases ha : a = j
      · subst a; simp [w]
      · simp [w,ha,v]
    · have hne : (⟨l,a⟩ : Coord m) ≠ ⟨i,j⟩ := fun h => hl (congrArg Sigma.fst h)
      rw [Function.update_of_ne hne, assemble_other i w _ (c := ⟨l,a⟩) hl]
      rfl
  have hb : 0 ≤ permitted P i x :=
    (radius_nonneg x i).trans (hP.le_width hx i)
  have hv : ‖v‖ ≤ permitted P i x := hP.le_width hx i
  rw [he]
  change w ∈ fiber (body P m) i (rest i x) ↔ |u| ≤ permitted P i x
  rw [fiber_rest_eq_cube hP i hx, mem_cube_iff hb, pi_norm_le_iff_of_nonneg hb]
  constructor
  · intro h
    simpa [w,Real.norm_eq_abs] using h j
  · intro h l
    by_cases hl : l = j
    · subst l; simpa [w,Real.norm_eq_abs] using h
    · simpa [w,hl] using (pi_norm_le_iff_of_nonneg hb).mp hv l

theorem slice_coord (hP : Admissible P) {s t : Point m} (ht : t ∈ slice (body P m) s)
    (c : Coord m) :
    {z : ℝ | Function.update t c z ∈ slice (body P m) s} =
    {z : ℝ | |s c + z| ≤ permitted P c.1 (s + t) ∧
      |s c - z| ≤ permitted P c.1 (s - t)} := by
  ext z
  have ha : s + Function.update t c z = Function.update (s+t) c (s c + z) := by
    ext j; by_cases h : j = c <;> simp [h]
  have hb : s - Function.update t c z = Function.update (s-t) c (s c - z) := by
    ext j; by_cases h : j = c <;> simp [h]
  simp only [mem_ofPred_eq, slice,ha,hb,mem_replace hP ht.1,mem_replace hP ht.2]

lemma convex_slice {ι : Type} {K : Set (ι → ℝ)} (hc : Convex ℝ K) (s : ι → ℝ) :
    Convex ℝ (slice K s) := by
  intro t ht u hu a b ha hb hab
  have h : a • s + b • s = s := by rw [← add_smul,hab,one_smul]
  constructor
  · simpa only [smul_add,add_add_add_comm (a • s) (a • t),h] using hc ht.1 hu.1 ha hb hab
  · simpa only [smul_sub,sub_add_sub_comm,h] using hc ht.2 hu.2 ha hb hab

def logLength (P : Set (Radii k)) (c : Coord m) (p : Pair (Coord m)) : ℝ :=
  Real.log ((Scalar.ℓ (permitted P c.1 p.1) (permitted P c.1 p.2) (mid p c))^2)

lemma logLength_meas (hP : Admissible P) (c : Coord m) :
    Measurable (logLength P c) := by
  have hf : Measurable (fun p : Pair (Coord m) => permitted P c.1 p.1) :=
    (Independent.measurable_permitted hP _).comp measurable_fst
  have hg : Measurable (fun p : Pair (Coord m) => permitted P c.1 p.2) :=
    (Independent.measurable_permitted hP _).comp measurable_snd
  have hu : Measurable (fun p : Pair (Coord m) => mid p c) := (measurable_pi_apply c).comp
    (meas_split.fst)
  unfold logLength Scalar.ℓ Scalar.R Scalar.H
  simp only [posPart_def]
  fun_prop

end BlockMax
