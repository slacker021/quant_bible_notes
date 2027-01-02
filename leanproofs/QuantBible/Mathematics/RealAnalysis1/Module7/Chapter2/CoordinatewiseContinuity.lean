import Mathlib

/-!
# Coordinatewise Characterization of Continuity in `ℝ^n`

Formalization of the coordinatewise characterization of continuity for mappings
`f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)` on a subset `E ⊆ ℝ^m`.
-/

open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2

/-- **Coordinatewise Characterization of Continuity on a Subset `E ⊆ ℝ^m`.**
A mapping `f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)` is continuous within `E`
at `a` if and only if each coordinate function `x ↦ f x i` is continuous within `E` at `a`. -/
theorem continuousWithinAt_euclidean_iff_coord {m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {a : EuclideanSpace ℝ (Fin m)} :
    ContinuousWithinAt f E a ↔ ∀ i : Fin n, ContinuousWithinAt (fun x => f x i) E a := by
  have h := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).continuous.continuousAt
    (x := f a)
  constructor
  · intro hf i
    have hpi : ContinuousWithinAt (fun x => (WithLp.equiv 2 (Fin n → ℝ)) (f x)) E a :=
      h.comp_continuousWithinAt hf
    exact (continuous_apply i).continuousAt.comp_continuousWithinAt hpi
  · intro hcoord
    have hpi : ContinuousWithinAt (fun x => (fun i : Fin n => f x i)) E a :=
      continuousWithinAt_pi.mpr hcoord
    have hinv := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.continuous.continuousAt
      (x := fun i : Fin n => f a i)
    simpa [Function.comp_def] using hinv.comp_continuousWithinAt hpi

/-- **Coordinatewise Characterization of Continuity at a Point in `ℝ^m`.**
A mapping `f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)` is continuous at `a`
if and only if each coordinate function `x ↦ f x i` is continuous at `a`. -/
theorem continuousAt_euclidean_iff_coord {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {a : EuclideanSpace ℝ (Fin m)} :
    ContinuousAt f a ↔ ∀ i : Fin n, ContinuousAt (fun x => f x i) a := by
  simp only [← continuousWithinAt_univ]
  exact continuousWithinAt_euclidean_iff_coord

/-- Non-vacuity witness for `continuousWithinAt_euclidean_iff_coord` using the identity map
on `ℝ^2` over `Set.univ` at `0`. -/
theorem continuousWithinAt_euclidean_iff_coord_nonvacuity :
    ContinuousWithinAt (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) Set.univ 0 ↔
      ∀ i : Fin 2, ContinuousWithinAt (fun x : EuclideanSpace ℝ (Fin 2) => x i) Set.univ 0 :=
  continuousWithinAt_euclidean_iff_coord

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.continuousWithinAt_euclidean_iff_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms continuousWithinAt_euclidean_iff_coord

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.continuousAt_euclidean_iff_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms continuousAt_euclidean_iff_coord

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2
