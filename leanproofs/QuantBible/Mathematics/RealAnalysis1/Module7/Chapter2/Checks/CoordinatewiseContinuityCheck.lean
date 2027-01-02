import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.CoordinatewiseContinuity

/-!
# Checks for Coordinatewise Characterization of Continuity in `ℝ^n`

Hypothesis-sensitivity counterexample and `fail_if_success` smoke test verifying that
continuity of every coordinate function is necessary in `continuousAt_euclidean_iff_coord`.
-/

open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks

/-- Example map `ℝ^1 → ℝ^2` whose first coordinate is continuous at `0` while its second
coordinate has a jump discontinuity at `0`. -/
private noncomputable def jumpCoord (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i =>
    if i = 0 then x 0 else if x 0 = 0 then 0 else 1

/-- Hypothesis-sensitivity counterexample: `jumpCoord` has a continuous first coordinate at `0`,
but is not continuous at `0` because its second coordinate is discontinuous at `0`. -/
theorem not_continuousAt_jumpCoord :
    ContinuousAt (fun x => jumpCoord x 0) 0 ∧ ¬ ContinuousAt jumpCoord 0 := by
  constructor
  · have h : (fun x : EuclideanSpace ℝ (Fin 1) => jumpCoord x 0) = fun x => x 0 := by
      funext x
      simp [jumpCoord]
    rw [h]
    exact (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).continuousAt
  · intro hf
    have h1 : ContinuousAt (fun x => jumpCoord x 1) 0 :=
      (continuousAt_euclidean_iff_coord.mp hf) 1
    have hval0 : jumpCoord 0 1 = 0 := by
      simp [jumpCoord]
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp h1 (1 / 2) (by norm_num)
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (δ / 2)
    have hx_dist : dist x 0 < δ := by
      rw [dist_zero_right, PiLp.norm_single]
      simp [abs_of_pos hδ]
      linarith
    have hx_ne : x 0 ≠ 0 := by
      simp [x, ne_of_gt hδ]
    have hx_val : jumpCoord x 1 = 1 := by
      simp [jumpCoord, hx_ne]
    have hcontra : dist (jumpCoord x 1) (jumpCoord 0 1) < 1 / 2 := hball hx_dist
    rw [hx_val, hval0, Real.dist_eq] at hcontra
    norm_num at hcontra

/-- Smoke test: `jumpCoord` is not continuous at `0`, so its continuity cannot be proved
by `simp` or `exact`. -/
example : True := by
  fail_if_success
    have _ : ContinuousAt jumpCoord 0 := by
      exact continuous_const.continuousAt
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks
