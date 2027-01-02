import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.LocalPropertiesContinuous

/-!
# Checks for Local Properties of Continuous Mappings in `ℝ^m`

Hypothesis-sensitivity counterexample and `fail_if_success` smoke test verifying that a
discontinuous function has nonzero local oscillation at the point of discontinuity.
-/

open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks

/-- Jump function `ℝ^1 → ℝ^1` equal to `0` at `0` and `1` elsewhere. -/
private noncomputable def jumpFn (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  if x 0 = 0 then 0 else EuclideanSpace.single (0 : Fin 1) 1

/-- Hypothesis-sensitivity counterexample: `jumpFn` is discontinuous at `0`, and by Part 1
its local oscillation at `0` is nonzero. -/
theorem jumpFn_localOscillationAt_ne_zero :
    localOscillationAt jumpFn Set.univ 0 ≠ 0 := by
  intro hosc
  have hc : ContinuousWithinAt jumpFn Set.univ 0 :=
    (continuousWithinAt_iff_oscillationAt_eq_zero (Set.mem_univ 0)).mpr hosc
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hc (1 / 2) (by norm_num)
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (δ / 2)
  have hx_dist : dist x 0 < δ := by
    rw [dist_zero_right, PiLp.norm_single]
    simp [abs_of_pos hδ]
    linarith
  have hx_ne : x 0 ≠ 0 := by
    simp [x, ne_of_gt hδ]
  have h0 : jumpFn 0 = 0 := by simp [jumpFn]
  have hx : jumpFn x = EuclideanSpace.single (0 : Fin 1) 1 := by simp [jumpFn, hx_ne]
  have hcontra : dist (jumpFn x) (jumpFn 0) < 1 / 2 := hball (Set.mem_univ x) hx_dist
  rw [hx, h0, dist_zero_right, PiLp.norm_single] at hcontra
  norm_num at hcontra

/-- Smoke test: `jumpFn` cannot be proved continuous at `0`. -/
example : True := by
  fail_if_success
    have _ : localOscillationAt jumpFn Set.univ 0 = 0 := by
      exact (continuousWithinAt_iff_oscillationAt_eq_zero (Set.mem_univ 0)).mp
        continuous_const.continuousWithinAt
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks
