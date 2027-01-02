import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.OpenPreimageContinuity

/-!
# Checks for Topological Open-Preimage Characterization of Continuity

Hypothesis-sensitivity counterexample and `fail_if_success` smoke test verifying that
openness of the preimage of every open set is necessary in
`continuous_euclidean_iff_isOpen_preimage`.
-/

open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks

/-- Step/indicator map `ℝ^1 → ℝ^1` equal to `0` at `0` and `1` elsewhere. -/
private noncomputable def unitIndicator (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  if x = 0 then 0 else EuclideanSpace.single (0 : Fin 1) 1

/-- Hypothesis-sensitivity counterexample: the preimage of the open ball `B(0; 1/2)` under
`unitIndicator` is `{0}`, which is not open in `ℝ^1`, so `unitIndicator` is not continuous. -/
theorem not_continuous_unitIndicator :
    ¬ IsOpen (unitIndicator ⁻¹' Metric.ball 0 (1 / 2)) ∧ ¬ Continuous unitIndicator := by
  have hnotOpen : ¬ IsOpen (unitIndicator ⁻¹' Metric.ball 0 (1 / 2)) := by
    intro hopen
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ unitIndicator ⁻¹' Metric.ball 0 (1 / 2) := by
      simp [unitIndicator]
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (δ / 2)
    have hx_dist : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) δ := by
      rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single]
      simp [abs_of_pos hδ]
      linarith
    have hx_ne : x ≠ 0 := by
      intro h
      have hcoord : x 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 := congrArg (fun v => v 0) h
      simp [x] at hcoord
      linarith
    have hx_mem : unitIndicator x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) :=
      hball hx_dist
    simp [unitIndicator, hx_ne, Metric.mem_ball, dist_zero_right, PiLp.norm_single] at hx_mem
    norm_num at hx_mem
  refine ⟨hnotOpen, ?_⟩
  intro hf
  exact hnotOpen (continuous_euclidean_iff_isOpen_preimage.mp hf _ Metric.isOpen_ball)

/-- Smoke test: `unitIndicator` is not continuous, so its continuity cannot be proved
by `exact continuous_const`. -/
example : True := by
  fail_if_success
    have _ : Continuous unitIndicator := by
      exact continuous_const
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks
