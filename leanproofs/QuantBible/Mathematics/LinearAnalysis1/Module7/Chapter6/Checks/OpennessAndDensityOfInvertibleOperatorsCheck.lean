import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.OpennessAndDensityOfInvertibleOperators

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.OpennessAndDensityOfInvertibleOperators
# Markdown Proof: [[Proof of Openness and Density of Invertible Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks

open ContinuousLinearMap

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Weakening `‖I - T‖ < 1` to `‖I - T‖ ≤ 1` admits `T = 0`, which is not invertible.
/--
Demonstrates that weakening the strict bound `‖I - T‖ < 1` to `‖I - T‖ ≤ 1`
in `invertible_of_norm_id_sub_lt_one` admits a non-invertible operator on
`EuclideanSpace ℝ (Fin 2)`.
-/
lemma openness_and_density_sensitivity_counterexample :
    ∃ T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - T‖ ≤ 1 ∧ ¬ IsUnit T := by
  refine ⟨0, ?_, ?_⟩
  · rw [sub_zero, ContinuousLinearMap.norm_id]
  · intro h_unit
    have h_zero_ne_one : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ 1 := by
      intro h
      have h_app := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
        f (EuclideanSpace.single 0 (1 : ℝ))) h
      have h_norm := congrArg norm h_app
      simp at h_norm
    exact h_zero_ne_one (by simpa using h_unit.ne_zero) |> fun _ => False.elim (by
      exact (not_isUnit_zero (M₀ := EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) h_unit)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →L[𝕜] V)
    (h_dist : ‖ContinuousLinearMap.id 𝕜 V - T‖ < 1) : True := by
  have _ := h_dist
  fail_if_success
    (have _ : ¬ IsUnit T := by aesop)
  fail_if_success
    (have _ : ¬ IsUnit T := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks.openness_and_density_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms openness_and_density_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks
