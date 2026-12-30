import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.NormAxiomsAndMetricStructureOfTheOperatorNorm

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.NormAxiomsAndMetricStructureOfTheOperatorNorm
# Markdown Proof: [[Proof of Norm Axioms and Metric Structure of the Operator Norm]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that `‖T‖ = 0` is strictly necessary in the definiteness equivalence
-- by exhibiting a nonzero continuous linear map whose operator norm is nonzero.
/--
Exhibits a concrete continuous linear map on `ℝ` showing that dropping the
zero-norm hypothesis allows `T ≠ 0` and `‖T‖ ≠ 0`.
-/
lemma operator_norm_definiteness_sensitivity_counterexample :
    ∃ (T : ℝ →L[ℝ] ℝ), T ≠ 0 ∧ ¬ (‖T‖ = 0) := by
  refine ⟨ContinuousLinearMap.id ℝ ℝ, ?_, ?_⟩
  · intro h_zero
    have h_val : (ContinuousLinearMap.id ℝ ℝ) 1 = 0 :=
      congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) h_zero
    norm_num at h_val
  · intro h_norm
    have h_zero : ContinuousLinearMap.id ℝ ℝ = 0 :=
      (operator_norm_eq_zero_iff (ContinuousLinearMap.id ℝ ℝ)).mp h_norm
    have h_val : (ContinuousLinearMap.id ℝ ℝ) 1 = 0 :=
      congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) h_zero
    norm_num at h_val

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    (S T : V →L[𝕜] W) : True := by
  have _ := (S, T)
  fail_if_success
    (have _ : ¬ (|‖S‖ - ‖T‖| ≤ ‖S - T‖) := by linarith)
  fail_if_success
    (have _ : ¬ (‖S + T‖ ≤ ‖S‖ + ‖T‖) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks.operator_norm_definiteness_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_norm_definiteness_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks
