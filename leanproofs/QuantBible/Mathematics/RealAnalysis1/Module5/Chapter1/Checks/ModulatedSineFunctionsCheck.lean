import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.ModulatedSineFunctions

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.ModulatedSineFunctions
# Markdown Proof: [[Proof of the Differentiability Properties of the Modulated Sine Functions]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that continuity alone does not imply differentiability at `0`,
-- and differentiability everywhere does not imply continuity of the derivative at `0`.
/--
Demonstrates that there exists a continuous function on `ℝ` failing to be differentiable
at `0`, witnessing the separation between continuity and differentiability.
-/
lemma continuity_does_not_imply_differentiability :
    ∃ f : ℝ → ℝ, Continuous f ∧ ¬ DifferentiableAt ℝ f 0 :=
  ⟨modulatedSine1, modulatedSine1_continuous_and_not_differentiableAt_zero⟩

/--
Demonstrates that there exists a globally differentiable function on `ℝ` whose derivative
is discontinuous at `0`, witnessing the strict inclusion $C^1(\mathbb{R}) \subsetneq D(\mathbb{R})$.
-/
lemma differentiability_does_not_imply_c1 :
    ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ ¬ ContinuousAt (deriv g) 0 :=
  ⟨modulatedSine2,
    modulatedSine2_differentiable_and_deriv_discontinuous_at_zero.1,
    modulatedSine2_differentiable_and_deriv_discontinuous_at_zero.2.2⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example : True := by
  fail_if_success
    (have _ : ¬ (Continuous modulatedSine1 ∧ ¬ DifferentiableAt ℝ modulatedSine1 0) := by aesop)
  fail_if_success
    (have _ : ¬ (Continuous modulatedSine1 ∧ ¬ DifferentiableAt ℝ modulatedSine1 0) := by linarith)
  fail_if_success
    (have _ : ¬ (Differentiable ℝ modulatedSine2 ∧
        deriv modulatedSine2 0 = 0 ∧
        ¬ ContinuousAt (deriv modulatedSine2) 0) := by aesop)
  fail_if_success
    (have _ : ¬ (Differentiable ℝ modulatedSine2 ∧
        deriv modulatedSine2 0 = 0 ∧
        ¬ ContinuousAt (deriv modulatedSine2) 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks.continuity_does_not_imply_differentiability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuity_does_not_imply_differentiability

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks.differentiability_does_not_imply_c1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiability_does_not_imply_c1

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks
