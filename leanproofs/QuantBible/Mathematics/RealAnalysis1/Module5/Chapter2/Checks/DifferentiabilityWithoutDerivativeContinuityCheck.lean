import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.DifferentiabilityWithoutDerivativeContinuity

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.DifferentiabilityWithoutDerivativeContinuity
# Markdown Proof: [[Proof of Differentiability Without Derivative Continuity]]
# Purpose: Kernel-checked non-vacuity check and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks

-- Audit 1: Kernel-Checked Non-Degeneracy Check
-- Note: The primary theorem is unconditional (no hypotheses to drop for a counterexample).
-- We confirm that `diffWithoutDerivContFn` is genuinely differentiable at 0 with value 0,
-- while a simpler quadratic `x ↦ x^2` does have a continuous derivative at 0 (showing the
-- discontinuity is specific to the oscillation, not automatic for differentiable functions).
/--
Demonstrates that differentiability at `0` does not by itself force discontinuity of the
derivative, confirming the separation between `Differentiable` and `ContinuousAt (deriv ·) 0`.
-/
lemma diff_without_deriv_cont_separation_witness :
    (Differentiable ℝ (fun x : ℝ => x ^ 2) ∧ ContinuousAt (deriv (fun x : ℝ => x ^ 2)) 0) ∧
    (Differentiable ℝ diffWithoutDerivContFn ∧ ¬ ContinuousAt (deriv diffWithoutDerivContFn) 0) := by
  constructor
  · constructor
    · exact differentiable_pow 2
    · have hderiv : deriv (fun x : ℝ => x ^ 2) = fun x : ℝ => 2 * x := by
        ext x
        simpa using (hasDerivAt_pow 2 x).deriv
      rw [hderiv]
      exact (continuousAt_const.mul continuousAt_id)
  · exact ⟨differentiability_without_derivative_continuity.1,
           differentiability_without_derivative_continuity.2.2⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example : True := by
  fail_if_success
    (have _ :
        ¬ (Differentiable ℝ diffWithoutDerivContFn ∧
           deriv diffWithoutDerivContFn 0 = 0 ∧
           ¬ ContinuousAt (deriv diffWithoutDerivContFn) 0) := by aesop)
  fail_if_success
    (have _ :
        ¬ (Differentiable ℝ diffWithoutDerivContFn ∧
           deriv diffWithoutDerivContFn 0 = 0 ∧
           ¬ ContinuousAt (deriv diffWithoutDerivContFn) 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Audit Lemma
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks.diff_without_deriv_cont_separation_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diff_without_deriv_cont_separation_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks
