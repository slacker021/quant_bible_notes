import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.PreservationOfZeroAndLinearCombinations

/-!
# Audit File for:
  QuantBible.LinearAnalysis1.Module3.Chapter1.PreservationOfZeroAndLinearCombinations
# Markdown Proof: [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the linearity requirement and exhibits a concrete non-linear map
-- `f : ℝ → ℝ` that fails to preserve the additive identity.
/--
Demonstrates that removing the linearity assumption admits a concrete function
`f : ℝ → ℝ` satisfying `f 0 ≠ 0`.
-/
lemma map_zero_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ),
      f 0 ≠ 0 := by
  refine ⟨fun x => x + 1, ?_⟩
  norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {W : Type*} [AddCommGroup W] [Module F W]
    (T : V →ₗ[F] W)
    (v : V) : True := by
  have _ := (T, v)
  fail_if_success
    (have _ : T 0 ≠ 0 := by aesop)
  fail_if_success
    (have _ : T (-v) ≠ -(T v) := by aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.Checks.map_zero_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms map_zero_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module3.Chapter1.Checks
