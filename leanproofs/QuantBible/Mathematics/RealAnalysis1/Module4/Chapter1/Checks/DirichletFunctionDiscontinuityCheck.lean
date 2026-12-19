import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.DirichletFunctionDiscontinuity

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.DirichletFunctionDiscontinuity
# Markdown Proof: [[Proof of the Total Discontinuity of the Dirichlet Function]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks

open Filter Topology

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that replacing `dirichlet` with a constant `{0, 1}`-valued function
-- (dropping the oscillation between dense sets `ℚ` and `ℝ \ ℚ`) yields a function
-- that is continuous everywhere and possesses both one-sided limits.
/--
Demonstrates that boundedness in `{0, 1}` alone does not imply discontinuity or
non-existence of one-sided limits: the constant function `fun _ => (1 : ℝ)` takes
values in `{0, 1}` yet is continuous and admits finite left and right limits at `0`.
-/
lemma constant_indicator_sensitivity_counterexample :
    ∃ f : ℝ → ℝ,
      (∀ x : ℝ, f x = 0 ∨ f x = 1) ∧
      ContinuousAt f (0 : ℝ) ∧
      (∃ L : ℝ, Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L)) ∧
      (∃ L : ℝ, Tendsto f (𝓝[<] (0 : ℝ)) (𝓝 L)) := by
  refine ⟨fun _ => (1 : ℝ), fun _ => Or.inr rfl, continuousAt_const, ?_, ?_⟩
  · exact ⟨1, tendsto_const_nhds⟩
  · exact ⟨1, tendsto_const_nhds⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example (a : ℝ) : True := by
  have _ := a
  fail_if_success
    (have _ : ContinuousAt dirichlet a := by aesop)
  fail_if_success
    (have _ : ContinuousAt dirichlet a := by linarith)
  fail_if_success
    (have _ : ∃ L : ℝ, Tendsto dirichlet (𝓝[>] a) (𝓝 L) := by aesop)
  fail_if_success
    (have _ : ∃ L : ℝ, Tendsto dirichlet (𝓝[<] a) (𝓝 L) := by aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks.constant_indicator_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms constant_indicator_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks
