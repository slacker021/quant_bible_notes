import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.ModulatedIndicatorContinuity

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.ModulatedIndicatorContinuity
# Markdown Proof: [[Proof of the Single-Point Continuity of Modulated Indicator]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping the premise `a ≠ 0` from
`modulated_indicator_not_continuous_at_nonzero` causes the discontinuity conclusion to fail
at the point `a = 0`, where `modulatedIndicator` is epsilon-delta continuous.
-/
lemma modulated_indicator_discontinuity_sensitivity_counterexample :
    ∃ a : ℝ,
      ¬ ¬ (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : ℝ,
        |x - a| < δ → |modulatedIndicator x - modulatedIndicator a| < ε) := by
  refine ⟨0, ?_⟩
  intro h_not_cont
  exact h_not_cont modulated_indicator_continuous_at_zero

-- Audit 2: Lightweight Poison-Pill Smoke Test
example (a : ℝ) (h_nonzero : a ≠ 0) : True := by
  -- Reference hypotheses to satisfy `linter.unusedVariables` during smoke testing.
  have _ := h_nonzero
  fail_if_success
    (have _ :
      ¬ ¬ (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : ℝ,
        |x - a| < δ → |modulatedIndicator x - modulatedIndicator a| < ε) := by aesop)
  fail_if_success
    (have _ :
      ¬ ¬ (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : ℝ,
        |x - a| < δ → |modulatedIndicator x - modulatedIndicator a| < ε) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks.modulated_indicator_discontinuity_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms modulated_indicator_discontinuity_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks
