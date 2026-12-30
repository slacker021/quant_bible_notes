import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.NaturalLogarithmProperties

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.NaturalLogarithmProperties
# Markdown Proof: [[Proof of the Structural and Analytic Properties of the Natural Logarithm]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `a ≠ 1` premise from the change-of-base denominator guard in Theorem 5
-- and exhibits a concrete positive base where `lnIntegral a = 0`.
/--
Demonstrates that removing the premise `a ≠ 1` admits a strictly positive base
for which the change-of-base denominator `lnIntegral a` vanishes.
-/
lemma change_of_base_sensitivity_counterexample :
    ∃ a : ℝ,
      0 < a ∧
      lnIntegral a = 0 := by
  refine ⟨1, by norm_num, ?_⟩
  exact theorem_1_ln_one_deriv_mono_concave.1

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (x y : ℝ)
    (hx : 0 < x)
    (hy : 0 < y) : True := by
  have _ := And.intro hx hy
  fail_if_success
    (have _ : ¬ (lnIntegral (x * y) = lnIntegral x + lnIntegral y) := by aesop)
  fail_if_success
    (have _ : ¬ (lnIntegral (x * y) = lnIntegral x + lnIntegral y) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.Checks.change_of_base_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms change_of_base_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.Checks
