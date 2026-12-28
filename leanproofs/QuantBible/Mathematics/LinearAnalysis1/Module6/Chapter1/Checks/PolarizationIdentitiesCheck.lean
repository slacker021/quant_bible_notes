import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.PolarizationIdentities

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.PolarizationIdentities
# Markdown Proof: [[Proof of the Polarization Identities]]
# Purpose: Automated-solver smoke test for the real and complex polarization identities.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module6.Chapter1.Checks

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- The polarization identities quantify exclusively over canonical typeclasses,
-- so no hypothesis-sensitivity counterexample (Audit 1) is required.
example
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : V) : True := by
  have _ := (u, v)
  fail_if_success
    (have _ : ¬ (inner ℝ u v = (1 / 4 : ℝ) * (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2)) := by aesop)
  fail_if_success
    (have _ : ¬ (inner ℝ u v = (1 / 4 : ℝ) * (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2)) := by linarith)
  trivial

example
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (u v : V) : True := by
  have _ := (u, v)
  fail_if_success
    (have _ :
      ¬ (inner ℂ v u =
        (1 / 4 : ℂ) *
          ((‖u + v‖ : ℂ) ^ 2 - (‖u - v‖ : ℂ) ^ 2 +
            Complex.I * (‖u + Complex.I • v‖ : ℂ) ^ 2 -
            Complex.I * (‖u - Complex.I • v‖ : ℂ) ^ 2)) := by aesop)
  trivial

end QuantBible.LinearAnalysis1.Module6.Chapter1.Checks
