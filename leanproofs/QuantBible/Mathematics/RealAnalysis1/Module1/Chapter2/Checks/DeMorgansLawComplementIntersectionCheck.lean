import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.DeMorgansLawComplementIntersection

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.DeMorgansLawComplementIntersection
# Markdown Proof: [[Proof of de Morgan's Laws of Set Complements]]
# Purpose: Automated-solver smoke test for De Morgan's law for the complement of an intersection.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.Checks

-- Audit 1: Exempt (no custom `Prop` premises; elementary identity over arbitrary sets).

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {α : Type*}
    (M A B : Set α) : True := by
  have _ := (M, A, B)
  fail_if_success
    (have _ : ¬ (M \ (A ∩ B) = (M \ A) ∪ (M \ B)) := by aesop)
  fail_if_success
    (have _ : ¬ (M \ (A ∩ B) = (M \ A) ∪ (M \ B)) := by linarith)
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.Checks
