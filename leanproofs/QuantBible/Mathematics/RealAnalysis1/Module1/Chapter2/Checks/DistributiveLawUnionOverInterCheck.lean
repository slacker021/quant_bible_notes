import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.DistributiveLawUnionOverInter

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.DistributiveLawUnionOverInter
# Markdown Proof: [[Proof of the Distributive Laws of Intersection and Union]]
# Purpose: Automated-solver smoke test for distributivity of union over intersection.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.Checks

-- Audit 1: Exempt (no custom `Prop` premises; elementary identity over arbitrary sets).

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {α : Type*}
    (A B C : Set α) : True := by
  have _ := (A, B, C)
  fail_if_success
    (have _ : ¬ (A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C)) := by aesop)
  fail_if_success
    (have _ : ¬ (A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C)) := by linarith)
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.Checks
