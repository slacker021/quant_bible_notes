import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.ComplementationLemma1UnionInclusion

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.ComplementationLemma1UnionInclusion
# Markdown Proof: [[Proof of Elementary Lemma of Set Complementation]]
# Purpose: Automated-solver smoke test for the union inclusion equivalence.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.Checks

-- Audit 1: Exempt (no custom `Prop` premises; elementary equivalence over arbitrary sets).

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {α : Type*}
    (A B S : Set α) : True := by
  have _ := (A, B, S)
  fail_if_success
    (have _ : ¬ ((A ⊆ S ∧ B ⊆ S) ↔ A ∪ B ⊆ S) := by aesop)
  fail_if_success
    (have _ : ¬ ((A ⊆ S ∧ B ⊆ S) ↔ A ∪ B ⊆ S) := by linarith)
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.Checks
