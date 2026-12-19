import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.DirectImageProp4UnionDistributivity
import Mathlib.Tactic.Linarith

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.DirectImageProp4UnionDistributivity
# Markdown Proof: [[Proof of Properties of the Direct Image]]
# Purpose: Automated-solver smoke test for an unconditional set-theoretic identity.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks

-- Audit 1: Exempt (purely unconditional identity over arbitrary types without `Prop` premises).

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {X Y : Type*}
    (f : X → Y)
    (A B : Set X) : True := by
  have _ := (f, A, B)
  fail_if_success
    (have _ : f '' (A ∪ B) ≠ f '' A ∪ f '' B := by aesop)
  fail_if_success
    (have _ : f '' (A ∪ B) ≠ f '' A ∪ f '' B := by linarith)
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks
