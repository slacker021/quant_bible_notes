import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.AssociativityOfCompositeFunctions
import Mathlib.Tactic.Linarith

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.AssociativityOfCompositeFunctions
# Markdown Proof: [[Proof of the Associative Property of Composite Functions]]
# Purpose: Automated-solver smoke test for an unconditional algebraic identity.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks

-- Audit 1: Exempt (purely unconditional identity over arbitrary types without `Prop` premises).

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {X Y Z W : Type*}
    (f : X → Y)
    (g : Y → Z)
    (h : Z → W) : True := by
  have _ := (f, g, h)
  fail_if_success
    (have _ : h ∘ (g ∘ f) ≠ (h ∘ g) ∘ f := by aesop)
  fail_if_success
    (have _ : h ∘ (g ∘ f) ≠ (h ∘ g) ∘ f := by linarith)
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks
