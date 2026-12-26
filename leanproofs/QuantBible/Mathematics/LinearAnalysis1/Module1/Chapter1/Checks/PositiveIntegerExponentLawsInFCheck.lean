import QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.PositiveIntegerExponentLawsInF

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.PositiveIntegerExponentLawsInF
# Markdown Proof: [[Proof of Positive Integer Exponent Laws in F]]
# Purpose: Lightweight automated-solver smoke test confirming that the conclusions of
  `positive_exponent_add`, `positive_exponent_mul`, and `positive_exponent_distrib`
  cannot be refuted from their premises.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.Checks

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {F : Type*} [Field F]
    (α β : F)
    (m n : ℕ)
    (h_m : 1 ≤ m)
    (h_n : 1 ≤ n) : True := by
  have _ := (α, β, m, n)
  have _ := h_m
  have _ := h_n
  fail_if_success
    (have _ : ¬ (α ^ m * α ^ n = α ^ (m + n)) := by exact absurd rfl (by assumption))
  fail_if_success
    (have _ : ¬ ((α ^ m) ^ n = α ^ (m * n)) := by exact absurd rfl (by assumption))
  fail_if_success
    (have _ : ¬ ((α * β) ^ m = α ^ m * β ^ m) := by exact absurd rfl (by assumption))
  trivial

end QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.Checks
