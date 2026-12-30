import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter5.JointRangeDefectOfCommutingComplexOperators

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module5.Chapter5.JointRangeDefectOfCommutingComplexOperators
# Markdown Proof: [[Proof of Joint Range Defect of Commuting Complex Operators]]
# Purpose: Smoke test verifying automated solvers cannot derive contradictions.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter5.Checks

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*}
    [AddCommGroup V]
    [Module ℂ V]
    [FiniteDimensional ℂ V]
    (h_dim : 1 ≤ Module.finrank ℂ V)
    {S T : V →ₗ[ℂ] V}
    (h_comm : S * T = T * S) : True := by
  have _ := h_dim
  have _ := h_comm
  fail_if_success
    (have _ : ¬ (∃ (α μ : ℂ),
        LinearMap.range (S - α • LinearMap.id) ⊔ LinearMap.range (T - μ • LinearMap.id) ≠ ⊤) := by
      aesop)
  trivial

end QuantBible.LinearAnalysis1.Module5.Chapter5.Checks
