import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter5.CommonEigenvectorForComplexCommutingFamilies

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module5.Chapter5.CommonEigenvectorForComplexCommutingFamilies
# Markdown Proof: [[Proof of Common Eigenvector for Complex Commuting Families]]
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
    (have _ : ¬ (∃ (v : V) (α β : ℂ), v ≠ 0 ∧ S v = α • v ∧ T v = β • v) := by tauto)
  trivial

end QuantBible.LinearAnalysis1.Module5.Chapter5.Checks
