import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.FourFundamentalSubspaceRelationsForTheAdjoint

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.FourFundamentalSubspaceRelationsForTheAdjoint
# Markdown Proof: [[Proof of Four Fundamental Subspace Relations for the Adjoint]]
# Purpose: Kernel-checked automated-solver smoke test (canonical typeclass theorem is exempt from
  non-canonical premise counterexamples).
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (T : V →ₗ[𝕜] W) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ (LinearMap.ker (LinearMap.adjoint T) = (LinearMap.range T)ᗮ ∧
      LinearMap.range (LinearMap.adjoint T) = (LinearMap.ker T)ᗮ ∧
      LinearMap.ker T = (LinearMap.range (LinearMap.adjoint T))ᗮ ∧
      LinearMap.range T = (LinearMap.ker (LinearMap.adjoint T))ᗮ) := by aesop)
  fail_if_success
    (have _ : ¬ (LinearMap.ker (LinearMap.adjoint T) = (LinearMap.range T)ᗮ ∧
      LinearMap.range (LinearMap.adjoint T) = (LinearMap.ker T)ᗮ ∧
      LinearMap.ker T = (LinearMap.range (LinearMap.adjoint T))ᗮ ∧
      LinearMap.range T = (LinearMap.ker (LinearMap.adjoint T))ᗮ) := by linarith)
  trivial

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks
