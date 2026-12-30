import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.AlgebraicPropertiesOfAdjoint

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.AlgebraicPropertiesOfAdjoint
# Markdown Proof: [[Proof of Algebraic Properties of the Adjoint]]
# Purpose: Automated-solver smoke test for canonical typeclass theorems on the adjoint.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks

open LinearMap

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- The algebraic properties of the adjoint are quantified exclusively over canonical
-- typeclasses, so this audit verifies that standard solvers cannot derive contradictions.
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V W U : Type*}
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [FiniteDimensional 𝕜 U]
    (c : 𝕜)
    (S T : V →ₗ[𝕜] W)
    (R : W →ₗ[𝕜] U)
    (E : V ≃ₗ[𝕜] W) : True := by
  have _ := (c, S, T, R, E)
  fail_if_success
    (have _ : adjoint (S + T) ≠ adjoint S + adjoint T := by aesop)
  fail_if_success
    (have _ : adjoint (c • T) ≠ starRingEnd 𝕜 c • adjoint T := by aesop)
  fail_if_success
    (have _ : adjoint (adjoint T) ≠ T := by aesop)
  fail_if_success
    (have _ : adjoint (R.comp T) ≠ (adjoint T).comp (adjoint R) := by aesop)
  fail_if_success
    (have _ : adjoint (LinearMap.id (R := 𝕜) (M := V)) ≠ LinearMap.id := by aesop)
  trivial

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks
