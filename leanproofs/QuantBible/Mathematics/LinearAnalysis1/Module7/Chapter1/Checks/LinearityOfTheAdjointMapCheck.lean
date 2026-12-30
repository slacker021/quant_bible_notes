import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.LinearityOfTheAdjointMap

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.LinearityOfTheAdjointMap
# Markdown Proof: [[Proof of Linearity of the Adjoint Map]]
# Purpose: Automated-solver smoke test verifying that standard solvers cannot derive a contradiction
  from the hypotheses of `linearity_of_the_adjoint_map`.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks

-- Audit 1 & 2: Lightweight Poison-Pill Smoke Test
-- The target theorem is quantified exclusively over canonical typeclasses (`[RCLike 𝕜]`,
-- `[InnerProductSpace 𝕜 V]`, `[FiniteDimensional 𝕜 V]`, etc.) without custom `Prop`
-- hypotheses, so it is exempt from a separate hypothesis-dropping counterexample per
-- the Counterexample Format guidelines.
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (T : V →ₗ[𝕜] W) : True := by
  have _ := T
  fail_if_success
    (have _ :
      ¬ ((∀ w₁ w₂ : W,
            LinearMap.adjoint T (w₁ + w₂) = LinearMap.adjoint T w₁ + LinearMap.adjoint T w₂) ∧
         (∀ (c : 𝕜) (w : W),
            LinearMap.adjoint T (c • w) = c • LinearMap.adjoint T w)) := by aesop)
  fail_if_success
    (have _ :
      ¬ ((∀ w₁ w₂ : W,
            LinearMap.adjoint T (w₁ + w₂) = LinearMap.adjoint T w₁ + LinearMap.adjoint T w₂) ∧
         (∀ (c : 𝕜) (w : W),
            LinearMap.adjoint T (c • w) = c • LinearMap.adjoint T w)) := by linarith)
  trivial

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks
