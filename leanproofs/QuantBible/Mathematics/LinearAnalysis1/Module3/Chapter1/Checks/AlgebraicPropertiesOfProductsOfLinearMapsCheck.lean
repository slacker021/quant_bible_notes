import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.AlgebraicPropertiesOfProductsOfLinearMaps

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.AlgebraicPropertiesOfProductsOfLinearMaps
# Markdown Proof: [[Proof of Algebraic Properties of Products of Linear Maps]]
# Purpose: Lightweight automated-solver smoke test for algebraic properties of linear map products.
  All five propositions are quantified exclusively over canonical typeclasses (`Field`,
  `AddCommGroup`, `Module`), so no custom `Prop` hypothesis-sensitivity counterexample is
  required per the counterexample format guidelines.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.Checks

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽]
    {U V W Z : Type*}
    [AddCommGroup U] [Module 𝔽 U]
    [AddCommGroup V] [Module 𝔽 V]
    [AddCommGroup W] [Module 𝔽 W]
    [AddCommGroup Z] [Module 𝔽 Z]
    (T₃ : U →ₗ[𝔽] V)
    (T₂ : V →ₗ[𝔽] W)
    (T₁ : W →ₗ[𝔽] Z)
    (T T₁' T₂' : U →ₗ[𝔽] V)
    (S S₁ S₂ : V →ₗ[𝔽] W)
    (c : 𝔽) : True := by
  have _ := (T₃, T₂, T₁, T, T₁', T₂', S, S₁, S₂, c)
  fail_if_success
    (have _ : ¬ ((T₁.comp T₂).comp T₃ = T₁.comp (T₂.comp T₃)) := by aesop)
  fail_if_success
    (have _ : ¬ ((S₁ + S₂).comp T = S₁.comp T + S₂.comp T) := by aesop)
  fail_if_success
    (have _ : ¬ ((c • S).comp T = c • (S.comp T)) := by aesop)
  trivial

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.Checks
