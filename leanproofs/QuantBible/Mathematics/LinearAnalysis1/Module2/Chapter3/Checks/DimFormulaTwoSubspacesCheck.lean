import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.DimFormulaTwoSubspaces

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.DimFormulaTwoSubspaces
# Markdown Proof: [[Proof of the Dimension Formula for the Sum of Two Subspaces]]
# Purpose: Automated-solver smoke test for the dimension formula for two subspaces.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks

-- Audit 1: Exempt under Lean 4 Counterexample Format because the theorem
-- quantifies exclusively over canonical typeclasses (`Field`, `AddCommGroup`,
-- `Module`, `Module.Finite`) with no custom `Prop` hypotheses.

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Module.Finite 𝔽 V]
    (V₁ V₂ : Submodule 𝔽 V) : True := by
  have _ := (V₁, V₂)
  fail_if_success
    (have _ :
      ¬ ((Module.finrank 𝔽 (V₁ ⊔ V₂ : Submodule 𝔽 V) : ℤ) =
          (Module.finrank 𝔽 V₁ : ℤ) + (Module.finrank 𝔽 V₂ : ℤ) -
            (Module.finrank 𝔽 (V₁ ⊓ V₂ : Submodule 𝔽 V) : ℤ)) := by aesop)
  fail_if_success
    (have _ :
      ¬ ((Module.finrank 𝔽 (V₁ ⊔ V₂ : Submodule 𝔽 V) : ℤ) =
          (Module.finrank 𝔽 V₁ : ℤ) + (Module.finrank 𝔽 V₂ : ℤ) -
            (Module.finrank 𝔽 (V₁ ⊓ V₂ : Submodule 𝔽 V) : ℤ)) := by linarith)
  trivial

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks
