import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.SymmetricThreeSubspaceDim

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module2.Chapter3.SymmetricThreeSubspaceDim
# Markdown Proof: [[Proof of Symmetric Three-Subspace Dimension Identity]]
# Purpose: Lightweight poison-pill smoke test for a canonical-typeclass theorem.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module2.Chapter3.Checks

-- Audit 1: Exempt under Lean 4 Counterexample Format (purely canonical typeclasses,
-- no custom `Prop` hypotheses to drop).

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {K V : Type*}
    [Field K]
    [AddCommGroup V]
    [Module K V]
    [FiniteDimensional K V]
    (V₁ V₂ V₃ : Submodule K V) : True := by
  have _ := (V₁, V₂, V₃)
  fail_if_success
    (have _ :
      ¬ ((Module.finrank K (V₁ ⊔ V₂ ⊔ V₃ : Submodule K V) : ℚ) =
        (Module.finrank K V₁ : ℚ) + (Module.finrank K V₂ : ℚ) + (Module.finrank K V₃ : ℚ)
          - ((Module.finrank K (V₁ ⊓ V₂ : Submodule K V) : ℚ)
              + (Module.finrank K (V₁ ⊓ V₃ : Submodule K V) : ℚ)
              + (Module.finrank K (V₂ ⊓ V₃ : Submodule K V) : ℚ)) / 3
          - ((Module.finrank K ((V₁ ⊔ V₂) ⊓ V₃ : Submodule K V) : ℚ)
              + (Module.finrank K ((V₁ ⊔ V₃) ⊓ V₂ : Submodule K V) : ℚ)
              + (Module.finrank K ((V₂ ⊔ V₃) ⊓ V₁ : Submodule K V) : ℚ)) / 3) := by linarith)
  trivial

end QuantBible.LinearAnalysis1.Module2.Chapter3.Checks
