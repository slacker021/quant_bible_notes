module

public import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.EqualityOfRangeDimAndMatrixRank

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module3.Chapter4.EqualityOfRangeDimAndMatrixRank
# Markdown Proof: [[Proof of Equality of Range Dimension and Matrix Rank]]
# Purpose: Automated-solver poison-pill smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter4.Checks

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- The theorem quantifies exclusively over canonical types and typeclasses,
-- so Audit 1 (hypothesis-sensitivity counterexample) is exempt.

example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {W : Type*} [AddCommGroup W] [Module 𝔽 W]
    (n m : ℕ)
    (v : Module.Basis (Fin n) 𝔽 V)
    (w : Module.Basis (Fin m) 𝔽 W)
    (T : V →ₗ[𝔽] W) : True := by
  have _ := (v, w, T)
  fail_if_success
    (have _ :
        ¬ (Module.finrank 𝔽 (LinearMap.range T) = (LinearMap.toMatrix v w T).rank) := by
      simp)
  trivial

end QuantBible.LinearAnalysis1.Module3.Chapter4.Checks
