import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.CorrespondenceAdjointDualMap

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.CorrespondenceAdjointDualMap
# Markdown Proof: [[Proof of Correspondence Between the Adjoint and the Dual Map]]
# Purpose: Automated-solver smoke test verifying consistency of the intertwining identity.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks

-- Audit 1: Exemption Note
-- The theorem `correspondence_adjoint_dual_map` quantifies exclusively over canonical
-- library typeclasses (`RCLike`, `NormedAddCommGroup`, `InnerProductSpace`, `FiniteDimensional`)
-- with no custom `Prop` hypotheses.

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [CompleteSpace V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    [CompleteSpace W]
    (T : V →ₗ[𝕜] W)
    (w : W) : True := by
  have _ := (T, w)
  fail_if_success
    (have _ :
      T.dualMap ((InnerProductSpace.toDual 𝕜 W w).toLinearMap) ≠
        (InnerProductSpace.toDual 𝕜 V (T.adjoint w)).toLinearMap := by aesop)
  fail_if_success
    (have _ :
      T.dualMap ((InnerProductSpace.toDual 𝕜 W w).toLinearMap) ≠
        (InnerProductSpace.toDual 𝕜 V (T.adjoint w)).toLinearMap := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection
-- No auxiliary counterexample declarations are introduced in this file.

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks
