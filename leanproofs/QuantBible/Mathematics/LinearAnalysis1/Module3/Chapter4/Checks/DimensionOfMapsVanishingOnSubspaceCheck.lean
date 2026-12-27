import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.DimensionOfMapsVanishingOnSubspace

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.DimensionOfMapsVanishingOnSubspace
# Markdown Proof: [[Proof of Dimension of Linear Maps Vanishing on a Subspace]]
# Purpose: Automated-solver smoke test for the dimension formula of linear maps vanishing on a subspace.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks

-- Audit 1: Exempt — the target theorem quantifies exclusively over canonical typeclasses
-- without custom `Prop` hypotheses.

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (F : Type*) [Field F]
    (V : Type*) [AddCommGroup V] [Module F V] [Module.Finite F V]
    (W : Type*) [AddCommGroup W] [Module F W] [Module.Finite F W]
    (U : Submodule F V) : True := by
  fail_if_success
    (have _ : ¬ (Module.finrank F (mapsVanishingOn F V W U) =
        (Module.finrank F V - Module.finrank F U) * Module.finrank F W) := by aesop)
  fail_if_success
    (have _ : ¬ (Module.finrank F (mapsVanishingOn F V W U) =
        (Module.finrank F V - Module.finrank F U) * Module.finrank F W) := by linarith)
  trivial

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks
