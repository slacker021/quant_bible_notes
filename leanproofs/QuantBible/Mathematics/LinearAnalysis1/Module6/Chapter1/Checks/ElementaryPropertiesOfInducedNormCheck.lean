import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.ElementaryPropertiesOfInducedNorm

/-!
# Audit File: Elementary Properties of the Induced Norm
# Target Module: QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.ElementaryPropertiesOfInducedNorm
# Markdown Proof: [[Proof of Elementary Properties of the Induced Norm]]
# Purpose: Smoke tests verifying that automated solvers cannot refute the theorem
  conclusion from its premises.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.Checks

open QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1

/--
Verifies that automated solvers cannot derive the negation of the theorem
conclusion from its ambient typeclass assumptions.
-/
lemma elementary_properties_of_induced_norm_smoke_test
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (v : V)
    (lam : 𝕜) :
    0 ≤ Real.sqrt (RCLike.re (inner 𝕜 v v)) ∧
    (Real.sqrt (RCLike.re (inner 𝕜 v v)) = 0 ↔ v = 0) ∧
    Real.sqrt (RCLike.re (inner 𝕜 (lam • v) (lam • v))) =
      ‖lam‖ * Real.sqrt (RCLike.re (inner 𝕜 v v)) := by
  fail_if_success
    exact False.elim (by linarith)
  exact elementary_properties_of_induced_norm v lam

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.Checks.elementary_properties_of_induced_norm_smoke_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms elementary_properties_of_induced_norm_smoke_test

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.Checks
