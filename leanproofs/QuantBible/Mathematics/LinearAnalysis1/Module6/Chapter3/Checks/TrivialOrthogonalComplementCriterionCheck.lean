import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.TrivialOrthogonalComplementCriterion

/-!
# Audit File: Trivial Orthogonal Complement Criterion for Full Space
# Target Module: QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.TrivialOrthogonalComplementCriterion
# Purpose: Smoke tests and concrete boundary checks verifying that the criterion
  applies cleanly to the zero-dimensional subspace and does not allow automated
  solvers to derive a contradiction from the hypotheses.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.Checks

/--
Verifies the zero-dimensional boundary case (`U = ⊥`): `Uᗮ = ⊥` holds if and only
if the ambient space is trivial (`⊥ = ⊤`).
-/
lemma boundary_zero_subspace_check
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] :
    (⊥ : Submodule 𝕜 V)ᗮ = ⊥ ↔ (⊥ : Submodule 𝕜 V) = ⊤ := by
  exact trivial_orthogonal_complement_criterion (⊥ : Submodule 𝕜 V)

/--
Smoke test ensuring the negation of the equivalence cannot be derived from the
hypotheses by standard tactics.
-/
lemma trivial_orthogonal_complement_smoke_test
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (U : Submodule 𝕜 V)
    [FiniteDimensional 𝕜 U] :
    Uᗮ = ⊥ ↔ U = ⊤ := by
  fail_if_success
    have : ¬ (Uᗮ = ⊥ ↔ U = ⊤) := by assumption
  exact trivial_orthogonal_complement_criterion U

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.Checks.boundary_zero_subspace_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundary_zero_subspace_check

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.Checks.trivial_orthogonal_complement_smoke_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trivial_orthogonal_complement_smoke_test

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.Checks
