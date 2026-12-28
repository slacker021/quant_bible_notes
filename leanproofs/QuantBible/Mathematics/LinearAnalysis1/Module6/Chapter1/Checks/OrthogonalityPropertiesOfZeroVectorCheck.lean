import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.OrthogonalityPropertiesOfZeroVector

/-!
# Audit File: Orthogonality Properties of the Zero Vector
# Primary Module:
  `QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.OrthogonalityPropertiesOfZeroVector`
# Purpose: Hypothesis-sensitivity smoke test verifying that self-orthogonality does not
  collapse to a vacuous property on non-zero vectors, and that the negation of the main
  theorem cannot be derived from its hypotheses.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.Checks

open scoped InnerProductSpace

/--
Sensitivity check: in `ℝ`, the non-zero vector `1` is not orthogonal to itself, confirming
that the self-orthogonality characterization is non-trivial.
-/
lemma one_not_self_orthogonal : ⟪(1 : ℝ), (1 : ℝ)⟫_ℝ ≠ 0 := by
  intro h
  have h_zero : (1 : ℝ) = 0 := (self_orthogonal_iff_zero (𝕜 := ℝ) (V := ℝ) 1).mp h
  norm_num at h_zero

/--
Poison-pill smoke test: standard automation cannot derive the negation of
`orthogonality_properties_of_zero_vector` in `ℝ`.
-/
example :
    ¬ (∀ v : ℝ, ⟪(0 : ℝ), v⟫_ℝ = 0 ∧ ⟪v, (0 : ℝ)⟫_ℝ = 0) → False := by
  fail_if_success linarith
  intro h_neg
  exact h_neg (orthogonality_properties_of_zero_vector (𝕜 := ℝ) (V := ℝ)).1

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.Checks.one_not_self_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_not_self_orthogonal

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.Checks
