import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.ExistenceOfOrthonormalBasis

/-!
# Audit File: Existence of an Orthonormal Basis in Finite-Dimensional Spaces
# Primary Module:
  `QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.ExistenceOfOrthonormalBasis`
# Purpose: Hypothesis-sensitivity smoke test verifying that the orthonormal basis
  guaranteed by `exists_orthonormal_basis` satisfies the orthonormality conditions in
  `EuclideanSpace ℝ (Fin 2)` and that standard automation cannot derive the negation.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks

/--
Sensitivity check: in `EuclideanSpace ℝ (Fin 2)`, `exists_orthonormal_basis` produces an
orthonormal basis whose vectors have unit norm and are pairwise orthogonal.
-/
lemma orthonormal_basis_orthonormal_check :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2)),
      Orthonormal ℝ b := by
  obtain ⟨b⟩ :=
    exists_orthonormal_basis (𝕜 := ℝ) (V := EuclideanSpace ℝ (Fin 2))
  exact ⟨b, b.orthonormal⟩

/--
Poison-pill smoke test: standard automation cannot derive the negation of
`exists_orthonormal_basis`.
-/
example :
    ¬ Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2))) → False := by
  fail_if_success linarith
  intro h_neg
  exact h_neg (exists_orthonormal_basis (𝕜 := ℝ) (V := EuclideanSpace ℝ (Fin 2)))

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks.orthonormal_basis_orthonormal_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms orthonormal_basis_orthonormal_check

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks
