import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.SimultaneousOrthonormalTriangularization

/-!
# Audit File: Simultaneous Orthonormal Triangularization of Commuting Complex Families
# Primary Module:
  `QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.SimultaneousOrthonormalTriangularization`
# Purpose: Hypothesis-sensitivity smoke test verifying that
  `simultaneous_orthonormal_triangularization` produces a valid orthonormal basis on
  `EuclideanSpace ℂ (Fin 2)` for the empty commuting family and that standard automation
  cannot derive the negation.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks

/--
Sensitivity check: in `EuclideanSpace ℂ (Fin 2)`, applying
`simultaneous_orthonormal_triangularization` to the empty family yields an orthonormal basis.
-/
lemma simultaneous_orthonormal_triangularization_empty_check :
    ∃ e : OrthonormalBasis (Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)))) ℂ
      (EuclideanSpace ℂ (Fin 2)),
      Orthonormal ℂ e := by
  obtain ⟨e, -⟩ :=
    simultaneous_orthonormal_triangularization
      (V := EuclideanSpace ℂ (Fin 2)) ∅ (by simp)
  exact ⟨e, e.orthonormal⟩

/--
Poison-pill smoke test: standard automation cannot derive the negation of the witness.
-/
example :
    ¬ (let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 1], ![0, 2]]
       let T : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 3], ![0, 1]]
       S * T = T * S ∧
       (∀ i j : Fin 2, j < i → S i j = 0) ∧
       (∀ i j : Fin 2, j < i → T i j = 0)) → False := by
  fail_if_success linarith
  intro h_neg
  exact h_neg simultaneous_orthonormal_triangularization_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks.simultaneous_orthonormal_triangularization_empty_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms simultaneous_orthonormal_triangularization_empty_check

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks
