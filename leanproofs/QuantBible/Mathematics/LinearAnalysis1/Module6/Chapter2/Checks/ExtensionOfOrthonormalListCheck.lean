import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.ExtensionOfOrthonormalList

/-!
# Audit File: Extension of an Orthonormal List to an Orthonormal Basis
# Primary Module:
  `QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.ExtensionOfOrthonormalList`
# Purpose: Hypothesis-sensitivity smoke test verifying that the extended orthonormal basis
  guaranteed by `extension_of_orthonormal_list` preserves the initial unit vector
  `e₀ = (1, 0, 0)` in `EuclideanSpace ℝ (Fin 3)` and that standard automation cannot
  derive the negation.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks

/--
Sensitivity check: in `EuclideanSpace ℝ (Fin 3)`, `extension_of_orthonormal_list` extends
`e₀ = (1, 0, 0)` to an orthonormal basis whose first vector equals `e₀`.
-/
lemma extension_of_orthonormal_list_preserves_check :
    ∃ (e : Fin 1 → EuclideanSpace ℝ (Fin 3))
      (hm : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))
      (b : OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
        (EuclideanSpace ℝ (Fin 3))),
      Orthonormal ℝ b ∧ b (Fin.castLE hm 0) = e 0 := by
  obtain ⟨e, _, _, hm, b, hb⟩ := extension_of_orthonormal_list_witness
  exact ⟨e, hm, b, b.orthonormal, hb 0⟩

/--
Poison-pill smoke test: standard automation cannot derive the negation of
`extension_of_orthonormal_list_witness`.
-/
example :
    ¬ (∃ (e : Fin 1 → EuclideanSpace ℝ (Fin 3)),
      Orthonormal ℝ e ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 ∧
      ∃ (hm : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))
        (b : OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
          (EuclideanSpace ℝ (Fin 3))),
        ∀ i : Fin 1, b (Fin.castLE hm i) = e i) → False := by
  fail_if_success linarith
  intro h_neg
  exact h_neg extension_of_orthonormal_list_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks.extension_of_orthonormal_list_preserves_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extension_of_orthonormal_list_preserves_check

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks
