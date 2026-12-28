import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.NormCharacterizationOfOrthonormalLists

/-!
# Audit File: Norm Characterization of Orthonormal Lists
# Primary Module:
  `QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.NormCharacterizationOfOrthonormalLists`
# Purpose: Hypothesis-sensitivity smoke test verifying that a non-orthonormal list in `ℝ`
  fails the norm identity, and that the negation of the main characterization cannot be
  derived by standard automation.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks

/--
Sensitivity check: the constant list `(1, 1)` in `ℝ` fails the norm identity since
`‖1 • 1 + 1 • 1‖ ^ 2 = 4 ≠ 2 = ‖1‖ ^ 2 + ‖1‖ ^ 2`.
-/
lemma non_orthonormal_fails_norm_identity :
    ∃ (e : Fin 2 → ℝ),
      ¬ (∀ a : Fin 2 → ℝ, ‖∑ k : Fin 2, a k • e k‖ ^ 2 = ∑ k : Fin 2, ‖a k‖ ^ 2) := by
  refine ⟨fun _ => (1 : ℝ), ?_⟩
  intro h
  have h1 := h (fun _ => (1 : ℝ))
  simp [Fin.sum_univ_two] at h1
  norm_num at h1

/--
Poison-pill smoke test: standard automation cannot derive the negation of
`norm_characterization_of_orthonormal_lists` for the standard basis of `ℝ²`.
-/
example :
    ¬ (Orthonormal ℝ (fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ)) ↔
        ∀ a : Fin 2 → ℝ,
          ‖∑ k : Fin 2, a k • EuclideanSpace.single k (1 : ℝ)‖ ^ 2 =
            ∑ k : Fin 2, ‖a k‖ ^ 2) → False := by
  fail_if_success linarith
  intro h_neg
  exact h_neg (norm_characterization_of_orthonormal_lists
    (fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ)))

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks.non_orthonormal_fails_norm_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_orthonormal_fails_norm_identity

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks
