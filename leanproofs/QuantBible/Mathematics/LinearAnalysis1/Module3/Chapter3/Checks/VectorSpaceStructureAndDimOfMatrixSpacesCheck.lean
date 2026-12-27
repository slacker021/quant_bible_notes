import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.VectorSpaceStructureAndDimOfMatrixSpaces

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3
# Module: VectorSpaceStructureAndDimOfMatrixSpaces
# Markdown Proof: [[Proof of Vector Space Structure and Dimension of Matrix Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that dropping the positivity hypothesis `0 < m` allows `m = 0`,
-- where the matrix space has dimension `0` rather than a positive dimension `m * n > 0`.
/--
Demonstrates that removing the positivity hypothesis on the row count admits
the degenerate case `m = 0`, `n = 1`, for which `m * n = 0` and the matrix space
is trivial (has no non-zero elements).
-/
lemma matrix_space_positivity_counterexample :
    ∃ (m n : ℕ), 0 < n ∧ ¬ (0 < m) ∧
      Module.finrank ℝ (Matrix (Fin m) (Fin n) ℝ) = 0 ∧
      ∀ A : Matrix (Fin m) (Fin n) ℝ, A = 0 := by
  refine ⟨0, 1, by norm_num, by norm_num, ?_, ?_⟩
  · rw [Module.finrank_eq_card_basis (Matrix.stdBasis ℝ (Fin 0) (Fin 1))]
    simp
  · intro A
    ext j k
    exact Fin.elim0 j

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝔽 : Type*} [Field 𝔽] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) : True := by
  have _ := And.intro hm hn
  fail_if_success
    (have _ : ¬ (Module.finrank 𝔽 (Matrix (Fin m) (Fin n) 𝔽) = m * n) := by aesop)
  fail_if_success
    (have _ : ¬ (Module.finrank 𝔽 (Matrix (Fin m) (Fin n) 𝔽) = m * n) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks.matrix_space_positivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_space_positivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks
