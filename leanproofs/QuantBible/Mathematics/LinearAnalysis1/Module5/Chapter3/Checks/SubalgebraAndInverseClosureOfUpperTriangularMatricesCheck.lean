/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.SubalgebraAndInverseClosureOfUpperTriangularMatrices
# Markdown Proof: [[Proof of Subalgebra and Inverse Closure of Upper-Triangular Matrices]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.SubalgebraAndInverseClosureOfUpperTriangularMatrices

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.Checks

/--
Demonstrates that without upper-triangularity, the product of two matrices need not have
diagonal entries equal to the products of their individual diagonal entries.
-/
lemma subalgebra_closure_upper_triangular_counterexample :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ (∀ j k : Fin 2, k < j → A j k = 0) ∧
      (A * B) 0 0 ≠ A 0 0 * B 0 0 := by
  refine ⟨![![0, 1], ![1, 0]], ![![0, 1], ![1, 0]], ?_, ?_⟩
  · intro hA
    have h10 := hA 1 0 (by decide)
    norm_num at h10
  · simp [Matrix.mul_apply, Fin.sum_univ_two]

example
    {F : Type*} [Field F]
    {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F)
    (c : F)
    (hA : ∀ j k : Fin n, k < j → A j k = 0)
    (hB : ∀ j k : Fin n, k < j → B j k = 0) : True := by
  have _ := (A, B, c, hA, hB)
  fail_if_success
    (have _ : (A * B) ≠ A * B := by aesop)
  trivial

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.Checks.subalgebra_closure_upper_triangular_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms subalgebra_closure_upper_triangular_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.Checks
