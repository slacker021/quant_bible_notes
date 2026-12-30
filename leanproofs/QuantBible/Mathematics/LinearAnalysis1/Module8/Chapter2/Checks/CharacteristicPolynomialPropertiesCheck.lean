import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.CharacteristicPolynomialProperties

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.CharacteristicPolynomialProperties
# Markdown Proof: [[Proof of Degree, Monicity, and Spectral Zero-Set of the Characteristic Polynomial]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module8.Chapter2.Checks

open Polynomial

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the upper-triangularity hypothesis from
`charpoly_of_upperTriangular` allows a concrete `2 × 2` matrix over `ℂ` whose
characteristic polynomial is not equal to the product of `(X - C (A k k))` along
its main diagonal.
-/
lemma charpoly_upperTriangular_sensitivity_counterexample :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      ¬ (∀ i j : Fin 2, j < i → A i j = 0) ∧
      A.charpoly ≠ ∏ k : Fin 2, (X - C (A k k)) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(0 : ℂ), 1;
       1, 0]
  refine ⟨A, ?_, ?_⟩
  · intro h_ut
    have h10 : A 1 0 = 0 := h_ut 1 0 (by decide)
    simp [A] at h10
  · intro h_eq
    have h_eval := congrArg (Polynomial.eval (0 : ℂ)) h_eq
    simp [A, Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two, Fin.prod_univ_two] at h_eval

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ)
    (h_ut : ∀ i j : Fin n, j < i → A i j = 0) : True := by
  have _ := h_ut
  fail_if_success
    (have _ : A.charpoly ≠ ∏ k : Fin n, (X - C (A k k)) := by aesop)
  fail_if_success
    (have _ : A.charpoly ≠ ∏ k : Fin n, (X - C (A k k)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter2.Checks.charpoly_upperTriangular_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms charpoly_upperTriangular_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module8.Chapter2.Checks
