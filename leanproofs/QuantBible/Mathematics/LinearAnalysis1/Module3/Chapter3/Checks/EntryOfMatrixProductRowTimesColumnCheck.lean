-- Zone 1: Targeted Imports
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.EntryOfMatrixProductRowTimesColumn

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 3 - Matrices
# Target Audit: `entry_of_matrix_product_eq_row_mul_col`
# Primary Module:
  `QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.EntryOfMatrixProductRowTimesColumn`
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks

open Matrix

-- Zone 3: Hypothesis-Sensitivity Counterexample
/--
Demonstrates that matching the inner dimension `n` is essential: choosing a wrong row index
`j' ≠ j` yields a row slice whose product with the column slice differs from `(A * B) j k`.
-/
lemma entry_of_matrix_product_row_index_sensitivity :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℕ)
      (B : Matrix (Fin 2) (Fin 2) ℕ)
      (j j' k : Fin 2),
      j ≠ j' ∧
      (A * B) j k ≠
        ((Matrix.of (fun (_ : Fin 1) (r : Fin 2) => A j' r)) *
          (Matrix.of (fun (r : Fin 2) (_ : Fin 1) => B r k))) 0 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℕ := ![![1, 1], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℕ := ![![1, 0], ![1, 1]]
  refine ⟨A, B, 0, 1, 0, by decide, ?_⟩
  decide

-- Zone 4: Poison-Pill Smoke Test
/--
Verifies that automated tactics cannot derive the negation of the target conclusion
from the theorem hypotheses.
-/
example
    {F : Type*} [Semiring F]
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) F)
    (B : Matrix (Fin n) (Fin p) F)
    (j : Fin m)
    (k : Fin p) :
    (A * B) j k =
      ((Matrix.of (fun (_ : Fin 1) (r : Fin n) => A j r)) *
        (Matrix.of (fun (r : Fin n) (_ : Fin 1) => B r k))) 0 0 := by
  fail_if_success
    have : (A * B) j k ≠
        ((Matrix.of (fun (_ : Fin 1) (r : Fin n) => A j r)) *
          (Matrix.of (fun (r : Fin n) (_ : Fin 1) => B r k))) 0 0 := by
      omega
  exact entry_of_matrix_product_eq_row_mul_col A B j k

-- Zone 5: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks.entry_of_matrix_product_row_index_sensitivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms entry_of_matrix_product_row_index_sensitivity

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks
