module

public import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.ColumnsAndRowsOfMatrixProduct

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module3.Chapter3.ColumnsAndRowsOfMatrixProduct
# Markdown Proof: [[Proof of Columns and Rows of a Matrix Product]]
# Purpose: Automated-solver poison-pill smoke tests for Propositions 1 and 2.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter3.Checks

-- Audit 2: Lightweight Poison-Pill Smoke Tests
-- Both propositions quantify exclusively over canonical types and typeclasses,
-- so Audit 1 (hypothesis-sensitivity counterexample) is exempt.

example
    {𝔽 : Type*} [Field 𝔽]
    (m n p : ℕ)
    (A : Matrix (Fin m) (Fin n) 𝔽)
    (B : Matrix (Fin n) (Fin p) 𝔽)
    (k : Fin p) : True := by
  have _ := (A, B, k)
  fail_if_success
    (have _ :
        ¬ (Matrix.of (fun j (_ : Fin 1) => (A * B) j k) =
            A * Matrix.of (fun r (_ : Fin 1) => B r k)) := by
      simp)
  trivial

example
    {𝔽 : Type*} [Field 𝔽]
    (m n p : ℕ)
    (A : Matrix (Fin m) (Fin n) 𝔽)
    (B : Matrix (Fin n) (Fin p) 𝔽)
    (j : Fin m) : True := by
  have _ := (A, B, j)
  fail_if_success
    (have _ :
        ¬ (Matrix.of (fun (_ : Fin 1) k => (A * B) j k) =
            Matrix.of (fun (_ : Fin 1) r => A j r) * B) := by
      simp)
  trivial

end QuantBible.LinearAnalysis1.Module3.Chapter3.Checks
