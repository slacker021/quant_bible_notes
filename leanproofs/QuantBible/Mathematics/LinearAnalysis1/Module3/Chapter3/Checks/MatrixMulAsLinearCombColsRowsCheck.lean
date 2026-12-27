module

public import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.MatrixMulAsLinearCombColsRows

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module3.Chapter3.MatrixMulAsLinearCombColsRows
# Markdown Proof: [[Proof of Matrix Multiplication as Linear Combinations of Columns and Rows]]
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
    (m c n : ℕ)
    (C : Matrix (Fin m) (Fin c) 𝔽)
    (R : Matrix (Fin c) (Fin n) 𝔽)
    (k : Fin n) : True := by
  have _ := (C, R, k)
  fail_if_success
    (have _ :
        ¬ (Matrix.of (fun j (_ : Fin 1) => (C * R) j k) =
            ∑ r : Fin c, R r k • Matrix.of (fun j (_ : Fin 1) => C j r)) := by
      simp)
  trivial

example
    {𝔽 : Type*} [Field 𝔽]
    (m c n : ℕ)
    (C : Matrix (Fin m) (Fin c) 𝔽)
    (R : Matrix (Fin c) (Fin n) 𝔽)
    (j : Fin m) : True := by
  have _ := (C, R, j)
  fail_if_success
    (have _ :
        ¬ (Matrix.of (fun (_ : Fin 1) k => (C * R) j k) =
            ∑ r : Fin c, C j r • Matrix.of (fun (_ : Fin 1) k => R r k)) := by
      simp)
  trivial

end QuantBible.LinearAnalysis1.Module3.Chapter3.Checks
