module

public import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.MatrixVecAsLinearCombColsRows

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module3.Chapter3.MatrixVecAsLinearCombColsRows
# Markdown Proof: [[Proof of Matrix-Vector Products as Linear Combinations of Columns and Rows]]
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
    (m n : ℕ)
    (A : Matrix (Fin m) (Fin n) 𝔽)
    (b : Matrix (Fin n) (Fin 1) 𝔽) : True := by
  have _ := (A, b)
  fail_if_success
    (have _ :
        ¬ (A * b =
            ∑ r : Fin n, b r 0 • Matrix.of (fun k (_ : Fin 1) => A k r)) := by
      simp)
  trivial

example
    {𝔽 : Type*} [Field 𝔽]
    (n p : ℕ)
    (a : Matrix (Fin 1) (Fin n) 𝔽)
    (B : Matrix (Fin n) (Fin p) 𝔽) : True := by
  have _ := (a, B)
  fail_if_success
    (have _ :
        ¬ (a * B =
            ∑ r : Fin n, a 0 r • Matrix.of (fun (_ : Fin 1) k => B r k)) := by
      simp)
  trivial

end QuantBible.LinearAnalysis1.Module3.Chapter3.Checks
