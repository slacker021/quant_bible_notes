module

public import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.ColumnRowFactorization

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module3.Chapter3.ColumnRowFactorization
# Markdown Proof: [[Proof of Column-Row Factorization]]
# Purpose: Automated-solver poison-pill smoke test for column-row factorization.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter3.Checks

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽]
    (m n c : ℕ)
    (A : Matrix (Fin m) (Fin n) 𝔽)
    (hc :
      Module.finrank 𝔽
        (Submodule.span 𝔽 (Set.range (fun k : Fin n => fun j : Fin m => A j k))) = c) :
    True := by
  have _ := A
  have _ := hc
  fail_if_success
    (have _ :
        ¬ (∃ (C : Matrix (Fin m) (Fin c) 𝔽) (R : Matrix (Fin c) (Fin n) 𝔽), A = C * R) := by
      simp)
  trivial

end QuantBible.LinearAnalysis1.Module3.Chapter3.Checks
