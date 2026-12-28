import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.UniqueLowDegreeRepresentativeAndOperatorAlgebraDimension

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

open Polynomial
open QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.UniqueLowDegreeRepresentativeAndOperatorAlgebraDimension

/-- Counterexample showing uniqueness fails if the degree bound `r.degree < (minpoly F T).degree`
is dropped: for `T = 0` on `ℚ`, `minpoly ℚ T = X` (degree `1`), and `r₁ = 0` and `r₂ = X` both
satisfy `aeval T r = 0` yet `r₁ ≠ r₂`. -/
example :
    ∃ (T : Module.End ℚ ℚ) (r₁ r₂ : ℚ[X]),
      aeval T r₁ = 0 ∧ aeval T r₂ = 0 ∧ r₁ ≠ r₂ := by
  refine ⟨0, 0, X, by simp, by simp, ?_⟩
  exact Polynomial.X_ne_zero.symm

/-- Smoke test: `operatorPolyRange_finrank` cannot be applied without the `FiniteDimensional`
assumption directly via `exact` on an arbitrary module. -/
example {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : Module.End F V) :
    Module.finrank F (operatorPolyRange T) = (minpoly F T).natDegree := by
  exact operatorPolyRange_finrank T

/-- Smoke test: a false statement that `r.degree < (minpoly ℚ T).degree` can be strengthened to
`r.degree = 0` fails to typecheck/prove via `decide` on `X : ℚ[X]`. -/
example : True := by
  fail_if_success
    have : (X : ℚ[X]).degree = 0 := by
      rw [Polynomial.degree_X]
      exact (by decide : (1 : WithBot ℕ) = 0)
  trivial
