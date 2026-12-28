import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.EvenDimIrreducibleQuadraticNullSpace

/-!
# Audit Checks for Even-Dimensionality of Irreducible Quadratic Null Spaces over `ℝ`

Counterexample and `fail_if_success` smoke test verifying necessity of `b ^ 2 < 4 * c`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter2.Checks

/--
Counterexample showing the strict discriminant hypothesis `b ^ 2 < 4 * c` is necessary:
on `V = ℝ`, with `T = 1`, `b = -2`, `c = 1`, we have `b ^ 2 = 4 * c`, and
`ker (T ^ 2 + b • T + c • 1) = ⊤` has odd dimension `1`.
-/
theorem counterexample_reducible_quadratic_odd_finrank :
    let T : Module.End ℝ ℝ := 1
    let b : ℝ := -2
    let c : ℝ := 1
    b ^ 2 = 4 * c ∧
      ¬ Even (Module.finrank ℝ (LinearMap.ker (T ^ 2 + b • T + c • (1 : Module.End ℝ ℝ)))) := by
  intro T b c
  refine ⟨by norm_num [b, c], ?_⟩
  have hzero : T ^ 2 + b • T + c • (1 : Module.End ℝ ℝ) = 0 := by
    ext
    simp [T, b, c]
    ring
  rw [hzero, LinearMap.ker_zero, finrank_top, Module.finrank_self]
  decide

/-- Smoke test ensuring the discriminant hypothesis fails when `b ^ 2 = 4 * c`. -/
example : ¬ ((-2 : ℝ) ^ 2 < 4 * 1) := by
  fail_if_success rfl
  norm_num

end QuantBible.LinearAnalysis1.Module5.Chapter2.Checks
