import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.AlgebraicPropertiesOfMatrixTransposition
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Fin

/-!
# Audit & Counterexample File
# Target: AlgebraicPropertiesOfMatrixTransposition
# Markdown Proof: [[Proof of Algebraic Properties of Matrix Transposition]]
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks

open Matrix

/--
Order-reversal sensitivity counterexample: in general, `(A * C)ᵀ ≠ Aᵀ * Cᵀ`.
Taking `A = ![![1, 1], ![0, 1]]` and `C = ![![1, 0], ![1, 1]]` over `ℚ` yields
`(A * C)ᵀ 0 0 = 2` while `(Aᵀ * Cᵀ) 0 0 = 1`.
-/
theorem transpose_mul_order_reversal_necessary :
    ∃ (A C : Matrix (Fin 2) (Fin 2) ℚ), (A * C)ᵀ ≠ Aᵀ * Cᵀ := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := ![![1, 1], ![0, 1]]
  let C : Matrix (Fin 2) (Fin 2) ℚ := ![![1, 0], ![1, 1]]
  refine ⟨A, C, ?_⟩
  intro h_eq
  have h00 : (A * C)ᵀ 0 0 = (Aᵀ * Cᵀ) 0 0 := congrFun (congrFun h_eq 0) 0
  change (∑ r : Fin 2, A 0 r * C r 0) = (∑ r : Fin 2, A r 0 * C 0 r) at h00
  simp [A, C, Fin.sum_univ_two] at h00

/--
Poison-pill smoke test verifying that the negation of `transpose_mul_eq` cannot
be derived by routine automation.
-/
example (A C : Matrix (Fin 2) (Fin 2) ℚ) : (A * C)ᵀ = Cᵀ * Aᵀ := by
  fail_if_success exact (by exact absurd (transpose_mul_eq A C) (by decide) : (A * C)ᵀ = Cᵀ * Aᵀ)
  exact transpose_mul_eq A C

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks.transpose_mul_order_reversal_necessary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transpose_mul_order_reversal_necessary

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks
