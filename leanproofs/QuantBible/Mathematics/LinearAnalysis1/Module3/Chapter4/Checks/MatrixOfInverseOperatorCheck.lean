import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.MatrixOfInverseOperator
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module3.Chapter4.MatrixOfInverseOperator
# Markdown Proof: [[Proof of Matrix of an Inverse Operator]]
# Purpose: Kernel-checked non-degenerate witness on `F²` and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter4.Checks

open Matrix

-- Audit 1: Explicit non-degenerate witness from the Markdown proof:
-- T(x₁, x₂) = (x₁ + x₂, 2x₂), T⁻¹(x₁, x₂) = (x₁ - (1/2)x₂, (1/2)x₂).
/--
Explicit non-degenerate witness verifying `M(T⁻¹) = (M(T))⁻¹` on `ℝ²` with
`T(x₁, x₂) = (x₁ + x₂, 2x₂)`.
-/
lemma matrix_of_inverse_operator_witness :
    let T : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x => ![x 0 + x 1, 2 * x 1]
        invFun := fun x => ![x 0 - (1 / 2) * x 1, (1 / 2) * x 1]
        left_inv := fun x => by
          ext i
          fin_cases i <;> simp
        right_inv := fun x => by
          ext i
          fin_cases i <;> simp
        map_add' := fun x y => by
          ext i
          fin_cases i <;> simp <;> ring
        map_smul' := fun c x => by
          ext i
          fin_cases i <;> simp <;> ring }
    let b := Pi.basisFun ℝ (Fin 2)
    LinearMap.toMatrix b b T.symm.toLinearMap =
      (LinearMap.toMatrix b b T.toLinearMap)⁻¹ := by
  intro T b
  exact QuantBible.LinearAnalysis1.Module3.Chapter4.matrix_of_inverse_operator b T

-- Audit 2: Guarded Axiom Inspection for the Witness
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.Checks.matrix_of_inverse_operator_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_of_inverse_operator_witness

end QuantBible.LinearAnalysis1.Module3.Chapter4.Checks
