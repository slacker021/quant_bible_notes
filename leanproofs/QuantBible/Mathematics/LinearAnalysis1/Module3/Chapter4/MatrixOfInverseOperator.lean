-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3, Chapter 4 - Invertibility and Isomorphisms
# Target: Matrix of an Inverse Operator
# Markdown Proof: [[Proof of Matrix of an Inverse Operator]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Sec. 3D (978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1, stated over
  a general field `F` covering both `ℝ` and `ℂ`, for a finite-dimensional vector space `V` with
  basis `b : Module.Basis (Fin n) F V` and invertible operator `T : V ≃ₗ[F] V`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter4

open Matrix

/--
Establishes that for any invertible linear operator `T : V ≃ₗ[F] V` on a
finite-dimensional vector space `V` over a field `F` with basis
`b : Module.Basis (Fin n) F V`, the matrix of the inverse operator `T⁻¹` equals
the inverse of the matrix of `T`:
`M(T⁻¹) = (M(T))⁻¹`.
-/
theorem matrix_of_inverse_operator
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {n : ℕ}
    (b : Module.Basis (Fin n) F V)
    (T : V ≃ₗ[F] V) :
    LinearMap.toMatrix b b T.symm.toLinearMap =
      (LinearMap.toMatrix b b T.toLinearMap)⁻¹ := by
  -- Step 1: Operator inverse equations T T⁻¹ = I_V and T⁻¹ T = I_V
  have h_right_op : T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id := by
    ext v
    exact T.apply_symm_apply v
  have h_left_op : T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id := by
    ext v
    exact T.symm_apply_apply v
  -- Step 2: M(T) M(T⁻¹) = M(T T⁻¹) = M(I_V) = I_n
  have h_mul_right :
      LinearMap.toMatrix b b T.toLinearMap *
        LinearMap.toMatrix b b T.symm.toLinearMap = 1 := by
    calc
      LinearMap.toMatrix b b T.toLinearMap *
          LinearMap.toMatrix b b T.symm.toLinearMap
          = LinearMap.toMatrix b b (T.toLinearMap.comp T.symm.toLinearMap) :=
            (LinearMap.toMatrix_comp b b b T.toLinearMap T.symm.toLinearMap).symm
      _ = LinearMap.toMatrix b b LinearMap.id := by rw [h_right_op]
      _ = 1 := LinearMap.toMatrix_id b
  -- Step 3: M(T⁻¹) M(T) = M(T⁻¹ T) = M(I_V) = I_n
  have h_mul_left :
      LinearMap.toMatrix b b T.symm.toLinearMap *
        LinearMap.toMatrix b b T.toLinearMap = 1 := by
    calc
      LinearMap.toMatrix b b T.symm.toLinearMap *
          LinearMap.toMatrix b b T.toLinearMap
          = LinearMap.toMatrix b b (T.symm.toLinearMap.comp T.toLinearMap) :=
            (LinearMap.toMatrix_comp b b b T.symm.toLinearMap T.toLinearMap).symm
      _ = LinearMap.toMatrix b b LinearMap.id := by rw [h_left_op]
      _ = 1 := LinearMap.toMatrix_id b
  -- Step 4: By uniqueness of the matrix inverse, M(T⁻¹) = (M(T))⁻¹
  exact (Matrix.inv_eq_right_inv h_mul_right).symm

/--
Explicit witness for `n = 0`: the unique empty `0 × 0` matrices of `I_{0}` and
its inverse agree.
-/
theorem matrix_of_inverse_operator_zero
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (b : Module.Basis (Fin 0) F V)
    (T : V ≃ₗ[F] V) :
    LinearMap.toMatrix b b T.symm.toLinearMap =
      (LinearMap.toMatrix b b T.toLinearMap)⁻¹ :=
  matrix_of_inverse_operator b T

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.matrix_of_inverse_operator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_of_inverse_operator

end QuantBible.LinearAnalysis1.Module3.Chapter4
