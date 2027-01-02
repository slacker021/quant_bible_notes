import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Invertibility Criterion and Inverse Determinant Identity

Formalization of the invertibility criterion for linear operators on finite-dimensional
vector spaces (`T` is invertible iff `det T ≠ 0`), the inverse determinant identity
(`det(T⁻¹) = (det T)⁻¹`), the equivalent formulation for square matrices, and an
explicit non-vacuity witness on `ℝ²`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module9.Chapter3

section InvertibilityCriterionAndInverseDet

variable {𝔽 : Type*} [Field 𝔽]
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

/-- For an invertible linear operator `e : V ≃ₗ[𝔽] V`,
`det(e) * det(e⁻¹) = 1`. -/
theorem det_mul_det_inv_eq_one (e : V ≃ₗ[𝔽] V) :
    LinearMap.det e.toLinearMap * LinearMap.det e.symm.toLinearMap = 1 := by
  rw [← LinearMap.det_comp]
  have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
    ext x
    exact e.apply_symm_apply x
  rw [hcomp, LinearMap.det_id]

/-- An invertible linear operator has nonzero determinant. -/
theorem det_ne_zero_of_linearEquiv (e : V ≃ₗ[𝔽] V) :
    LinearMap.det e.toLinearMap ≠ 0 := by
  intro h0
  have h1 := det_mul_det_inv_eq_one e
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

/-- Inverse determinant identity for linear operators:
`det(e⁻¹) = (det e)⁻¹`. -/
theorem det_inv_eq_inv_det (e : V ≃ₗ[𝔽] V) :
    LinearMap.det e.symm.toLinearMap = (LinearMap.det e.toLinearMap)⁻¹ := by
  have hne : LinearMap.det e.toLinearMap ≠ 0 := det_ne_zero_of_linearEquiv e
  have h1 := det_mul_det_inv_eq_one e
  exact eq_inv_of_mul_eq_one_right h1

/-- If `T : V →ₗ[𝔽] V` is a unit in `Module.End 𝔽 V`, then `det T ≠ 0`. -/
theorem det_ne_zero_of_isUnit {T : V →ₗ[𝔽] V} (hT : IsUnit T) :
    LinearMap.det T ≠ 0 := by
  rcases hT with ⟨u, rfl⟩
  have h1 : LinearMap.det (u.val) * LinearMap.det (u.inv) = 1 := by
    rw [← LinearMap.det_comp]
    change LinearMap.det (u.val * u.inv) = 1
    rw [u.val_inv, Module.End.one_eq_id, LinearMap.det_id]
  intro h0
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

/-- On a finite-dimensional vector space, `T` is invertible (`IsUnit T`) iff `det T ≠ 0`. -/
theorem isUnit_iff_det_ne_zero [FiniteDimensional 𝔽 V] (T : V →ₗ[𝔽] V) :
    IsUnit T ↔ LinearMap.det T ≠ 0 := by
  let b := Module.finBasis 𝔽 V
  have h1 : IsUnit T ↔ IsUnit (LinearMap.toMatrix b b T) := by
    exact (MulEquiv.isUnit_map (LinearMap.toMatrixAlgEquiv b).toMulEquiv).symm
  rw [h1, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, LinearMap.det_toMatrix]

/-- On a finite-dimensional vector space, `T` is bijective iff `det T ≠ 0`. -/
theorem bijective_iff_det_ne_zero [FiniteDimensional 𝔽 V] (T : V →ₗ[𝔽] V) :
    Function.Bijective T ↔ LinearMap.det T ≠ 0 := by
  rw [← Module.End.isUnit_iff, isUnit_iff_det_ne_zero]

/-- If `det T ≠ 0`, then `T` is injective. -/
theorem injective_of_det_ne_zero [FiniteDimensional 𝔽 V] {T : V →ₗ[𝔽] V}
    (hdet : LinearMap.det T ≠ 0) :
    Function.Injective T :=
  ((bijective_iff_det_ne_zero T).mpr hdet).injective

/-- Equivalent formulation for square matrices: `A` is invertible iff `det A ≠ 0`. -/
theorem matrix_isUnit_iff_det_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝔽) :
    IsUnit A ↔ A.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Inverse determinant identity for square matrices: `det(A⁻¹) = (det A)⁻¹`. -/
theorem matrix_det_inv_eq_inv_det {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝔽) :
    A⁻¹.det = A.det⁻¹ := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

end InvertibilityCriterionAndInverseDet

section NonVacuityWitness

/-- Explicit 2-dimensional witness on `ℝ²`: `T(x₁, x₂) = (2x₁, 3x₂)` with
inverse `T⁻¹(x₁, x₂) = (x₁ / 2, x₂ / 3)`. -/
noncomputable def witnessInvEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x i := if i = 0 then 2 * x 0 else 3 * x 1
  invFun x i := if i = 0 then x 0 / 2 else x 1 / 3
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp <;> ring
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

theorem nonVacuityWitness_det_T :
    LinearMap.det witnessInvEquiv.toLinearMap = 6 := by
  let b := Pi.basisFun ℝ (Fin 2)
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b witnessInvEquiv.toLinearMap =
      Matrix.diagonal (fun i : Fin 2 => if i = 0 then (2 : ℝ) else 3) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessInvEquiv, b]
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_two]
  norm_num

theorem nonVacuityWitness_det_T_ne_zero :
    LinearMap.det witnessInvEquiv.toLinearMap ≠ 0 := by
  rw [nonVacuityWitness_det_T]
  norm_num

theorem nonVacuityWitness_det_T_inv :
    LinearMap.det witnessInvEquiv.symm.toLinearMap = (6 : ℝ)⁻¹ := by
  rw [det_inv_eq_inv_det, nonVacuityWitness_det_T]

theorem nonVacuityWitness_isUnit :
    IsUnit witnessInvEquiv.toLinearMap :=
  (isUnit_iff_det_ne_zero witnessInvEquiv.toLinearMap).mpr nonVacuityWitness_det_T_ne_zero

end NonVacuityWitness

end QuantBible.LinearAnalysis1.Module9.Chapter3
