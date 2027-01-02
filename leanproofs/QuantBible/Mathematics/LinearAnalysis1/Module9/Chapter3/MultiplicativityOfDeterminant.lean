-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 3 - Determinants of Operators and Matrices
# Target: Theorem: Multiplicativity of the Determinant for Operators and Matrices
# Markdown Proof:
  [[Proof of Multiplicativity of the Determinant for Operators and Matrices]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `F` generalizes `ℝ` and `ℂ` with `[Field F]`.
  For operators, `V` is a finite-dimensional vector space over `F` and `S, T : V →ₗ[F] V`.
  For matrices, `m : ℕ` with `1 ≤ m` (in fact valid for all `m : ℕ`) and
  `A, B : Matrix (Fin m) (Fin m) F`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`,
  `[Module.Finite F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

-- Zone 3: Multiplicativity for Linear Operators
/--
Multiplicativity of the determinant for linear operators:
For any field `F`, finite-dimensional vector space `V` over `F`, and linear operators
`S, T : V →ₗ[F] V`, we have `LinearMap.det (S.comp T) = LinearMap.det S * LinearMap.det T`.
-/
theorem operator_det_mul
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (S T : V →ₗ[F] V) :
    LinearMap.det (S.comp T) = LinearMap.det S * LinearMap.det T :=
  LinearMap.det_comp S T

-- Zone 4: Multiplicativity for Square Matrices
/--
Multiplicativity of the determinant for square matrices:
Let `F` be a field, `m : ℕ`, and `A, B : Matrix (Fin m) (Fin m) F`.
Using the standard-basis operators `S_A = Matrix.toLin' A` and `T_B = Matrix.toLin' B` on
`Fin m → F`, operator multiplicativity yields `(A * B).det = A.det * B.det`.
-/
theorem matrix_det_mul
    {F : Type*} [Field F]
    {m : ℕ} (A B : Matrix (Fin m) (Fin m) F) :
    (A * B).det = A.det * B.det := by
  let e : Module.Basis (Fin m) F (Fin m → F) := Pi.basisFun F (Fin m)
  let S_A : (Fin m → F) →ₗ[F] (Fin m → F) := Matrix.toLin' A
  let T_B : (Fin m → F) →ₗ[F] (Fin m → F) := Matrix.toLin' B
  have hS : LinearMap.toMatrix e e S_A = A := by simp [S_A, e]
  have hT : LinearMap.toMatrix e e T_B = B := by simp [T_B, e]
  have hcomp : LinearMap.toMatrix e e (S_A.comp T_B) = A * B := by
    rw [LinearMap.toMatrix_comp e e e S_A T_B, hS, hT]
  calc
    (A * B).det = (LinearMap.toMatrix e e (S_A.comp T_B)).det := by rw [hcomp]
    _ = LinearMap.det (S_A.comp T_B) := LinearMap.det_toMatrix e (S_A.comp T_B)
    _ = LinearMap.det S_A * LinearMap.det T_B := operator_det_mul S_A T_B
    _ = (LinearMap.toMatrix e e S_A).det * (LinearMap.toMatrix e e T_B).det := by
      rw [LinearMap.det_toMatrix e S_A, LinearMap.det_toMatrix e T_B]
    _ = A.det * B.det := by rw [hS, hT]

-- Zone 5: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Explicit non-vacuity witness on `V = ℝ²` (`n = m = 2`):
`A = !![1, 2; 0, 3]`, `B = !![4, 0; 1, 2]`, `A * B = !![6, 4; 3, 6]`,
`A.det = 3`, `B.det = 8`, and `(A * B).det = 24 = 3 * 8 = A.det * B.det`.
-/
lemma multiplicativity_of_determinant_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 2; 0, 3]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![(4 : ℝ), 0; 1, 2]
    A * B = !![(6 : ℝ), 4; 3, 6] ∧
      A.det = 3 ∧
      B.det = 8 ∧
      (A * B).det = 24 ∧
      (A * B).det = A.det * B.det := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, matrix_det_mul _ _⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.det_fin_two]; norm_num
  · rw [Matrix.det_fin_two]; norm_num
  · rw [matrix_det_mul, Matrix.det_fin_two, Matrix.det_fin_two]; norm_num

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

-- Zone 6: Axiom Audit
section AxiomAudit
open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.operator_det_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_det_mul
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.matrix_det_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_det_mul
end AxiomAudit
