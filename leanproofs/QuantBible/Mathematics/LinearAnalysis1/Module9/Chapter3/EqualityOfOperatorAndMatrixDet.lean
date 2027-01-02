-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 3 - Determinants of Operators and Matrices
# Target: Theorem: Equality of Operator Determinant and Matrix Determinant
# Markdown Proof:
  [[Proof of Equality of Operator Determinant and Matrix Determinant]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `F` generalizes `ℝ` and `ℂ` with `[Field F]`.
  `V` is a finite-dimensional vector space over `F` with basis `e : Module.Basis (Fin n) F V`,
  and `T : V →ₗ[F] V` is a linear operator on `V`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

-- Zone 3: Coordinate Isomorphism Helpers
/--
Given a basis `e : Module.Basis (Fin n) F V`, the coordinate isomorphism
`S : (Fin n → F) ≃ₗ[F] V` maps each standard basis vector `f_k` to `e_k`,
so its matrix with respect to `(f, e)` is the identity matrix `I_n`.
-/
lemma matrix_coordIso_eq_one
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {n : ℕ} (e : Module.Basis (Fin n) F V) :
    LinearMap.toMatrix (Pi.basisFun F (Fin n)) e e.equivFun.symm.toLinearMap = 1 := by
  ext i j
  simp [LinearMap.toMatrix_apply, Matrix.one_apply, Pi.basisFun_apply, Finsupp.single_apply,
    eq_comm]

/--
The inverse coordinate isomorphism `S⁻¹ : V ≃ₗ[F] (Fin n → F)` maps each `e_k` to `f_k`,
so its matrix with respect to `(e, f)` is the identity matrix `I_n`.
-/
lemma matrix_coordIso_symm_eq_one
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {n : ℕ} (e : Module.Basis (Fin n) F V) :
    LinearMap.toMatrix e (Pi.basisFun F (Fin n)) e.equivFun.toLinearMap = 1 := by
  ext i j
  simp [LinearMap.toMatrix_apply, Matrix.one_apply, Pi.basisFun_repr, Finsupp.single_apply,
    eq_comm]

/--
Step (1): Conjugating `T : V →ₗ[F] V` by the coordinate isomorphism `S = e.equivFun.symm`
preserves its matrix representation:
`M(S⁻¹ ∘ T ∘ S, f) = M(T, e)`.
-/
lemma matrix_conj_coordIso_eq
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {n : ℕ} (e : Module.Basis (Fin n) F V) (T : V →ₗ[F] V) :
    LinearMap.toMatrix (Pi.basisFun F (Fin n)) (Pi.basisFun F (Fin n))
        (e.equivFun.toLinearMap.comp (T.comp e.equivFun.symm.toLinearMap)) =
      LinearMap.toMatrix e e T := by
  rw [LinearMap.toMatrix_comp _ e _, LinearMap.toMatrix_comp _ e _]
  rw [matrix_coordIso_symm_eq_one e, matrix_coordIso_eq_one e]
  simp

-- Zone 4: Primary Target Theorem (Equality of Operator Determinant and Matrix Determinant)
/--
Let `F` be a field, `V` a finite-dimensional vector space over `F` with basis
`e : Module.Basis (Fin n) F V`, and `T : V →ₗ[F] V` a linear operator. Then the operator
determinant of `T` equals the determinant of its matrix representation with respect to `e`:
`LinearMap.det T = (LinearMap.toMatrix e e T).det`.
-/
theorem equality_of_operator_and_matrix_det
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {n : ℕ} (e : Module.Basis (Fin n) F V) (T : V →ₗ[F] V) :
    LinearMap.det T = (LinearMap.toMatrix e e T).det := by
  have h_sim :
      LinearMap.det T =
        LinearMap.det (e.equivFun.toLinearMap.comp (T.comp e.equivFun.symm.toLinearMap)) := by
    rw [LinearMap.det_conj T e.equivFun]
  rw [h_sim, ← LinearMap.det_toMatrix (Pi.basisFun F (Fin n))]
  rw [matrix_conj_coordIso_eq e T]

-- Zone 5: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Explicit non-vacuity witness on `V = Fin 2 → ℝ` (modeling `P₁(ℝ)` with basis `(1, x)`):
for the operator `T(a, b) = (a + b, b)` corresponding to `p ↦ p + p'`,
its matrix in the standard basis is `!![1, 1; 0, 1]`, and both `LinearMap.det T` and
`(LinearMap.toMatrix e e T).det` equal `1`.
-/
lemma equality_of_operator_and_matrix_det_witness :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2)) T =
        !![(1 : ℝ), 1; 0, 1] ∧
      LinearMap.det T = 1 ∧
      (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2)) T).det = 1 ∧
      LinearMap.det T =
        (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2)) T).det := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; 0, 1]
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' A
  let e : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  have hmat : LinearMap.toMatrix e e T = A := by
    simp [T, e]
  have hdetA : A.det = 1 := by
    rw [Matrix.det_fin_two]
    norm_num [A]
  refine ⟨T, hmat, ?_, ?_, equality_of_operator_and_matrix_det e T⟩
  · rw [equality_of_operator_and_matrix_det e T, hmat, hdetA]
  · rw [hmat, hdetA]

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

-- Zone 6: Axiom Audit
section AxiomAudit
open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.equality_of_operator_and_matrix_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equality_of_operator_and_matrix_det
end AxiomAudit
