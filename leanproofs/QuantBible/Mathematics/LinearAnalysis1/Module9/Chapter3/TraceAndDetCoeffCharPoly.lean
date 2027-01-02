-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 3 - Determinants
# Target: Proposition: Trace and Determinant Coefficients of the Characteristic Polynomial
# Markdown Proof:
  [[Proof of Trace and Determinant Coefficients of the Characteristic Polynomial]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The theorem holds over any field `F` (in particular `ℝ` and `ℂ`), for any finite-dimensional
  nonzero `F`-vector space `V` with `n := Module.finrank F V ≥ 1` and linear operator
  `T : V →ₗ[F] V`. We establish the constant term `(-1)^n * det T`, the leading coefficient `1`,
  and the `z^(n-1)` coefficient `-trace T` of `T.charpoly`, together with the evaluation identity
  `T.charpoly.eval z = LinearMap.det (z • LinearMap.id - T)`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

open Polynomial

-- Zone 5: Primary Target Theorems
/--
For every `z : F`, evaluating `T.charpoly` at `z` equals `LinearMap.det (z • LinearMap.id - T)`.
-/
theorem charpoly_eval_eq_det_sub
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : V →ₗ[F] V) (z : F) :
    T.charpoly.eval z = LinearMap.det (z • LinearMap.id - T) := by
  let b := Module.finBasis F V
  rw [← LinearMap.det_toMatrix b, map_sub, map_smul, LinearMap.toMatrix_id]
  rw [← LinearMap.charpoly_toMatrix T b, Matrix.eval_charpoly]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.scalar_apply]

/--
Let `V` be a finite-dimensional nonzero vector space over a field `F` with
`n := Module.finrank F V ≥ 1`, and let `T : V →ₗ[F] V` be a linear operator.
Then the characteristic polynomial `T.charpoly` has:
1. leading coefficient `1` (at degree `n`),
2. `z ^ (n - 1)` coefficient equal to `-LinearMap.trace F V T`, and
3. constant term equal to `(-1) ^ n * LinearMap.det T`.
-/
theorem trace_and_det_coeff_charpoly
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hpos : 0 < Module.finrank F V)
    (T : V →ₗ[F] V) :
    T.charpoly.coeff (Module.finrank F V) = 1 ∧
      T.charpoly.coeff (Module.finrank F V - 1) = -LinearMap.trace F V T ∧
      T.charpoly.coeff 0 = (-1) ^ Module.finrank F V * LinearMap.det T := by
  let b := Module.finBasis F V
  let A := LinearMap.toMatrix b b T
  have hcp : T.charpoly = A.charpoly := (LinearMap.charpoly_toMatrix T b).symm
  have : Nonempty (Fin (Module.finrank F V)) := ⟨⟨0, hpos⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Leading coefficient is `1`
    have hdeg : T.charpoly.natDegree = Module.finrank F V := LinearMap.charpoly_natDegree T
    rw [← hdeg]
    exact (LinearMap.charpoly_monic T).leadingCoeff
  · -- Coefficient of `z ^ (n - 1)` is `-trace T`
    rw [hcp]
    have htr : LinearMap.trace F V T = A.trace := LinearMap.trace_eq_matrix_trace F b T
    rw [htr]
    rw [Matrix.trace_eq_neg_charpoly_coeff]
    simp
  · -- Constant term is `(-1) ^ n * det T`
    rw [coeff_zero_eq_eval_zero, charpoly_eval_eq_det_sub]
    simp only [zero_smul, zero_sub]
    rw [show -T = (-1 : F) • T by simp, LinearMap.det_smul]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies the non-vacuity witness `V = ℝ²` (`Fin 2 → ℝ`) with `T₀(x₁, x₂) = (2 x₁ + x₂, 3 x₂)`:
`trace T₀ = 5`, `det T₀ = 6`, and `det (z I - T₀) = z² - 5 z + 6`.
-/
lemma trace_and_det_coeff_charpoly_witness (z : ℝ) :
    let T₀ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun v => ![2 * v 0 + v 1, 3 * v 1]
        map_add' := by
          intro x y; ext i; fin_cases i <;> simp <;> ring
        map_smul' := by
          intro c x; ext i; fin_cases i <;> simp <;> ring }
    LinearMap.trace ℝ (Fin 2 → ℝ) T₀ = 5 ∧
      LinearMap.det T₀ = 6 ∧
      LinearMap.det (z • LinearMap.id - T₀) = z ^ 2 - 5 * z + 6 := by
  intro T₀
  let b := Pi.basisFun ℝ (Fin 2)
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearMap.trace_eq_matrix_trace ℝ b T₀, Matrix.trace, Fin.sum_univ_two]
    simp [T₀, b]
    norm_num
  · rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp [T₀, b]
    norm_num
  · rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp [T₀, b]
    ring

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

-- Zone 7: Axiom Audit
section AxiomAudit
open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.trace_and_det_coeff_charpoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_and_det_coeff_charpoly
end AxiomAudit
