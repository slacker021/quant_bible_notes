-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 6 - Duality
# Target: Proposition: The Matrix of the Dual Map Is the Transpose
# Markdown Proof: [[Proof that the Matrix of the Dual Map Is the Transpose]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Thm 3.133
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[AddCommGroup W]`, `[Module 𝔽 W]`. The dual spaces `Module.Dual 𝔽 V` and `Module.Dual 𝔽 W`
  and the dual map `T.dualMap` correspond directly to `V'`, `W'`, and `T'`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

open Matrix Module

-- Zone 5: Primary Target Theorem
/--
Let `𝔽` be a field, let `V` and `W` be finite-dimensional vector spaces over `𝔽` with bases
`bV` indexed by `Fin n` and `bW` indexed by `Fin m`, and let `T : V →ₗ[𝔽] W` be a linear map.
Then the matrix of the dual map `T.dualMap : W' →ₗ[𝔽] V'` with respect to the dual bases
`bW.dualBasis` and `bV.dualBasis` is the transpose of the matrix of `T` with respect to `bV`
and `bW`.
-/
theorem matrix_of_dual_map_is_transpose
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {W : Type*} [AddCommGroup W] [Module 𝔽 W]
    {n m : ℕ}
    (bV : Basis (Fin n) 𝔽 V)
    (bW : Basis (Fin m) 𝔽 W)
    (T : V →ₗ[𝔽] W) :
    LinearMap.toMatrix bW.dualBasis bV.dualBasis T.dualMap =
      (LinearMap.toMatrix bV bW T)ᵀ := by
  ext k j
  set A : Matrix (Fin m) (Fin n) 𝔽 := LinearMap.toMatrix bV bW T
  set C : Matrix (Fin n) (Fin m) 𝔽 := LinearMap.toMatrix bW.dualBasis bV.dualBasis T.dualMap
  -- Milestone 1: Evaluation via C = M(T')
  have h_via_C : (bW.dualBasis j) (T (bV k)) = C k j := by
    calc
      (bW.dualBasis j) (T (bV k))
          = (T.dualMap (bW.dualBasis j)) (bV k) := rfl
      _ = (∑ r : Fin n, C r j • bV.dualBasis r) (bV k) := by
            rw [← bV.dualBasis.sum_repr (T.dualMap (bW.dualBasis j))]
            simp [C, LinearMap.toMatrix_apply]
      _ = ∑ r : Fin n, C r j * (bV.dualBasis r) (bV k) := by
            simp [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = C k j := by
            simp [Finsupp.single_apply]
  -- Milestone 2: Evaluation via A = M(T)
  have h_via_A : (bW.dualBasis j) (T (bV k)) = A j k := by
    calc
      (bW.dualBasis j) (T (bV k))
          = (bW.dualBasis j) (∑ r : Fin m, A r k • bW r) := by
            rw [← bW.sum_repr (T (bV k))]
            simp [A, LinearMap.toMatrix_apply]
      _ = ∑ r : Fin m, A r k * (bW.dualBasis j) (bW r) := by
            simp [map_sum, map_smul, smul_eq_mul]
      _ = A j k := by
            simp [Finsupp.single_apply]
  -- Milestone 3: Equate the two evaluations and match the transpose entry
  calc
    C k j = (bW.dualBasis j) (T (bV k)) := h_via_C.symm
    _ = A j k := h_via_A
    _ = Aᵀ k j := rfl

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `matrix_of_dual_map_is_transpose` are jointly satisfiable
by a non-degenerate linear map on `ℝ²` with standard bases:
`T(x₁, x₂) = (x₁ + 2x₂, 3x₁ + 4x₂)`, whose matrix is `!![1, 2; 3, 4]` and whose dual map's
matrix is `!![1, 3; 2, 4]`.
-/
lemma matrix_of_dual_map_is_transpose_witness :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      let b := Pi.basisFun ℝ (Fin 2)
      LinearMap.toMatrix b b T = !![(1 : ℝ), 2; 3, 4] ∧
      LinearMap.toMatrix b.dualBasis b.dualBasis T.dualMap = !![(1 : ℝ), 3; 2, 4] := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 2; 3, 4]
  let b := Pi.basisFun ℝ (Fin 2)
  refine ⟨Matrix.toLin b b A, ?_, ?_⟩
  · simp only [b, LinearMap.toMatrix_toLin]
    rfl
  · rw [matrix_of_dual_map_is_transpose b b (Matrix.toLin b b A)]
    simp only [LinearMap.toMatrix_toLin]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.matrix_of_dual_map_is_transpose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_of_dual_map_is_transpose

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.matrix_of_dual_map_is_transpose_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_of_dual_map_is_transpose_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6
