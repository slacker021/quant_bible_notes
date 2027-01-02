-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 3 - Determinants
# Target: Theorem: Determinant of Transpose, Dual, and Adjoint
# Markdown Proof:
  [[Proof of Determinant of Transpose, Dual, and Adjoint]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Part (a) proves `det (Aᵀ) = det A` for square matrices over a field `F`.
  Part (b) proves `det (T') = det T` for the dual operator `T.dualMap` on a
  finite-dimensional vector space `V` over `F` using a basis and its dual basis.
  Part (c) proves `det (T*) = star (det T)` for the adjoint operator `LinearMap.adjoint T`
  on a finite-dimensional inner product space `V` over `𝕜` (`[RCLike 𝕜]`, unifying `ℝ` and `ℂ`),
  using an orthonormal basis and the conjugate-transpose determinant identity.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

-- Zone 3: Main Theorems

/--
Part (a): Determinant of the matrix transpose.
For any `n × n` matrix `A` over a field `F`, `det (Aᵀ) = det A`.
-/
theorem determinant_of_transpose
    {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    A.transpose.det = A.det :=
  Matrix.det_transpose A

/--
Part (b): Determinant of the dual operator.
For any linear operator `T` on a finite-dimensional vector space `V` over a field `F`,
`det (T.dualMap) = det T`.
-/
theorem determinant_of_dual
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : V →ₗ[F] V) :
    LinearMap.det T.dualMap = LinearMap.det T := by
  let b := Module.finBasis F V
  rw [← LinearMap.det_toMatrix b.dualBasis T.dualMap,
    ← LinearMap.det_toMatrix b T]
  have hmat : LinearMap.toMatrix b.dualBasis b.dualBasis T.dualMap =
      (LinearMap.toMatrix b b T).transpose := by
    ext i j
    simp [LinearMap.toMatrix_apply, LinearMap.dualMap_apply]
  rw [hmat]
  exact Matrix.det_transpose (LinearMap.toMatrix b b T)

/--
Part (c): Determinant of the adjoint operator (over `RCLike 𝕜`, covering `ℝ` and `ℂ`).
For any linear operator `T` on a finite-dimensional inner product space `V` over `𝕜`,
`det (T*) = star (det T)`.
-/
theorem determinant_of_adjoint
    {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V) :
    LinearMap.det (LinearMap.adjoint T) = star (LinearMap.det T) := by
  let b := stdOrthonormalBasis 𝕜 V
  rw [← LinearMap.det_toMatrix b.toBasis (LinearMap.adjoint T),
    ← LinearMap.det_toMatrix b.toBasis T,
    LinearMap.toMatrix_adjoint b b T]
  exact Matrix.det_conjTranspose (LinearMap.toMatrix b.toBasis b.toBasis T)

-- Zone 4: Explicit Non-Vacuity Witness
/--
Explicit non-vacuity witness with `n = 2`, `A = [[i, 2], [0, 3]]` over `ℂ`:
`det A = 3i`, `det Aᵀ = 3i`, and `det Aᴴ = -3i = star (det A)`.
-/
theorem determinant_of_transpose_dual_adjoint_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 2; 0, 3]
    A.det = 3 * Complex.I ∧
      A.transpose.det = A.det ∧
      A.conjTranspose.det = star A.det := by
  intro A
  refine ⟨?_, ?_, ?_⟩
  · simp [A, Matrix.det_fin_two]; ring
  · exact determinant_of_transpose A
  · exact Matrix.det_conjTranspose A

-- Zone 5: Axiom Footprint Verification
/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.determinant_of_transpose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms determinant_of_transpose

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.determinant_of_dual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms determinant_of_dual

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.determinant_of_adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms determinant_of_adjoint

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.determinant_of_transpose_dual_adjoint_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms determinant_of_transpose_dual_adjoint_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3
