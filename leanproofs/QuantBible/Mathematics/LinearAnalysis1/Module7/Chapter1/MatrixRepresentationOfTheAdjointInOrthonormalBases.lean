import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 1
# Target: Proposition: Matrix Representation of the Adjoint in Orthonormal Bases
# Markdown Proof: [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Thm. 7.9
  (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup]`,
  `[InnerProductSpace 𝕜]`, and `[FiniteDimensional 𝕜]` over `V` and `W`, together with
  finite index types `ι` and `κ` (`[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`,
  `[DecidableEq κ]`). Note that Mathlib uses conjugate-linearity in the first argument
  of the inner product, so `⟨f_j, T e_k⟩` corresponds to Axler's `⟨T e_k, f_j⟩`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1

open LinearMap Matrix
open scoped InnerProductSpace ComplexOrder

section MatrixRepresentation

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V W : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
variable [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

-- Zone 5: Primary Target Theorem
/--
Establishes that the matrix of the adjoint map `T* : W →ₗ[𝕜] V` with respect to
orthonormal bases `e` of `V` and `f` of `W` equals the conjugate transpose of the
matrix of `T : V →ₗ[𝕜] W` with respect to `e` and `f`.
-/
theorem matrix_representation_of_adjoint
    (T : V →ₗ[𝕜] W)
    (e : OrthonormalBasis ι 𝕜 V)
    (f : OrthonormalBasis κ 𝕜 W) :
    toMatrix f.toBasis e.toBasis (adjoint T) =
      (toMatrix e.toBasis f.toBasis T).conjTranspose := by
  ext k j
  -- Milestone 1: Express the (j, k)-entry of the matrix of T via the inner product.
  have h_entry_T :
      toMatrix e.toBasis f.toBasis T j k = ⟪f j, T (e k)⟫_𝕜 := by
    rw [toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    rfl
  -- Milestone 2: Express the (k, j)-entry of the matrix of T* via the inner product.
  have h_entry_adj :
      toMatrix f.toBasis e.toBasis (adjoint T) k j = ⟪e k, adjoint T (f j)⟫_𝕜 := by
    rw [toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    rfl
  -- Milestone 3: Identify the (k, j)-entry of M(T*) with the conjugate transpose entry.
  calc
    toMatrix f.toBasis e.toBasis (adjoint T) k j
        = ⟪e k, adjoint T (f j)⟫_𝕜 := h_entry_adj
    _ = ⟪T (e k), f j⟫_𝕜 := (adjoint_inner_right T (e k) (f j))
    _ = starRingEnd 𝕜 ⟪f j, T (e k)⟫_𝕜 := (inner_conj_symm (T (e k)) (f j)).symm
    _ = starRingEnd 𝕜 (toMatrix e.toBasis f.toBasis T j k) := by rw [h_entry_T]
    _ = (toMatrix e.toBasis f.toBasis T).conjTranspose k j := rfl

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the theorem applies to a concrete nonzero linear operator on `ℂ²`
with its standard orthonormal basis, matching the witness in the Markdown proof:
`A = [[i, 2], [3 - 4i, 0]]` and `A* = [[-i, 3 + 4i], [2, 0]]`.
-/
lemma matrix_representation_of_adjoint_witness :
    let e := EuclideanSpace.basisFun (Fin 2) ℂ
    ∃ (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      T ≠ 0 ∧
      toMatrix e.toBasis e.toBasis (adjoint T) =
        (toMatrix e.toBasis e.toBasis T).conjTranspose := by
  intro e
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    !![Complex.I, 2; 3 - 4 * Complex.I, 0]
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Matrix.toLin e.toBasis e.toBasis A
  refine ⟨T, ?_, matrix_representation_of_adjoint T e e⟩
  intro h_zero
  have h_mat : toMatrix e.toBasis e.toBasis T = 0 := by
    rw [h_zero, map_zero]
  have h_A : A = 0 := by
    simpa [T, LinearMap.toMatrix_toLin] using h_mat
  have h_entry : A 0 1 = 0 := by
    rw [h_A]
    rfl
  norm_num [A] at h_entry

end MatrixRepresentation

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.matrix_representation_of_adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_representation_of_adjoint

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.matrix_representation_of_adjoint_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_representation_of_adjoint_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1
