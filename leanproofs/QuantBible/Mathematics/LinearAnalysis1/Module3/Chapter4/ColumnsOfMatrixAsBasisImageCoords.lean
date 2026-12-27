module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 4 - Invertibility and Isomorphisms
# Target: Proposition: Columns of Matrix of a Linear Map as Basis Image Coordinates
# Markdown Proof: [[Proof of Columns of Matrix of a Linear Map as Basis Image Coordinates]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 3, Section 3D (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is parameterized by `[Field 𝔽]`, covering both `ℝ` and `ℂ`.
  The bases `v : Module.Basis (Fin n) 𝔽 V` and `w : Module.Basis (Fin m) 𝔽 W` encode
  the finite-dimensionality and fixed basis assumptions uniformly across all `n, m : ℕ`
  (including boundary cases `n = 0` and `m = 0`).
  Additional Lean-only technical typeclasses: None beyond `[AddCommGroup]` and `[Module 𝔽]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

public section

namespace QuantBible.LinearAnalysis1.Module3.Chapter4

-- Shared ambient scalar field and vector spaces
variable {𝔽 : Type*} [Field 𝔽]
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W]

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that for any linear map `T : V →ₗ[𝔽] W`, bases `v` of `V` and `w` of `W`,
and column index `k : Fin n`, the `k`-th column of `LinearMap.toMatrix v w T` (viewed
as an `m`-by-`1` column matrix) equals the coordinate matrix of `T (v k)` with respect
to `w`. Boundary case `m = 0` is handled uniformly by `Fin 0`.
-/
theorem columns_of_matrix_as_basis_image_coords
    (n m : ℕ)
    (v : Module.Basis (Fin n) 𝔽 V)
    (w : Module.Basis (Fin m) 𝔽 W)
    (T : V →ₗ[𝔽] W)
    (k : Fin n) :
    Matrix.of (fun j (_ : Fin 1) => LinearMap.toMatrix v w T j k) =
      Matrix.of (fun j (_ : Fin 1) => w.repr (T (v k)) j) := by
  ext j c
  fin_cases c
  -- Milestone 1: Unfold the `(j, k)` entry of `LinearMap.toMatrix v w T`.
  have h_lhs :
      (Matrix.of (fun j (_ : Fin 1) => LinearMap.toMatrix v w T j k)) j 0 =
        w.repr (T (v k)) j := by
    simp [LinearMap.toMatrix_apply]
  -- Milestone 2: Unfold the `j`-th entry of the coordinate column matrix of `T (v k)`.
  have h_rhs :
      (Matrix.of (fun j (_ : Fin 1) => w.repr (T (v k)) j)) j 0 =
        w.repr (T (v k)) j := rfl
  -- Milestone 3: Equate both entries via `calc`.
  calc
    (Matrix.of (fun j (_ : Fin 1) => LinearMap.toMatrix v w T j k)) j 0
        = w.repr (T (v k)) j := h_lhs
    _ = (Matrix.of (fun j (_ : Fin 1) => w.repr (T (v k)) j)) j 0 := h_rhs.symm

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `columns_of_matrix_as_basis_image_coords` are jointly
satisfiable by the explicit non-degenerate witness `T(x₁, x₂) = (x₁ + 3x₂, 2x₁ + 5x₂)`
on `ℝ²` with the standard basis and second column index `k = 1`, where
`M(T)_{·, 1} = (3, 5)ᵀ = M(T e₁)`.
-/
lemma columns_of_matrix_as_basis_image_coords_witness :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (k : Fin 2),
      let b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
      T ≠ 0 ∧
      LinearMap.toMatrix b b T 0 k = 3 ∧
      LinearMap.toMatrix b b T 1 k = 5 ∧
      Matrix.of (fun j (_ : Fin 1) => LinearMap.toMatrix b b T j k) =
        Matrix.of (fun j (_ : Fin 1) => b.repr (T (b k)) j) := by
  let b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i =>
        match i with
        | 0 => x 0 + 3 * x 1
        | 1 => 2 * x 0 + 5 * x 1
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp <;> ring }
  refine ⟨T, 1, ?_, ?_, ?_, columns_of_matrix_as_basis_image_coords 2 2 b b T 1⟩
  · intro hT
    have h0 := congrFun (LinearMap.congr_fun hT (b 1)) 0
    simp [T, b, Pi.basisFun_apply] at h0
  · simp [T]
  · simp [T]

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.columns_of_matrix_as_basis_image_coords' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms columns_of_matrix_as_basis_image_coords

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.columns_of_matrix_as_basis_image_coords_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms columns_of_matrix_as_basis_image_coords_witness

end QuantBible.LinearAnalysis1.Module3.Chapter4
