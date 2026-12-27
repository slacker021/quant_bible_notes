import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3, Chapter 3 - Matrices
# Target: Proposition 1 & Proposition 2: Linearity of Matrix Representation
# Markdown Proof: [[Proof of Linearity of Matrix Representation]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, 3.35 & 3.38
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from ℝ and ℂ to an arbitrary `[Field 𝔽]`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[AddCommGroup W]`, and `[Module 𝔽 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter3

section Proposition1

/--
Proposition 1 (Additivity of Matrix Representation):
For fixed finite bases `bV` of `V` and `bW` of `W` and linear maps `S, T : V →ₗ[𝔽] W`,
the matrix representation of `S + T` equals the sum of the matrix representations of `S` and `T`.
-/
theorem matrix_rep_add
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {W : Type*} [AddCommGroup W] [Module 𝔽 W]
    {n m : ℕ}
    (bV : Module.Basis (Fin n) 𝔽 V)
    (bW : Module.Basis (Fin m) 𝔽 W)
    (S T : V →ₗ[𝔽] W) :
    LinearMap.toMatrix bV bW (S + T) =
      LinearMap.toMatrix bV bW S + LinearMap.toMatrix bV bW T := by
  ext j k
  -- Milestone 1: Unfold the matrix entries in terms of basis coordinates of images.
  have h_C : LinearMap.toMatrix bV bW (S + T) j k = bW.repr ((S + T) (bV k)) j :=
    LinearMap.toMatrix_apply bV bW (S + T) j k
  have h_A : LinearMap.toMatrix bV bW S j k = bW.repr (S (bV k)) j :=
    LinearMap.toMatrix_apply bV bW S j k
  have h_B : LinearMap.toMatrix bV bW T j k = bW.repr (T (bV k)) j :=
    LinearMap.toMatrix_apply bV bW T j k
  -- Milestone 2: Use pointwise addition in L(V, W) and linearity of the coordinate map.
  calc
    LinearMap.toMatrix bV bW (S + T) j k
        = bW.repr ((S + T) (bV k)) j := h_C
    _   = bW.repr (S (bV k) + T (bV k)) j := rfl
    _   = (bW.repr (S (bV k)) + bW.repr (T (bV k))) j := by rw [map_add]
    _   = bW.repr (S (bV k)) j + bW.repr (T (bV k)) j := rfl
    _   = LinearMap.toMatrix bV bW S j k + LinearMap.toMatrix bV bW T j k := by
            rw [← h_A, ← h_B]
    _   = (LinearMap.toMatrix bV bW S + LinearMap.toMatrix bV bW T) j k := rfl

end Proposition1

section Proposition2

/--
Proposition 2 (Homogeneity of Matrix Representation):
For fixed finite bases `bV` of `V` and `bW` of `W`, a scalar `c : 𝔽`, and a linear map
`T : V →ₗ[𝔽] W`, the matrix representation of `c • T` equals `c` times the matrix
representation of `T`.
-/
theorem matrix_rep_smul
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {W : Type*} [AddCommGroup W] [Module 𝔽 W]
    {n m : ℕ}
    (bV : Module.Basis (Fin n) 𝔽 V)
    (bW : Module.Basis (Fin m) 𝔽 W)
    (c : 𝔽)
    (T : V →ₗ[𝔽] W) :
    LinearMap.toMatrix bV bW (c • T) =
      c • LinearMap.toMatrix bV bW T := by
  ext j k
  -- Milestone 1: Unfold the matrix entries in terms of basis coordinates of images.
  have h_D : LinearMap.toMatrix bV bW (c • T) j k = bW.repr ((c • T) (bV k)) j :=
    LinearMap.toMatrix_apply bV bW (c • T) j k
  have h_B : LinearMap.toMatrix bV bW T j k = bW.repr (T (bV k)) j :=
    LinearMap.toMatrix_apply bV bW T j k
  -- Milestone 2: Use pointwise scalar multiplication in L(V, W) and linearity of coordinates.
  calc
    LinearMap.toMatrix bV bW (c • T) j k
        = bW.repr ((c • T) (bV k)) j := h_D
    _   = bW.repr (c • T (bV k)) j := rfl
    _   = (c • bW.repr (T (bV k))) j := by rw [map_smul]
    _   = c * bW.repr (T (bV k)) j := rfl
    _   = c * LinearMap.toMatrix bV bW T j k := by rw [← h_B]
    _   = (c • LinearMap.toMatrix bV bW T) j k := rfl

end Proposition2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `matrix_rep_add` and `matrix_rep_smul` are jointly
satisfiable by a non-degenerate witness on `ℝ²` with the standard basis,
`S = id`, `T(x₁, x₂) = (x₁ + x₂, x₂)`, and `c = 2`.
-/
lemma linearity_of_matrix_rep_witness :
    ∃ (bV bW : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ))
      (S T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
      (c : ℝ),
      S ≠ 0 ∧ T ≠ 0 ∧ S ≠ T ∧ c ≠ 0 ∧
      LinearMap.toMatrix bV bW (S + T) =
        LinearMap.toMatrix bV bW S + LinearMap.toMatrix bV bW T ∧
      LinearMap.toMatrix bV bW (c • T) =
        c • LinearMap.toMatrix bV bW T := by
  let b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  let S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.id
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x => ![x 0 + x 1, x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp; ring
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp; ring }
  refine ⟨b, b, S, T, (2 : ℝ), ?_, ?_, ?_, by norm_num,
    matrix_rep_add b b S T, matrix_rep_smul b b (2 : ℝ) T⟩
  · intro hS
    have h0 := congr_arg (fun f => f ![1, 0] 0) hS
    simp [S] at h0
  · intro hT
    have h0 := congr_arg (fun f => f ![1, 0] 0) hT
    simp [T] at h0
  · intro hST
    have h0 := congr_arg (fun f => f ![0, 1] 0) hST
    simp [S, T] at h0

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter3.matrix_rep_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms matrix_rep_add

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter3.matrix_rep_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms matrix_rep_smul

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter3.linearity_of_matrix_rep_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearity_of_matrix_rep_witness

end QuantBible.LinearAnalysis1.Module3.Chapter3
