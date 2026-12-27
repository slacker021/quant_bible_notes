-- Zone 1: Targeted Imports
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 4
# Target: Theorem: Matrix-Representation Isomorphism
# Markdown Proof: [[Proof of Matrix-Representation Isomorphism]]
# Primary Source:
  Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 3D, Theorem 3.60
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: The Markdown proof states the result for `𝔽 ∈ {ℝ, ℂ}` and
  finite-dimensional vector spaces `V, W` with fixed bases `v₁, ..., vₙ` and `w₁, ..., wₘ`
  (`n, m ≥ 1`, noting the degenerate boundary case `n = 0` or `m = 0`). The Lean formalization
  generalizes `𝔽` to an arbitrary `[Field F]` and uses `bV : Module.Basis (Fin n) F V` and
  `bW : Module.Basis (Fin m) F W` (which covers all `n, m : ℕ`). The non-degeneracy witness
  uses `n = m = 2`, `F = ℝ`, and `T(x₁, x₂) = (x₁ + x₂, x₂)`.
  Additional Lean-only technical typeclasses: None beyond `[Field F]`, `[AddCommGroup V]`,
  `[Module F V]`, `[AddCommGroup W]`, and `[Module F W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4

section MatrixRepresentationIsomorphism

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]
variable {W : Type*} [AddCommGroup W] [Module F W]
variable {n m : ℕ}

-- Zone 5: Primary Target Theorems
/--
Step 1 (Linearity of `ℳ`): `LinearMap.toMatrix bV bW` preserves addition and scalar
multiplication for all `S, T : V →ₗ[F] W` and `lam : F`.
-/
theorem matrix_rep_linearity
    (bV : Module.Basis (Fin n) F V)
    (bW : Module.Basis (Fin m) F W)
    (S T : V →ₗ[F] W)
    (lam : F) :
    LinearMap.toMatrix bV bW (S + T) =
        LinearMap.toMatrix bV bW S + LinearMap.toMatrix bV bW T ∧
      LinearMap.toMatrix bV bW (lam • T) =
        lam • LinearMap.toMatrix bV bW T := by
  exact ⟨(LinearMap.toMatrix bV bW).map_add S T, (LinearMap.toMatrix bV bW).map_smul lam T⟩

/--
Step 2 (Injectivity of `ℳ`): if `LinearMap.toMatrix bV bW T = 0`, then `T` agrees with `0`
on every basis vector `bV k`, so `T = 0`; hence `LinearMap.toMatrix bV bW` is injective.
-/
theorem matrix_rep_injective
    (bV : Module.Basis (Fin n) F V)
    (bW : Module.Basis (Fin m) F W) :
    Function.Injective (LinearMap.toMatrix bV bW) := by
  have h_ker : LinearMap.ker (LinearMap.toMatrix bV bW).toLinearMap = ⊥ := by
    ext T
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hT
      apply bV.ext
      intro k
      have h_repr : bW.repr (T (bV k)) = 0 := by
        ext j
        have hjk := congrFun (congrFun hT j) k
        simpa [LinearMap.toMatrix_apply] using hjk
      have h_zero : T (bV k) = 0 := by
        calc
          T (bV k) = ∑ j : Fin m, (bW.repr (T (bV k)) j) • bW j := (bW.sum_repr (T (bV k))).symm
          _ = ∑ j : Fin m, (0 : F) • bW j := by simp [h_repr]
          _ = 0 := by simp
      simpa using h_zero
    · intro hT
      subst hT
      exact (LinearMap.toMatrix bV bW).map_zero
  exact (LinearMap.ker_eq_bot).mp h_ker

/--
Step 3 (Surjectivity of `ℳ`): given any matrix `A : Matrix (Fin m) (Fin n) F`, constructing
`T := bV.constr F (fun k => ∑ j, A j k • bW j)` yields `LinearMap.toMatrix bV bW T = A`.
-/
theorem matrix_rep_surjective
    (bV : Module.Basis (Fin n) F V)
    (bW : Module.Basis (Fin m) F W) :
    Function.Surjective (LinearMap.toMatrix bV bW) := by
  intro A
  let y : Fin n → W := fun k => ∑ j : Fin m, A j k • bW j
  let T : V →ₗ[F] W := bV.constr F y
  refine ⟨T, ?_⟩
  ext j k
  have h_Tk : T (bV k) = ∑ i : Fin m, A i k • bW i := by
    simp [T, y]
  calc
    LinearMap.toMatrix bV bW T j k = bW.repr (T (bV k)) j := LinearMap.toMatrix_apply bV bW T j k
    _ = bW.repr (∑ i : Fin m, A i k • bW i) j := by rw [h_Tk]
    _ = (∑ i : Fin m, A i k • bW.repr (bW i)) j := by simp [map_sum, map_smul]
    _ = A j k := by simp [Module.Basis.repr_self, Finsupp.single_apply]

/--
Establishes the matrix-representation linear isomorphism
`(V →ₗ[F] W) ≃ₗ[F] Matrix (Fin m) (Fin n) F` induced by fixed bases `bV` and `bW`.
-/
noncomputable def matrix_representation_isomorphism
    (bV : Module.Basis (Fin n) F V)
    (bW : Module.Basis (Fin m) F W) :
    (V →ₗ[F] W) ≃ₗ[F] Matrix (Fin m) (Fin n) F :=
  LinearEquiv.ofBijective
    (LinearMap.toMatrix bV bW)
    ⟨matrix_rep_injective bV bW, matrix_rep_surjective bV bW⟩

end MatrixRepresentationIsomorphism

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies non-vacuity and non-degeneracy on `V = W = Fin 2 → ℝ` with standard bases:
the shear operator `T(x₁, x₂) = (x₁ + x₂, x₂)` maps to `!![1, 1; 0, 1]`.
-/
lemma matrix_representation_isomorphism_witness :
    let b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
    let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x i => if i = 0 then x 0 + x 1 else x 1
        map_add' := fun x y => by
          funext i
          fin_cases i
          · simp; ring
          · simp
        map_smul' := fun r x => by
          funext i
          fin_cases i
          · simp; ring
          · simp }
    let e := matrix_representation_isomorphism b b
    e T = Matrix.of (fun i j : Fin 2 => if i = 0 then (1 : ℝ) else if j = 1 then 1 else 0) ∧
      T ≠ 0 := by
  intro b T e
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e, matrix_representation_isomorphism, T, b]
  · intro h
    have h0 := congrFun (LinearMap.congr_fun h (fun i => if i = 0 then (1 : ℝ) else 0)) 0
    simp [T] at h0

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.matrix_rep_linearity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_rep_linearity

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.matrix_rep_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_rep_injective

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.matrix_rep_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_rep_surjective

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.matrix_representation_isomorphism' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_representation_isomorphism

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.matrix_representation_isomorphism_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_representation_isomorphism_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4
