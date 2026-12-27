-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 4
# Target: Invertibility of Change-of-Basis Matrices
# Markdown Proof: [[Proof of Invertibility of Change-of-Basis Matrices]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, 3.66 / 3.74
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalizing the scalar field from ℝ or ℂ to an arbitrary field F.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter4

open Matrix

-- Zone 5: Primary Target Theorem
/--
For any two finite bases `u` and `v` of an `n`-dimensional vector space `V`
over a field `F`, the change-of-basis matrices
`C = LinearMap.toMatrix u v LinearMap.id` and
`D = LinearMap.toMatrix v u LinearMap.id` satisfy `D * C = 1` and `C * D = 1`.
Consequently, both `C` and `D` are invertible and each is the inverse of the other.
-/
theorem invertibility_change_of_basis_matrices
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {n : ℕ}
    (u v : Module.Basis (Fin n) F V) :
    let C := LinearMap.toMatrix u v (LinearMap.id : V →ₗ[F] V)
    let D := LinearMap.toMatrix v u (LinearMap.id : V →ₗ[F] V)
    D * C = 1 ∧ C * D = 1 ∧ IsUnit C ∧ IsUnit D ∧ C⁻¹ = D ∧ D⁻¹ = C := by
  classical
  dsimp only
  set C : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix u v (LinearMap.id : V →ₗ[F] V)
  set D : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix v u (LinearMap.id : V →ₗ[F] V)
  -- Milestone 1: Matrix of the identity operator with equal bases equals `1`.
  have h_id_u : LinearMap.toMatrix u u (LinearMap.id : V →ₗ[F] V) = 1 :=
    LinearMap.toMatrix_id u
  have h_id_v : LinearMap.toMatrix v v (LinearMap.id : V →ₗ[F] V) = 1 :=
    LinearMap.toMatrix_id v
  -- Milestone 2: `D * C = 1` via composition of `I_V` with itself.
  have h_DC : D * C = 1 := by
    calc
      D * C = LinearMap.toMatrix v u LinearMap.id * LinearMap.toMatrix u v LinearMap.id := rfl
      _ = LinearMap.toMatrix u u (LinearMap.id.comp LinearMap.id) := by
            rw [← LinearMap.toMatrix_comp u v u LinearMap.id LinearMap.id]
      _ = LinearMap.toMatrix u u LinearMap.id := rfl
      _ = 1 := h_id_u
  -- Milestone 3: `C * D = 1` via the symmetric calculation.
  have h_CD : C * D = 1 := by
    calc
      C * D = LinearMap.toMatrix u v LinearMap.id * LinearMap.toMatrix v u LinearMap.id := rfl
      _ = LinearMap.toMatrix v v (LinearMap.id.comp LinearMap.id) := by
            rw [← LinearMap.toMatrix_comp v u v LinearMap.id LinearMap.id]
      _ = LinearMap.toMatrix v v LinearMap.id := rfl
      _ = 1 := h_id_v
  -- Milestone 4: Deduce invertibility and inverse identities.
  have h_unit_C : IsUnit C := by
    refine ⟨⟨C, D, h_CD, h_DC⟩, rfl⟩
  have h_unit_D : IsUnit D := by
    refine ⟨⟨D, C, h_DC, h_CD⟩, rfl⟩
  have h_inv_C : C⁻¹ = D := by
    exact Matrix.inv_eq_right_inv h_CD
  have h_inv_D : D⁻¹ = C := by
    exact Matrix.inv_eq_right_inv h_DC
  exact ⟨h_DC, h_CD, h_unit_C, h_unit_D, h_inv_C, h_inv_D⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Supplies an explicit witness in `ℝ²` with the standard basis `v` and the
non-standard basis `u₁ = (1, 0)`, `u₂ = (1, 1)`, showing that the two
change-of-basis matrices are distinct from each other and multiply to `1` in
both orders.
-/
lemma invertibility_change_of_basis_matrices_witness :
    ∃ (u v : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ)),
      let C := LinearMap.toMatrix u v (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
      let D := LinearMap.toMatrix v u (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
      D * C = 1 ∧ C * D = 1 ∧ C ≠ D := by
  let v : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  let M : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
  let N : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -1], ![0, 1]]
  have hMN : M * N = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply] <;> simp [M, N, Fin.sum_univ_two]
  have hNM : N * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply] <;> simp [M, N, Fin.sum_univ_two]
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toLinearMap := Matrix.mulVecLin M
      invFun := Matrix.mulVecLin N
      left_inv := fun x => by
        change (Matrix.mulVecLin N).comp (Matrix.mulVecLin M) x = x
        rw [← Matrix.mulVecLin_mul, hNM, Matrix.mulVecLin_one]
        rfl
      right_inv := fun x => by
        change (Matrix.mulVecLin M).comp (Matrix.mulVecLin N) x = x
        rw [← Matrix.mulVecLin_mul, hMN, Matrix.mulVecLin_one]
        rfl }
  let u : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := v.map e
  refine ⟨u, v, ?_, ?_, ?_⟩
  · exact (invertibility_change_of_basis_matrices u v).1
  · exact (invertibility_change_of_basis_matrices u v).2.1
  · intro hCD
    have h01 := congr_fun (congr_fun hCD 0) 1
    have hC01 : LinearMap.toMatrix u v (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) 0 1 = 1 := by
      simp only [u, v, LinearMap.toMatrix_apply, LinearMap.id_coe, id_eq,
        Module.Basis.map_apply, Pi.basisFun_repr, Pi.basisFun_apply]
      change M.mulVec (Pi.single 1 1) 0 = 1
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hD01 : LinearMap.toMatrix v u (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) 0 1 = -1 := by
      simp only [u, v, LinearMap.toMatrix_apply, LinearMap.id_coe, id_eq,
        Module.Basis.map_repr, LinearEquiv.trans_apply, Pi.basisFun_repr, Pi.basisFun_apply]
      change N.mulVec (Pi.single 1 1) 0 = -1
      simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hC01, hD01] at h01
    norm_num at h01

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.invertibility_change_of_basis_matrices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invertibility_change_of_basis_matrices

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.invertibility_change_of_basis_matrices_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invertibility_change_of_basis_matrices_witness

end QuantBible.LinearAnalysis1.Module3.Chapter4
