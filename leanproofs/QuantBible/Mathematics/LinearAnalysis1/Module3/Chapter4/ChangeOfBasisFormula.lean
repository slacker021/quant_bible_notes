-- Zone 1: Targeted Imports
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.InvertibilityChangeOfBasisMatrices

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 4
# Target: Change-of-Basis Formula
# Markdown Proof: [[Proof of the Change-of-Basis Formula]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, 3.84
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
over a field `F` and any linear operator `T : V →ₗ[F] V`, setting
`A = LinearMap.toMatrix u u T`, `B = LinearMap.toMatrix v v T`, and
`C = LinearMap.toMatrix u v LinearMap.id`, we have `A = C⁻¹ * B * C`.
-/
theorem change_of_basis_formula
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {n : ℕ}
    (u v : Module.Basis (Fin n) F V)
    (T : V →ₗ[F] V) :
    let A := LinearMap.toMatrix u u T
    let B := LinearMap.toMatrix v v T
    let C := LinearMap.toMatrix u v (LinearMap.id : V →ₗ[F] V)
    A = C⁻¹ * B * C := by
  classical
  dsimp only
  set A : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix u u T
  set B : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix v v T
  set C : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix u v (LinearMap.id : V →ₗ[F] V)
  set D : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix v u (LinearMap.id : V →ₗ[F] V)
  -- Milestone 1: Inverse of the change-of-basis matrix `C` equals `D`.
  have h_inv_C : C⁻¹ = D := (invertibility_change_of_basis_matrices u v).2.2.2.2.1
  -- Milestone 2: Factor `A` through the mixed-basis matrix `M(T, u, v)`.
  have h_step2 : A = C⁻¹ * LinearMap.toMatrix u v T := by
    calc
      A = LinearMap.toMatrix u u (LinearMap.id.comp T) := rfl
      _ = D * LinearMap.toMatrix u v T := by
            rw [LinearMap.toMatrix_comp u v u LinearMap.id T]
      _ = C⁻¹ * LinearMap.toMatrix u v T := by
            rw [h_inv_C]
  -- Milestone 3: Factor the mixed-basis matrix `M(T, u, v)` as `B * C`.
  have h_step3 : LinearMap.toMatrix u v T = B * C := by
    calc
      LinearMap.toMatrix u v T = LinearMap.toMatrix u v (T.comp LinearMap.id) := rfl
      _ = B * C := by
            rw [LinearMap.toMatrix_comp u v v T LinearMap.id]
  -- Milestone 4: Substitute Milestone 3 into Milestone 2 and reassociate.
  calc
    A = C⁻¹ * LinearMap.toMatrix u v T := h_step2
    _ = C⁻¹ * (B * C) := by rw [h_step3]
    _ = C⁻¹ * B * C := by rw [Matrix.mul_assoc]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Supplies an explicit witness in `ℝ²` with `T(x₁, x₂) = (x₁ + x₂, 2x₂)`,
the non-standard basis `u₁ = (1, 0)`, `u₂ = (1, 1)`, and the standard basis `v`,
certifying `A = C⁻¹ * B * C` with `A ≠ B`.
-/
lemma change_of_basis_formula_witness :
    ∃ (u v : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ)) (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      let A := LinearMap.toMatrix u u T
      let B := LinearMap.toMatrix v v T
      let C := LinearMap.toMatrix u v (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
      A = C⁻¹ * B * C ∧ A ≠ B := by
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
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x => ![x 0 + x 1, 2 * x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring }
  refine ⟨u, v, T, change_of_basis_formula u v T, ?_⟩
  intro hAB
  have h01 := congr_fun (congr_fun hAB 0) 1
  have hB01 : LinearMap.toMatrix v v T 0 1 = 1 := by
    simp [v, T]
  have hA01 : LinearMap.toMatrix u u T 0 1 = 0 := by
    simp only [u, v, LinearMap.toMatrix_apply, Module.Basis.map_apply,
      Module.Basis.map_repr, LinearEquiv.trans_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change N.mulVec (T (M.mulVec (Pi.single 1 1))) 0 = 0
    simp [M, N, T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  rw [hA01, hB01] at h01
  norm_num at h01

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.change_of_basis_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms change_of_basis_formula

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.change_of_basis_formula_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms change_of_basis_formula_witness

end QuantBible.LinearAnalysis1.Module3.Chapter4
