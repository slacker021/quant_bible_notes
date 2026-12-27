import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.ChangeOfBasisFormula

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module3.Chapter4.ChangeOfBasisFormula
# Markdown Proof: [[Proof of the Change-of-Basis Formula]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter4.Checks

open Matrix

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Reversing the conjugation order (writing `C * B * C⁻¹` instead of `C⁻¹ * B * C`)
-- fails on the explicit witness in `ℝ²`.
/--
Demonstrates that reversing the conjugation order in the change-of-basis formula
fails: there exist bases `u, v` of `ℝ²` and an operator `T` such that
`A ≠ C * B * C⁻¹`.
-/
lemma reversed_conjugation_order_counterexample :
    ∃ (u v : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ)) (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      let A := LinearMap.toMatrix u u T
      let B := LinearMap.toMatrix v v T
      let C := LinearMap.toMatrix u v (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
      A ≠ C * B * C⁻¹ := by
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
  refine ⟨u, v, T, ?_⟩
  intro A B C hEq
  have hC : LinearMap.toMatrix u v (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [u, v, LinearMap.toMatrix_apply, LinearMap.id_coe, id_eq,
        Module.Basis.map_apply, Pi.basisFun_repr, Pi.basisFun_apply];
       first
       | (change M.mulVec (Pi.single 0 1) 0 = 1; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
       | (change M.mulVec (Pi.single 1 1) 0 = 1; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
       | (change M.mulVec (Pi.single 0 1) 1 = 0; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
       | (change M.mulVec (Pi.single 1 1) 1 = 1; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]))
  have hD : LinearMap.toMatrix v u (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = N := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [u, v, LinearMap.toMatrix_apply, LinearMap.id_coe, id_eq,
        Module.Basis.map_repr, LinearEquiv.trans_apply, Pi.basisFun_repr, Pi.basisFun_apply];
       first
       | (change N.mulVec (Pi.single 0 1) 0 = 1; simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
       | (change N.mulVec (Pi.single 1 1) 0 = -1; simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
       | (change N.mulVec (Pi.single 0 1) 1 = 0; simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
       | (change N.mulVec (Pi.single 1 1) 1 = 1; simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two]))
  have hCinv : (LinearMap.toMatrix u v (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)))⁻¹ = N := by
    rw [(invertibility_change_of_basis_matrices u v).2.2.2.2.1, hD]
  have h01 := congr_fun (congr_fun hEq 0) 1
  dsimp only [A, B, C] at h01
  rw [hCinv, hC] at h01
  have hA01 : LinearMap.toMatrix u u T 0 1 = 0 := by
    simp only [u, v, LinearMap.toMatrix_apply, Module.Basis.map_apply,
      Module.Basis.map_repr, LinearEquiv.trans_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change N.mulVec (T (M.mulVec (Pi.single 1 1))) 0 = 0
    simp [M, N, T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  let Bmat : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 2]]
  have hB : LinearMap.toMatrix v v T = Bmat := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [v, T, Bmat]
  rw [hA01, hB] at h01
  have h_rhs : (M * Bmat * N) 0 1 = 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    simp only [M, Bmat, N]
    norm_num
  rw [h_rhs] at h01
  norm_num at h01

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {n : ℕ}
    (u v : Module.Basis (Fin n) F V)
    (T : V →ₗ[F] V) : True := by
  have _ := u
  have _ := v
  have _ := T
  fail_if_success
    (have _ : LinearMap.toMatrix u u T = LinearMap.toMatrix v v T := by aesop)
  fail_if_success
    (have _ : LinearMap.toMatrix u u T = LinearMap.toMatrix v v T := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.Checks.reversed_conjugation_order_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reversed_conjugation_order_counterexample

end QuantBible.LinearAnalysis1.Module3.Chapter4.Checks
