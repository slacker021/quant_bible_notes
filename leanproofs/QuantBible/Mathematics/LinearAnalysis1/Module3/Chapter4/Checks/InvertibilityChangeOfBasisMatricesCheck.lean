import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.InvertibilityChangeOfBasisMatrices

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module3.Chapter4.InvertibilityChangeOfBasisMatrices
# Markdown Proof: [[Proof of Invertibility of Change-of-Basis Matrices]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter4.Checks

open Matrix

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Replaces `LinearMap.id` with a non-invertible linear map (projection onto the first coordinate)
-- between equal bases, showing that the resulting matrix is not invertible.
/--
Demonstrates that for a non-identity linear map (a rank-1 projection on `ℝ²`),
its matrix representation with respect to the standard basis is not invertible.
-/
lemma non_identity_matrix_not_invertible_counterexample :
    let v : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
    let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x => ![x 0, 0]
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun r x => by ext i; fin_cases i <;> simp }
    ¬ IsUnit (LinearMap.toMatrix v v T) := by
  intro v T hUnit
  rcases hUnit with ⟨u, hu⟩
  have hmul : LinearMap.toMatrix v v T * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [← hu]
    exact u.mul_inv
  have h11 := congr_fun (congr_fun hmul 1) 1
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h11
  simp [v, T] at h11

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {n : ℕ}
    (u v : Module.Basis (Fin n) F V) : True := by
  have _ := u
  have _ := v
  fail_if_success
    (have _ : LinearMap.toMatrix u v (LinearMap.id : V →ₗ[F] V) ≠ 0 := by aesop)
  fail_if_success
    (have _ : LinearMap.toMatrix u v (LinearMap.id : V →ₗ[F] V) ≠ 0 := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.Checks.non_identity_matrix_not_invertible_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_identity_matrix_not_invertible_counterexample

end QuantBible.LinearAnalysis1.Module3.Chapter4.Checks
