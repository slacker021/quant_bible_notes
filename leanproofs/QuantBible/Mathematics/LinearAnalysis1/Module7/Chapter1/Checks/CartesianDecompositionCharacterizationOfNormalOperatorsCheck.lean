import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.CartesianDecompositionCharacterizationOfNormalOperators

/-!
# Audit File for: CartesianDecompositionCharacterizationOfNormalOperators
# Markdown Proof: [[Proof of Cartesian Decomposition Characterization of Normal Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks

open scoped InnerProductSpace

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the commutativity premise `A * B = B * A` and exhibits concrete
-- self-adjoint `A` and skew-adjoint `B` on `ℝ²` such that `T = A + B` is not normal.
/--
Demonstrates that removing the commutativity requirement `A * B = B * A` permits
a decomposition `T = A + B` into self-adjoint `A` and skew-adjoint `B` for which
`T` fails to be normal.
-/
lemma cartesian_decomposition_commutativity_sensitivity_counterexample :
    ∃ (T A B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      LinearMap.adjoint A = A ∧
      LinearMap.adjoint B = -B ∧
      T = A + B ∧
      T * LinearMap.adjoint T ≠ LinearMap.adjoint T * T := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => e.symm ![x 0, -x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [e] <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [e] <;> ring }
  let B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => e.symm ![-x 1, x 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [e] <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [e] <;> ring }
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A + B
  have hA : LinearMap.adjoint A = A := by
    apply LinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [LinearMap.adjoint_inner_left]
    simp [A, e, EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead, Matrix.vecTail]
  have hB : LinearMap.adjoint B = -B := by
    apply LinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [LinearMap.adjoint_inner_left]
    simp [B, e, EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead, Matrix.vecTail]
  have h_not_normal : T * LinearMap.adjoint T ≠ LinearMap.adjoint T * T := by
    intro h_norm
    have hTstar : LinearMap.adjoint T = A - B := by
      simp [T, map_add, hA, hB, sub_eq_add_neg]
    have h_eval := congr_arg (fun f => f (e.symm ![1, 0]) 1) h_norm
    rw [hTstar] at h_eval
    simp [T, A, B, e] at h_eval
    norm_num at h_eval
  exact ⟨T, A, B, hA, hB, rfl, h_not_normal⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ (T * LinearMap.adjoint T = LinearMap.adjoint T * T ↔
        ∃ A B : V →ₗ[𝕜] V,
          LinearMap.adjoint A = A ∧
          LinearMap.adjoint B = -B ∧
          A * B = B * A ∧
          T = A + B) := by aesop)
  fail_if_success
    (have _ : ¬ (T * LinearMap.adjoint T = LinearMap.adjoint T * T ↔
        ∃ A B : V →ₗ[𝕜] V,
          LinearMap.adjoint A = A ∧
          LinearMap.adjoint B = -B ∧
          A * B = B * A ∧
          T = A + B) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks.cartesian_decomposition_commutativity_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cartesian_decomposition_commutativity_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks
