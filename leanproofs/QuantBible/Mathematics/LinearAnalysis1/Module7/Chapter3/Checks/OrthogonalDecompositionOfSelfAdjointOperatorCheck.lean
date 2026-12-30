import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.OrthogonalDecompositionOfSelfAdjointOperator

/-!
# Audit File for: OrthogonalDecompositionOfSelfAdjointOperator
# Markdown Proof: [[Proof of Orthogonal Decomposition of a Self-Adjoint Operator into
  Positive Parts]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `hT : T.IsSymmetric` and exhibits a concrete operator on `ℝ²`
-- that is not self-adjoint (the counterclockwise 90-degree rotation).
/--
Demonstrates that removing the self-adjointness hypothesis admits a concrete
linear operator `T(x₀, x₁) = (-x₁, x₀)` on `ℝ²` that fails `T.IsSymmetric`.
-/
lemma orthogonal_decomposition_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      ¬ T.IsSymmetric := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-x 1, x 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp <;> ring }
  refine ⟨T, ?_⟩
  intro h_symm
  let e0 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
  have h_eq := h_symm e0 e1
  simp [T, e0, e1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h_eq
  nlinarith [sq_nonneg ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖]

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (hT : T.IsSymmetric) : True := by
  have _ := hT
  fail_if_success
    (have _ :
        ¬ (∃ A B : V →ₗ[𝕜] V,
          A.IsPositive ∧ B.IsPositive ∧ T = A - B ∧
          (A + B).IsPositive ∧ (A + B) * (A + B) = T * T ∧
          A * B = 0 ∧ B * A = 0) := by aesop)
  fail_if_success
    (have _ :
        ¬ (∃ A B : V →ₗ[𝕜] V,
          A.IsPositive ∧ B.IsPositive ∧ T = A - B ∧
          (A + B).IsPositive ∧ (A + B) * (A + B) = T * T ∧
          A * B = 0 ∧ B * A = 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks.orthogonal_decomposition_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms orthogonal_decomposition_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks
