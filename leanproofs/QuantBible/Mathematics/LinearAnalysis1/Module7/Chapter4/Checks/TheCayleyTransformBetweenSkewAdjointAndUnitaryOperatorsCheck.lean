import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.TheCayleyTransformBetweenSkewAdjointAndUnitaryOperators

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.TheCayleyTransformBetweenSkewAdjointAndUnitaryOperators
# Markdown Proof: [[Proof of The Cayley Transform Between Skew-Adjoint and Unitary Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the "1 is not an eigenvalue" premise from Part 1: the identity operator
-- `T = 1` is unitary on `ℂ²`, yet `T - 1 = 0` is not invertible.
/--
Demonstrates that removing the hypothesis that `1` is not an eigenvalue of a
unitary operator admits the identity operator `T = I` on `ℂ²`, for which
`T - I = 0` is not invertible.
-/
lemma cayley_unitary_no_one_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      (∀ v, ‖T v‖ = ‖v‖) ∧
      ¬ Function.Injective (T - (1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))) := by
  refine ⟨1, fun _ => rfl, ?_⟩
  intro h_inj
  have h_eq : (1 - (1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)))
      (EuclideanSpace.single 0 (1 : ℂ)) =
      (1 - (1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))) 0 := by
    simp
  have h_zero := h_inj h_eq
  have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h_zero
  simp at this

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*}
    [NormedAddCommGroup V]
    [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V)
    (h_sa : LinearMap.adjoint T = T) : True := by
  have _ := h_sa
  fail_if_success
    (have _ : ¬ (∃ e : V ≃ₗ[ℂ] V, e.toLinearMap = T - Complex.I • 1) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ e : V ≃ₗ[ℂ] V, e.toLinearMap = T - Complex.I • 1) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks.cayley_unitary_no_one_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cayley_unitary_no_one_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks
