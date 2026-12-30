import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.GroupStructureOfTheUnitaryGroup

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.GroupStructureOfTheUnitaryGroup
# Markdown Proof: [[Proof of Group Structure of the Unitary Group]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module7.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that non-unitary operators (e.g., the zero operator on ℝ²) fail the
-- inverse/unitary requirement, confirming that the unitary condition is essential.
/--
Exhibits a concrete linear operator on `ℝ²` (the zero operator) that is not unitary,
confirming that the full space `L(ℝ²)` does not satisfy the unitary group condition.
-/
lemma non_unitary_operator_counterexample :
    let V := EuclideanSpace ℝ (Fin 2)
    let U : Set (V →ₗ[ℝ] V) :=
      {S | LinearMap.adjoint S * S = 1 ∧ S * LinearMap.adjoint S = 1}
    ∃ S : V →ₗ[ℝ] V, S ∉ U := by
  intro V U
  refine ⟨0, ?_⟩
  intro h_mem
  have h_eq : (0 : V →ₗ[ℝ] V) = 1 := by
    have h1 := h_mem.1
    rw [map_zero, zero_mul] at h1
    exact h1
  have h_val := congrArg (fun (T : V →ₗ[ℝ] V) => (T (WithLp.toLp 2 ![1, 0])).ofLp 0) h_eq
  simp at h_val

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] : True := by
  fail_if_success
    (have _ : ¬ ((1 : V →ₗ[𝕜] V) ∈
      {S | LinearMap.adjoint S * S = 1 ∧ S * LinearMap.adjoint S = 1}) := by aesop)
  fail_if_success
    (have _ : ¬ ((1 : V →ₗ[𝕜] V) ∈
      {S | LinearMap.adjoint S * S = 1 ∧ S * LinearMap.adjoint S = 1}) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module7.Chapter4.Checks.non_unitary_operator_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_unitary_operator_counterexample

end QuantBible.LinearAnalysis1.Module7.Chapter4.Checks
