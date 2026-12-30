import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.StructuralPropertiesOfTheGramOperator

/-!
# Audit File for: Module7.Chapter5.StructuralPropertiesOfTheGramOperator
# Markdown Proof: [[Proof of Structural Properties of the Gram Operator]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks

open scoped InnerProductSpace

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that replacing the Gram operator `T* T` with a general linear operator `S`
-- (dropping the Gram structure) fails positivity on a concrete finite-dimensional space.
/--
Exhibits a concrete operator `S = -id` on `EuclideanSpace ℝ (Fin 1)` that is not positive,
showing that the conclusion of `structural_properties_of_the_gram_operator` depends
essentially on the Gram form `T.adjoint ∘ₗ T`.
-/
lemma structural_properties_of_the_gram_operator_sensitivity_counterexample :
    ∃ (S : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)),
      ¬ S.IsPositive := by
  refine ⟨-LinearMap.id, ?_⟩
  intro h_pos
  let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => 1)
  have h_nonneg : 0 ≤ RCLike.re ⟪(-(LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _)) e0, e0⟫_ℝ :=
    h_pos.2 e0
  have h_val : RCLike.re ⟪(-(LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _)) e0, e0⟫_ℝ = -1 := by
    simp [e0, EuclideanSpace.norm_eq]
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝔽 W] [FiniteDimensional 𝔽 W]
    (T : V →ₗ[𝔽] W) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ (LinearMap.ker (LinearMap.adjoint T ∘ₗ T) = LinearMap.ker T) := by aesop)
  fail_if_success
    (have _ : ¬ (LinearMap.ker (LinearMap.adjoint T ∘ₗ T) = LinearMap.ker T) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks.structural_properties_of_the_gram_operator_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms structural_properties_of_the_gram_operator_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks
