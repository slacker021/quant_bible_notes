import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.InfiniteDimensionalityOfLinearMapSpaces

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.InfiniteDimensionalityOfLinearMapSpaces
# Markdown Proof:
  [[Proof of Infinite-Dimensionality of Linear Map Spaces with Infinite-Dimensional Codomain]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the positive-dimension premise `0 < Module.finrank F V` by taking `V = PUnit`
-- (dimension 0) and `W = Polynomial ℝ` (infinite-dimensional). Then `V →ₗ[ℝ] W` is
-- subsingleton and hence finite-dimensional.
/--
Demonstrates that removing the positive-dimension premise on `V` admits a concrete
model (`F = ℝ`, `V = PUnit`, `W = Polynomial ℝ`) where `W` is infinite-dimensional
yet `V →ₗ[ℝ] W` is finite-dimensional.
-/
lemma infinite_dimensionality_of_linear_map_spaces_sensitivity_counterexample :
    Module.finrank ℝ PUnit = 0 ∧
      ¬ Module.Finite ℝ (Polynomial ℝ) ∧
      Module.Finite ℝ (PUnit →ₗ[ℝ] Polynomial ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Module.finrank_zero_of_subsingleton
  · exact infinite_dimensionality_of_linear_map_spaces_witness.2.1
  · infer_instance

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    {W : Type*} [AddCommGroup W] [Module F W]
    (h_pos : 0 < Module.finrank F V)
    (h_inf : ¬ Module.Finite F W) : True := by
  have _ := And.intro h_pos h_inf
  fail_if_success
    (have _ : Module.Finite F (V →ₗ[F] W) := by aesop)
  fail_if_success
    (have _ : Module.Finite F (V →ₗ[F] W) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.Checks.infinite_dimensionality_of_linear_map_spaces_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms infinite_dimensionality_of_linear_map_spaces_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.Checks
