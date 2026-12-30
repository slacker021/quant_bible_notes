import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.UniquenessOfPositiveSquareRoot

/-!
# Audit File for: Module7.Chapter3.UniquenessOfPositiveSquareRoot
# Markdown Proof: [[Proof of Uniqueness of the Positive Square Root]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the positivity premise on `R₂` and exhibits `I` and `-I` on `ℝ` as two
-- distinct square roots of the positive identity operator `I`.
/--
Demonstrates that removing positivity on the second square root admits two
distinct linear operators `I` and `-I` on `ℝ` that both square to the positive
identity operator.
-/
lemma uniqueness_of_positive_square_root_sensitivity_counterexample :
    ∃ (T R₁ R₂ : ℝ →ₗ[ℝ] ℝ),
      T.IsPositive ∧
      R₁.IsPositive ∧
      R₁ * R₁ = T ∧
      R₂ * R₂ = T ∧
      R₁ ≠ R₂ := by
  refine ⟨LinearMap.id, LinearMap.id, -LinearMap.id, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun x y => rfl, fun x => ?_⟩
    exact mul_self_nonneg x
  · refine ⟨fun x y => rfl, fun x => ?_⟩
    exact mul_self_nonneg x
  · ext; rfl
  · ext; simp
  · intro h
    have h1 : (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 1 = (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) 1 :=
      congr_arg (fun f => f 1) h
    norm_num at h1

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T R₁ R₂ : V →ₗ[𝕜] V)
    (hT : T.IsPositive)
    (hR₁ : R₁.IsPositive)
    (hR₂ : R₂.IsPositive)
    (h_sq₁ : R₁ * R₁ = T)
    (h_sq₂ : R₂ * R₂ = T) : True := by
  have _ : And T.IsPositive (And R₁.IsPositive (And R₂.IsPositive (And (R₁ * R₁ = T) (R₂ * R₂ = T)))) :=
    ⟨hT, hR₁, hR₂, h_sq₁, h_sq₂⟩
  fail_if_success (have _ : R₁ ≠ R₂ := by aesop)
  fail_if_success (have _ : R₁ ≠ R₂ := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks.uniqueness_of_positive_square_root_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniqueness_of_positive_square_root_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks
