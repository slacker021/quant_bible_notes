import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.EquivalenceDifferentiabilityDerivative

/-!
# Audit File for: Module5.Chapter1.EquivalenceDifferentiabilityDerivative
# Markdown Proof: [[Proof of the Equivalence of Differentiability and Derivative Existence]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks

open Filter Topology

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the accumulation-point premise `h_acc` (taking the isolated singleton E = {0}):
-- the punctured neighborhood filter `𝓝[E \ {0}] 0` is `⊥`, so the slope limit holds
-- vacuously for ANY two distinct real numbers `A₁ = 0` and `A₂ = 1`, breaking the
-- uniqueness of the derivative coefficient.
/--
Demonstrates that without the accumulation-point premise `h_acc`, on the isolated domain
`E = {0}` the slope limit holds vacuously for two distinct coefficients `A₁ = 0` and `A₂ = 1`.
-/
lemma equivalence_differentiability_derivative_sensitivity_counterexample :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (x₀ A₁ A₂ : ℝ),
      x₀ ∈ E ∧
      Tendsto (slope f x₀) (𝓝[E \ {x₀}] x₀) (𝓝 A₁) ∧
      Tendsto (slope f x₀) (𝓝[E \ {x₀}] x₀) (𝓝 A₂) ∧
      A₁ ≠ A₂ := by
  refine ⟨{0}, fun _ => 0, 0, 0, 1, Set.mem_singleton 0, ?_, ?_, by norm_num⟩
  · simp
  · simp

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (x₀ : ℝ)
    (h_mem : x₀ ∈ E)
    (h_acc : AccPt x₀ (𝓟 E))
    (A : ℝ) : True := by
  -- Reference hypotheses to satisfy `linter.unusedVariables` during smoke testing.
  have _ : x₀ ∈ E ∧ AccPt x₀ (𝓟 E) ∧ (f x₀ = f x₀) ∧ (A = A) := ⟨h_mem, h_acc, rfl, rfl⟩
  fail_if_success
    (have _ : ¬ (HasFDerivWithinAt f (A • ContinuousLinearMap.id ℝ ℝ) E x₀ ↔
        Tendsto (slope f x₀) (𝓝[E \ {x₀}] x₀) (𝓝 A)) := by aesop)
  fail_if_success
    (have _ : ¬ (HasFDerivWithinAt f (A • ContinuousLinearMap.id ℝ ℝ) E x₀ ↔
        Tendsto (slope f x₀) (𝓝[E \ {x₀}] x₀) (𝓝 A)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks.equivalence_differentiability_derivative_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalence_differentiability_derivative_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks
