import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.ConsequencesOfAdditionAxioms

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.ConsequencesOfAdditionAxioms
# Markdown Proof: [[Proof of Consequences of Addition Axioms]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples

/--
Demonstrates that removing the second identity premise from `additive_identity_unique`
admits distinct real numbers `z₁ ≠ z₂`.
-/
lemma additive_identity_unique_sensitivity_counterexample :
    ∃ z₁ z₂ : ℝ,
      (∀ x : ℝ, x + z₁ = x ∧ z₁ + x = x) ∧
      z₁ ≠ z₂ := by
  refine ⟨0, 1, ?_, by norm_num⟩
  intro x
  exact ⟨add_zero x, zero_add x⟩

/--
Demonstrates that removing the second inverse premise from `additive_inverse_unique`
admits distinct real numbers `x₁ ≠ x₂`.
-/
lemma additive_inverse_unique_sensitivity_counterexample :
    ∃ x x₁ x₂ : ℝ,
      (x + x₁ = 0 ∧ x₁ + x = 0) ∧
      x₁ ≠ x₂ := by
  refine ⟨1, -1, 0, ?_, by norm_num⟩
  exact ⟨add_neg_cancel (1 : ℝ), neg_add_cancel (1 : ℝ)⟩

-- Audit 2: Lightweight Poison-Pill Smoke Tests

example
    (z₁ z₂ : ℝ)
    (h_id₁ : ∀ x : ℝ, x + z₁ = x ∧ z₁ + x = x)
    (h_id₂ : ∀ x : ℝ, x + z₂ = x ∧ z₂ + x = x) : True := by
  have _ := h_id₁
  have _ := h_id₂
  fail_if_success (have _ : ¬ (z₁ = z₂) := by aesop)
  fail_if_success (have _ : ¬ (z₁ = z₂) := by linarith)
  trivial

example
    (x x₁ x₂ : ℝ)
    (h_inv₁ : x + x₁ = 0 ∧ x₁ + x = 0)
    (h_inv₂ : x + x₂ = 0 ∧ x₂ + x = 0) : True := by
  have _ := h_inv₁
  have _ := h_inv₂
  fail_if_success (have _ : ¬ (x₁ = x₂) := by aesop)
  fail_if_success (have _ : ¬ (x₁ = x₂) := by linarith)
  trivial

example (a b : ℝ) : True := by
  have _ := a
  have _ := b
  fail_if_success (have _ : ¬ (a + (b + (-a)) = b) := by aesop)
  fail_if_success (have _ : ¬ (a + (b + (-a)) = b) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks.additive_identity_unique_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms additive_identity_unique_sensitivity_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks.additive_inverse_unique_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms additive_inverse_unique_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks
