import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.ConsequencesOfMultiplicationAxioms

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.ConsequencesOfMultiplicationAxioms
# Markdown Proof: [[Proof of Consequences of Multiplication Axioms]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples

/--
Demonstrates that removing the non-zero premise `a ≠ 0` from
`linear_mul_equation_unique_solution` admits a pair `(a, b)` for which
`a * (b * a⁻¹) = b` fails.
-/
lemma linear_mul_equation_sensitivity_counterexample :
    ∃ a b : ℝ, ¬ (a * (b * a⁻¹) = b) := by
  refine ⟨0, 1, ?_⟩
  norm_num

/--
Demonstrates that removing the second identity premise from
`multiplicative_identity_unique` admits distinct non-zero real numbers `e₁ ≠ e₂`.
-/
lemma multiplicative_identity_unique_sensitivity_counterexample :
    ∃ e₁ e₂ : ℝ,
      e₁ ≠ 0 ∧
      e₂ ≠ 0 ∧
      (∀ x : ℝ, x * e₁ = x ∧ e₁ * x = x) ∧
      e₁ ≠ e₂ := by
  refine ⟨1, 2, by norm_num, by norm_num, ?_, by norm_num⟩
  intro x
  exact ⟨mul_one x, one_mul x⟩

-- Audit 2: Lightweight Poison-Pill Smoke Tests

example
    (e₁ e₂ : ℝ)
    (h_ne₁ : e₁ ≠ 0)
    (h_ne₂ : e₂ ≠ 0)
    (h_id₁ : ∀ x : ℝ, x * e₁ = x ∧ e₁ * x = x)
    (h_id₂ : ∀ x : ℝ, x * e₂ = x ∧ e₂ * x = x) : True := by
  have _ := h_ne₁
  have _ := h_ne₂
  have _ := h_id₁
  have _ := h_id₂
  fail_if_success (have _ : ¬ (e₁ = e₂) := by aesop)
  fail_if_success (have _ : ¬ (e₁ = e₂) := by linarith)
  trivial

example
    (a b : ℝ)
    (h_ne : a ≠ 0) : True := by
  have _ := a
  have _ := b
  have _ := h_ne
  fail_if_success (have _ : ¬ (a * (b * a⁻¹) = b) := by aesop)
  fail_if_success (have _ : ¬ (a * (b * a⁻¹) = b) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks.linear_mul_equation_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linear_mul_equation_sensitivity_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks.multiplicative_identity_unique_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms multiplicative_identity_unique_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks
