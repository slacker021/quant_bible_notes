import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.ConsequencesOfOrderAxioms

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.ConsequencesOfOrderAxioms
# Markdown Proof: [[Proof of Consequences of Order Axioms]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples

/--
Demonstrates that weakening `x < y` to `x ≤ y` in `strict_transitivity_lt_le`
admits a concrete triple `(x, y, z)` for which `x < z` fails.
-/
lemma strict_transitivity_lt_le_sensitivity_counterexample :
    ∃ x y z : ℝ, x ≤ y ∧ y ≤ z ∧ ¬ (x < z) := by
  exact ⟨1, 1, 1, le_rfl, le_rfl, lt_irrefl 1⟩

/--
Demonstrates that weakening `y < z` to `y ≤ z` in `strict_transitivity_le_lt`
admits a concrete triple `(x, y, z)` for which `x < z` fails.
-/
lemma strict_transitivity_le_lt_sensitivity_counterexample :
    ∃ x y z : ℝ, x ≤ y ∧ y ≤ z ∧ ¬ (x < z) := by
  exact ⟨0, 0, 0, le_rfl, le_rfl, lt_irrefl 0⟩

-- Audit 2: Lightweight Poison-Pill Smoke Tests

example
    (x y z : ℝ)
    (h_lt : x < y)
    (h_le : y ≤ z) : True := by
  have _ := h_lt
  have _ := h_le
  fail_if_success (have _ : ¬ (x < z) := by aesop)
  fail_if_success (have _ : ¬ (x < z) := by linarith)
  trivial

example
    (x y z : ℝ)
    (h_le : x ≤ y)
    (h_lt : y < z) : True := by
  have _ := h_le
  have _ := h_lt
  fail_if_success (have _ : ¬ (x < z) := by aesop)
  fail_if_success (have _ : ¬ (x < z) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks.strict_transitivity_lt_le_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms strict_transitivity_lt_le_sensitivity_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks.strict_transitivity_le_lt_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms strict_transitivity_le_lt_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks
