import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.ConsequencesOfConnectionAxioms

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.ConsequencesOfConnectionAxioms
# Markdown Proof: [[Proof of the Consequences of Connection Axioms]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that removing the zero-product premise `x * y = 0` from
`mul_eq_zero_imp_or` admits real numbers `x, y` with neither equal to zero.
-/
lemma mul_eq_zero_imp_or_sensitivity_counterexample :
    ∃ x y : ℝ, ¬ (x = 0 ∨ y = 0) := by
  refine ⟨1, 1, ?_⟩
  norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Tests

example
    (x y : ℝ)
    (h_prod : x * y = 0) : True := by
  have _ := x
  have _ := y
  have _ := h_prod
  fail_if_success (have _ : ¬ (x = 0 ∨ y = 0) := by aesop)
  fail_if_success (have _ : ¬ (x = 0 ∨ y = 0) := by linarith)
  trivial

example (x y : ℝ) : True := by
  have _ := x
  have _ := y
  fail_if_success (have _ : ¬ ((-x) * y = -(x * y) ∧ (-x) * (-y) = x * y) := by aesop)
  fail_if_success (have _ : ¬ ((-x) * y = -(x * y) ∧ (-x) * (-y) = x * y) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks.mul_eq_zero_imp_or_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_eq_zero_imp_or_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks
