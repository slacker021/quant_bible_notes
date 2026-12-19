import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.ConsequencesOfOrderWithAddMul

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.ConsequencesOfOrderWithAddMul
# Markdown Proof: [[Proof of Consequences of Order with Addition and Multiplication]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples

/--
Demonstrates that removing `0 < z` from `mul_lt_mul_of_pos_right` admits a concrete
triple `(x, y, z)` with `x < y` where `x * z < y * z` fails.
-/
lemma mul_lt_mul_of_pos_right_sensitivity_counterexample :
    ∃ x y z : ℝ, x < y ∧ ¬ (x * z < y * z) := by
  refine ⟨1, 2, -1, by norm_num, ?_⟩
  norm_num

/--
Demonstrates that removing `x ≠ 0` from `sq_pos_of_ne_zero` admits `x = 0`
for which `0 < x ^ 2` fails.
-/
lemma sq_pos_of_ne_zero_sensitivity_counterexample :
    ∃ x : ℝ, ¬ (0 < x ^ 2) := by
  refine ⟨0, ?_⟩
  norm_num

/--
Demonstrates that removing `0 < x` from `inv_lt_inv_of_pos_of_lt` admits a pair
`x < y` (with `x < 0 < y`) for which `0 < y⁻¹ ∧ y⁻¹ < x⁻¹` fails.
-/
lemma inv_lt_inv_of_pos_of_lt_sensitivity_counterexample :
    ∃ x y : ℝ, x < y ∧ ¬ (0 < y⁻¹ ∧ y⁻¹ < x⁻¹) := by
  refine ⟨-1, 1, by norm_num, ?_⟩
  norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Tests

example
    (x y z : ℝ)
    (h_xy : x < y)
    (hz : 0 < z) : True := by
  have _ := h_xy
  have _ := hz
  fail_if_success (have _ : ¬ (x * z < y * z) := by aesop)
  fail_if_success (have _ : ¬ (x * z < y * z) := by linarith)
  trivial

example
    (x y : ℝ)
    (hx : 0 < x)
    (h_xy : x < y) : True := by
  have _ := hx
  have _ := h_xy
  fail_if_success (have _ : ¬ (0 < y⁻¹ ∧ y⁻¹ < x⁻¹) := by aesop)
  fail_if_success (have _ : ¬ (0 < y⁻¹ ∧ y⁻¹ < x⁻¹) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks.mul_lt_mul_of_pos_right_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_lt_mul_of_pos_right_sensitivity_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks.sq_pos_of_ne_zero_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sq_pos_of_ne_zero_sensitivity_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks.inv_lt_inv_of_pos_of_lt_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inv_lt_inv_of_pos_of_lt_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks
