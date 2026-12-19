import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.ArchimedeanCorollaries

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.ArchimedeanCorollaries
# Markdown Proof: [[Proof of Archimedean Corollaries]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexamples and automated-solver smoke tests.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples

/--
Demonstrates that removing `0 ≤ x` from `eq_zero_of_lt_nat_inv` admits `x = -1`,
which satisfies `x < 1 / n` for all `n > 0` yet `x ≠ 0`.
-/
lemma eq_zero_of_lt_nat_inv_neg_counterexample :
    ∃ x : ℝ, (∀ n : ℕ, 0 < n → x < (1 : ℝ) / (n : ℝ)) ∧ x ≠ 0 := by
  refine ⟨-1, ?_, by norm_num⟩
  intro n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h_pos : (0 : ℝ) < (1 : ℝ) / (n : ℝ) := div_pos one_pos hn_pos
  linarith

/--
Demonstrates that removing `a < b` from `rat_dense_in_real` admits `a = 1`, `b = 1`,
for which no rational `r` satisfies `a < r < b`.
-/
lemma rat_dense_equal_endpoints_counterexample :
    ∃ a b : ℝ, ¬ (∃ r : ℚ, a < (r : ℝ) ∧ (r : ℝ) < b) := by
  refine ⟨1, 1, ?_⟩
  rintro ⟨r, h1, h2⟩
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Tests

example (a b : ℝ) (h_lt : a < b) : True := by
  have _ := h_lt
  fail_if_success (have _ : ¬ (∃ r : ℚ, a < (r : ℝ) ∧ (r : ℝ) < b) := by aesop)
  fail_if_success (have _ : ¬ (∃ r : ℚ, a < (r : ℝ) ∧ (r : ℝ) < b) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.eq_zero_of_lt_nat_inv_neg_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eq_zero_of_lt_nat_inv_neg_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.rat_dense_equal_endpoints_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rat_dense_equal_endpoints_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
