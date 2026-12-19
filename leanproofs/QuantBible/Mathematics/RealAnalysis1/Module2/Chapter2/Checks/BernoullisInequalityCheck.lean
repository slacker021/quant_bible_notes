import Aesop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.BernoullisInequality

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.BernoullisInequality
# Markdown Proof: [[Proof of Bernoulli's Inequality]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that removing the lower bound `-1 ≤ x` from `bernoulli_inequality`
admits `x = -4` and `n = 3`, where `(1 + (-4)) ^ 3 = -27 < -11 = 1 + 3 * (-4)`.
-/
lemma bernoulli_without_lower_bound_counterexample :
    ∃ (x : ℝ) (n : ℕ),
      1 ≤ n ∧
      ¬ (1 + (n : ℝ) * x ≤ (1 + x) ^ n) := by
  refine ⟨-4, 3, by omega, ?_⟩
  norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    (x : ℝ)
    (hx : -1 ≤ x)
    (n : ℕ)
    (hn : 1 ≤ n) : True := by
  have _ := hx
  have _ := hn
  fail_if_success (have _ : ¬ (1 + (n : ℝ) * x ≤ (1 + x) ^ n) := by aesop)
  fail_if_success (have _ : ¬ (1 + (n : ℝ) * x ≤ (1 + x) ^ n) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.bernoulli_without_lower_bound_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bernoulli_without_lower_bound_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
