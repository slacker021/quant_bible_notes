import Aesop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.RulesOfRationalExpressions

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.RulesOfRationalExpressions
# Markdown Proof: [[Proof of the Rules of Rational Expressions]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that removing `0 < a` from `exists_unique_pos_nth_root` admits `a = -1`
and `n = 2`, for which no real number satisfies `s ^ 2 = -1`.
-/
lemma pos_nth_root_negative_base_counterexample :
    ∃ (a : ℝ) (n : ℕ),
      1 ≤ n ∧
      ¬ (∃ s : ℝ, 0 < s ∧ s ^ n = a) := by
  refine ⟨-1, 2, by omega, ?_⟩
  rintro ⟨s, _, hs⟩
  have : 0 ≤ s ^ 2 := sq_nonneg s
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    (a : ℝ)
    (ha : 0 < a)
    (n : ℕ)
    (hn : 1 ≤ n) : True := by
  have _ := ha
  have _ := hn
  fail_if_success (have _ : ¬ (∃! s : ℝ, 0 < s ∧ s ^ n = a) := by aesop)
  fail_if_success (have _ : ¬ (∃! s : ℝ, 0 < s ∧ s ^ n = a) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.pos_nth_root_negative_base_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pos_nth_root_negative_base_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
