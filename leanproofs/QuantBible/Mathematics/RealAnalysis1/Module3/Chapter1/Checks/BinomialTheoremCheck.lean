import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.BinomialTheorem

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.BinomialTheorem
# Markdown Proof: [[Proof of the Binomial Theorem]]
# Purpose: Kernel-checked sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

-- Audit 1: Sensitivity check — dropping the binomial coefficients makes the identity false.

/--
Demonstrates that omitting the binomial coefficients `Nat.choose n k` yields a false
statement for `x = 1, y = 1, n = 2`: `(1 + 1)^2 = 4 ≠ 3`.
-/
lemma binomial_theorem_without_choose_counterexample :
    ∃ (x y : ℝ) (n : ℕ),
      (x + y) ^ n ≠ ∑ k ∈ Finset.range (n + 1), x ^ (n - k) * y ^ k := by
  refine ⟨1, 1, 2, ?_⟩
  norm_num [Finset.sum_range_succ]

-- Audit 2: Lightweight Poison-Pill Smoke Test

example (x y : ℝ) (n : ℕ) : True := by
  have _ := x
  have _ := y
  have _ := n
  fail_if_success
    (have _ :
        (x + y) ^ n ≠
          ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * x ^ (n - k) * y ^ k := by
      norm_num)
  fail_if_success
    (have _ :
        (x + y) ^ n ≠
          ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * x ^ (n - k) * y ^ k := by
      ring)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.binomial_theorem_without_choose_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms binomial_theorem_without_choose_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
