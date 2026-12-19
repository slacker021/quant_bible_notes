import Aesop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.EuclideanAlgorithmAndBezout

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.EuclideanAlgorithmAndBezout
# Markdown Proof: [[Proof that Euclid's Algorithm Works]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that without the coprimality condition `Nat.gcd m n = 1`, the pair
`m = 4`, `n = 2` admits no integers `u, v ∈ ℤ` satisfying `u * 4 + v * 2 = 1`.
-/
lemma bezout_one_non_coprime_counterexample :
    ∃ m n : ℕ,
      0 < m ∧
      0 < n ∧
      ¬ (∃ u v : ℤ, u * (m : ℤ) + v * (n : ℤ) = 1) := by
  refine ⟨4, 2, by omega, by omega, ?_⟩
  rintro ⟨u, v, huv⟩
  omega

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    (m n : ℕ) : True := by
  have _ := m
  have _ := n
  fail_if_success (have _ : ¬ (∃ u v : ℤ, u * (m : ℤ) + v * (n : ℤ) = (Nat.gcd m n : ℤ)) := by aesop)
  fail_if_success (have _ : ¬ (∃ u v : ℤ, u * (m : ℤ) + v * (n : ℤ) = (Nat.gcd m n : ℤ)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.bezout_one_non_coprime_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bezout_one_non_coprime_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
