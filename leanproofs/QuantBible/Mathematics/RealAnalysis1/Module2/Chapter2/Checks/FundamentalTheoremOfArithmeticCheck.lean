import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.FundamentalTheoremOfArithmetic

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.FundamentalTheoremOfArithmetic
# Markdown Proof: [[Proof of the Fundamental Theorem of Arithmetic]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexamples and automated-solver smoke tests.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples

/--
Demonstrates that removing `Int.gcd m a = 1` from `gauss_lemma_divisibility` admits
`m = 6`, `a = 2`, `b = 3`, where `6 ∣ 2 * 3` yet `¬ (6 ∣ 3)`.
-/
lemma gauss_lemma_not_coprime_counterexample :
    ∃ m a b : ℤ, m ≠ 0 ∧ m ∣ a * b ∧ ¬ (m ∣ b) := by
  exact ⟨6, 2, 3, by norm_num, ⟨1, by norm_num⟩, by omega⟩

/--
Demonstrates that removing primality from `prime_factorization_unique` admits
distinct non-decreasing lists `[2, 6]` and `[3, 4]` with the same product `12`.
-/
lemma prime_factorization_unique_composite_counterexample :
    ∃ l₁ l₂ : List ℕ,
      l₁.Pairwise (· ≤ ·) ∧
      l₂.Pairwise (· ≤ ·) ∧
      l₁.prod = l₂.prod ∧
      l₁ ≠ l₂ := by
  refine ⟨[2, 6], [3, 4], by simp, by simp, by norm_num, ?_⟩
  decide

-- Audit 2: Lightweight Poison-Pill Smoke Tests

example (m a b : ℤ) (h_ne : m ≠ 0) (h_dvd : m ∣ a * b) (h_coprime : Int.gcd m a = 1) : True := by
  have _ := h_ne
  have _ := h_dvd
  have _ := h_coprime
  fail_if_success (have _ : ¬ (m ∣ b) := by aesop)
  fail_if_success (have _ : ¬ (m ∣ b) := by linarith)
  trivial

example (n : ℕ) (h_gt : 1 < n) : True := by
  have _ := h_gt
  fail_if_success (have _ : ¬ (∃ l : List ℕ, (∀ p ∈ l, Nat.Prime p) ∧ l.prod = n) := by aesop)
  fail_if_success (have _ : ¬ (∃ l : List ℕ, (∀ p ∈ l, Nat.Prime p) ∧ l.prod = n) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.gauss_lemma_not_coprime_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gauss_lemma_not_coprime_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.prime_factorization_unique_composite_counterexample' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prime_factorization_unique_composite_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
