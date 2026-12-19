import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.EuclidsLemma

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.EuclidsLemma
# Markdown Proof: [[Proof of Euclid's Lemma]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that removing primality from `euclids_lemma` admits the composite
number `p = 6` dividing `2 * 3` while dividing neither `2` nor `3`.
-/
lemma euclids_lemma_composite_counterexample :
    ∃ (p : ℕ) (a b : ℤ),
      1 < p ∧
      (p : ℤ) ∣ a * b ∧
      ¬ ((p : ℤ) ∣ a ∨ (p : ℤ) ∣ b) := by
  refine ⟨6, 2, 3, by norm_num, ⟨1, by norm_num⟩, ?_⟩
  rintro (h1 | h2) <;> omega

-- Audit 2: Lightweight Poison-Pill Smoke Test

example (p : ℕ) (a b : ℤ) (hp : Nat.Prime p) (h_dvd : (p : ℤ) ∣ a * b) : True := by
  have _ := hp
  have _ := h_dvd
  fail_if_success (have _ : ¬ ((p : ℤ) ∣ a ∨ (p : ℤ) ∣ b) := by aesop)
  fail_if_success (have _ : ¬ ((p : ℤ) ∣ a ∨ (p : ℤ) ∣ b) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.euclids_lemma_composite_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms euclids_lemma_composite_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
