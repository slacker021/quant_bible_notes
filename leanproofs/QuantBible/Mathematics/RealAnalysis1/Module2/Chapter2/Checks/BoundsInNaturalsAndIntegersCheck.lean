import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.BoundsInNaturalsAndIntegers

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.BoundsInNaturalsAndIntegers
# Markdown Proof: [[Proof of the Bounds in the Natural Numbers and Integers]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexamples and automated-solver smoke tests.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples

/--
Demonstrates that removing the bounded-above premise from `nat_bddAbove_has_greatest`
admits `Set.univ : Set ℕ`, which is non-empty yet has no greatest element.
-/
lemma nat_unbounded_no_greatest_counterexample :
    ∃ E : Set ℕ, E.Nonempty ∧ ¬ (∃ n : ℕ, IsGreatest E n) := by
  refine ⟨Set.univ, ⟨0, trivial⟩, ?_⟩
  rintro ⟨n, _, h_ub⟩
  have h_le : n + 1 ≤ n := h_ub trivial
  omega

/--
Demonstrates that removing the bounded-below premise from `int_bddBelow_has_least`
admits `Set.univ : Set ℤ`, which is non-empty yet has no least element.
-/
lemma int_unbounded_no_least_counterexample :
    ∃ E : Set ℤ, E.Nonempty ∧ ¬ (∃ n : ℤ, IsLeast E n) := by
  refine ⟨Set.univ, ⟨0, trivial⟩, ?_⟩
  rintro ⟨n, _, h_lb⟩
  have h_le : n ≤ n - 1 := h_lb trivial
  omega

-- Audit 2: Lightweight Poison-Pill Smoke Tests

example (E : Set ℤ) (h_ne : E.Nonempty) (h_bdd : BddAbove ((Int.cast : ℤ → ℝ) '' E)) : True := by
  have _ := h_ne
  have _ := h_bdd
  fail_if_success (have _ : ¬ (∃ n : ℤ, IsGreatest E n) := by aesop)
  fail_if_success (have _ : ¬ (∃ n : ℤ, IsGreatest E n) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.nat_unbounded_no_greatest_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nat_unbounded_no_greatest_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.int_unbounded_no_least_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms int_unbounded_no_least_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
