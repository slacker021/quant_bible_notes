import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.LeastUpperBoundPrinciple

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.LeastUpperBoundPrinciple
# Markdown Proof: [[Proof of Least Upper Bound Principle]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples

/--
Demonstrates that removing the non-emptiness premise from `least_upper_bound_principle`
admits the empty set `∅`, which is bounded above yet possesses no least upper bound in `ℝ`.
-/
lemma least_upper_bound_empty_counterexample :
    ∃ X : Set ℝ, BddAbove X ∧ ¬ (∃ s : ℝ, IsLUB X s) := by
  refine ⟨∅, ⟨0, fun _ h => False.elim h⟩, ?_⟩
  rintro ⟨s, h_lub⟩
  have h_upper : s - 1 ∈ upperBounds (∅ : Set ℝ) := fun _ h => False.elim h
  have h_le : s ≤ s - 1 := h_lub.2 h_upper
  linarith

/--
Demonstrates that removing the bounded-above premise from `least_upper_bound_principle`
admits `Set.univ`, which is non-empty yet possesses no least upper bound in `ℝ`.
-/
lemma least_upper_bound_unbounded_counterexample :
    ∃ X : Set ℝ, X.Nonempty ∧ ¬ (∃ s : ℝ, IsLUB X s) := by
  refine ⟨Set.univ, ⟨0, trivial⟩, ?_⟩
  rintro ⟨s, h_lub⟩
  have h_le : s + 1 ≤ s := h_lub.1 (Set.mem_univ (s + 1))
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    (X : Set ℝ)
    (h_nonempty : X.Nonempty)
    (h_bdd : BddAbove X) : True := by
  have _ := h_nonempty
  have _ := h_bdd
  fail_if_success (have _ : ¬ (∃! s : ℝ, IsLUB X s) := by aesop)
  fail_if_success (have _ : ¬ (∃! s : ℝ, IsLUB X s) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks.least_upper_bound_empty_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms least_upper_bound_empty_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks.least_upper_bound_unbounded_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms least_upper_bound_unbounded_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks
