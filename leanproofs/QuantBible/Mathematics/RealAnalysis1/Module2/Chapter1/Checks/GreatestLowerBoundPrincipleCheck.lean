import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.GreatestLowerBoundPrinciple

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.GreatestLowerBoundPrinciple
# Markdown Proof: [[Proof of Greatest Lower Bound Principle]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples

/--
Demonstrates that removing the non-emptiness premise from `greatest_lower_bound_principle`
admits the empty set `∅`, which is bounded below yet possesses no greatest lower bound in `ℝ`.
-/
lemma greatest_lower_bound_empty_counterexample :
    ∃ X : Set ℝ, BddBelow X ∧ ¬ (∃ i : ℝ, IsGLB X i) := by
  refine ⟨∅, ⟨0, fun _ h => False.elim h⟩, ?_⟩
  rintro ⟨i, h_glb⟩
  have h_lower : i + 1 ∈ lowerBounds (∅ : Set ℝ) := fun _ h => False.elim h
  have h_le : i + 1 ≤ i := h_glb.2 h_lower
  linarith

/--
Demonstrates that removing the bounded-below premise from `greatest_lower_bound_principle`
admits `Set.univ`, which is non-empty yet possesses no greatest lower bound in `ℝ`.
-/
lemma greatest_lower_bound_unbounded_counterexample :
    ∃ X : Set ℝ, X.Nonempty ∧ ¬ (∃ i : ℝ, IsGLB X i) := by
  refine ⟨Set.univ, ⟨0, trivial⟩, ?_⟩
  rintro ⟨i, h_glb⟩
  have h_le : i ≤ i - 1 := h_glb.1 (Set.mem_univ (i - 1))
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    (X : Set ℝ)
    (h_nonempty : X.Nonempty)
    (h_bdd : BddBelow X) : True := by
  have _ := h_nonempty
  have _ := h_bdd
  fail_if_success (have _ : ¬ (∃! i : ℝ, IsGLB X i) := by aesop)
  fail_if_success (have _ : ¬ (∃! i : ℝ, IsGLB X i) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks.greatest_lower_bound_empty_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms greatest_lower_bound_empty_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks.greatest_lower_bound_unbounded_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms greatest_lower_bound_unbounded_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.Checks
