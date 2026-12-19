import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.IrrationalityOfSqrtTwo

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.IrrationalityOfSqrtTwo
# Markdown Proof: [[Proof that the Square Root of 2 is Irrational]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke tests.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that removing positivity (`0 < s`) from `exists_unique_pos_sqrt_two`
destroys uniqueness because both `Real.sqrt 2` and `-Real.sqrt 2` square to `2`.
-/
lemma sqrt_two_without_positivity_not_unique :
    ∃ s₁ s₂ : ℝ, s₁ ^ 2 = 2 ∧ s₂ ^ 2 = 2 ∧ s₁ ≠ s₂ := by
  refine ⟨Real.sqrt 2, -Real.sqrt 2, Real.sq_sqrt (by norm_num), ?_, ?_⟩
  · rw [neg_sq]
    exact Real.sq_sqrt (by norm_num)
  · have h_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Tests

example : True := by
  fail_if_success (have _ : ¬ (∃! s : ℝ, 0 < s ∧ s ^ 2 = 2) := by aesop)
  fail_if_success (have _ : ¬ Irrational (Real.sqrt 2) := by aesop)
  fail_if_success (have _ : ¬ Irrational (Real.sqrt 2) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.sqrt_two_without_positivity_not_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sqrt_two_without_positivity_not_unique

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
