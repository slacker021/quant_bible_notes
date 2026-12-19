import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.PrincipleOfArchimedes

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.PrincipleOfArchimedes
# Markdown Proof: [[Proof of the Principle of Archimedes]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that removing `0 < h` from `principle_of_archimedes` admits `h = 0`,
for which no integer `k` satisfies `(k - 1) * 0 ≤ 0 < k * 0`.
-/
lemma principle_of_archimedes_zero_step_counterexample :
    ∃ h x : ℝ, ¬ (∃ k : ℤ, ((k - 1 : ℤ) : ℝ) * h ≤ x ∧ x < (k : ℝ) * h) := by
  refine ⟨0, 0, ?_⟩
  rintro ⟨k, _, h_lt⟩
  simp at h_lt

-- Audit 2: Lightweight Poison-Pill Smoke Test

example (h x : ℝ) (h_pos : 0 < h) : True := by
  have _ := h_pos
  have _ := x
  fail_if_success (have _ : ¬ (∃! k : ℤ, ((k - 1 : ℤ) : ℝ) * h ≤ x ∧ x < (k : ℝ) * h) := by aesop)
  fail_if_success (have _ : ¬ (∃! k : ℤ, ((k - 1 : ℤ) : ℝ) * h ≤ x ∧ x < (k : ℝ) * h) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.principle_of_archimedes_zero_step_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms principle_of_archimedes_zero_step_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
