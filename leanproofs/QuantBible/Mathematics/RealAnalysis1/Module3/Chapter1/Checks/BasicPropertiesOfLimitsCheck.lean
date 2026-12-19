import Aesop
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.BasicPropertiesOfLimits

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.BasicPropertiesOfLimits
# Markdown Proof: [[Proof of the Basic Properties of Limits]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

open QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples

/--
Demonstrates that removing the convergence premise from `part4_convergent_bounded`
admits the unbounded sequence `x_n = n`, which has no strict uniform bound `M' > 0`.
-/
lemma unbounded_sequence_counterexample :
    ∃ x : ℕ → ℝ, ¬ (∃ M' : ℝ, 0 < M' ∧ ∀ n : ℕ, |x n| < M') := by
  refine ⟨fun n => (n : ℝ), ?_⟩
  rintro ⟨M', hM'_pos, h_bdd⟩
  rcases exists_nat_gt M' with ⟨n, hn⟩
  have h_abs : |(n : ℝ)| < M' := h_bdd n
  have h_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [abs_of_nonneg h_nonneg] at h_abs
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    (x : ℕ → ℝ)
    (A B : ℝ)
    (h_convA : ConvergesTo x A)
    (h_convB : ConvergesTo x B) : True := by
  have _ := h_convA
  have _ := h_convB
  fail_if_success (have _ : A ≠ B := by aesop)
  fail_if_success (have _ : A ≠ B := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.unbounded_sequence_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unbounded_sequence_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
