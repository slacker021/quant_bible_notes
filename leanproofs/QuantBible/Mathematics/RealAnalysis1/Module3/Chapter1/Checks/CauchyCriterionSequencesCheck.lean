import Aesop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.CauchyCriterionSequences

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.CauchyCriterionSequences
# Markdown Proof: [[Proof of the Cauchy Criterion for Sequences]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that the alternating sequence `x n = (-1)^n` is bounded yet neither Cauchy
nor convergent, confirming that the Cauchy condition is non-trivial.
-/
lemma alternating_seq_not_cauchy_counterexample :
    ∃ x : ℕ → ℝ,
      (∀ n : ℕ, |x n| ≤ 1) ∧
      ¬ IsCauchy x ∧
      ¬ IsConvergent x := by
  let x : ℕ → ℝ := fun n => (-1 : ℝ) ^ n
  have h_bdd : ∀ n : ℕ, |x n| ≤ 1 := by
    intro n
    simp [x, abs_pow]
  have h_not_cauchy : ¬ IsCauchy x := by
    intro h_c
    obtain ⟨N, hN⟩ := h_c 1 (by norm_num)
    have h_even : N < 2 * (N + 1) := by omega
    have h_odd : N < 2 * (N + 1) + 1 := by omega
    have h_diff := hN (2 * (N + 1)) (2 * (N + 1) + 1) h_even h_odd
    simp only [x] at h_diff
    rw [pow_succ, pow_mul] at h_diff
    norm_num at h_diff
  have h_not_conv : ¬ IsConvergent x := fun h_conv =>
    h_not_cauchy ((cauchy_criterion_sequences x).mp h_conv)
  exact ⟨x, h_bdd, h_not_cauchy, h_not_conv⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test

example (x : ℕ → ℝ) (h_cauchy : IsCauchy x) : True := by
  have _ := h_cauchy
  fail_if_success (have _ : ¬ IsConvergent x := by aesop)
  fail_if_success (have _ : ¬ IsConvergent x := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.alternating_seq_not_cauchy_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alternating_seq_not_cauchy_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
