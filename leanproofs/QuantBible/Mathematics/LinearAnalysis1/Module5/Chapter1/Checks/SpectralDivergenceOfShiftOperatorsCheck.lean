import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.SpectralDivergenceOfShiftOperators

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module5.Chapter1.SpectralDivergenceOfShiftOperators
# Markdown Proof: [[Proof of Spectral Divergence of Shift Operators in Infinite Dimensions]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the non-zero premise `z ≠ 0` from `forward_shift_no_eigenvalue` and exhibits
-- the zero sequence, which satisfies `forwardShift z = lam • z` for every scalar `lam`.
/--
Demonstrates that removing the non-zero eigenvector hypothesis `z ≠ 0` from
`forward_shift_no_eigenvalue` yields a counterexample: the zero sequence
satisfies `forwardShift 0 = lam • 0` for every scalar `lam : ℝ`.
-/
lemma forward_shift_no_eigenvalue_sensitivity_counterexample (lam : ℝ) :
    ∃ z : ℕ → ℝ, forwardShift z = lam • z := by
  refine ⟨0, ?_⟩
  simp

-- Audit 2: Lightweight Poison-Pill Smoke Test
example (lam : ℝ) (z : ℕ → ℝ) (hz : z ≠ 0) : True := by
  have _ := lam
  have _ := z
  have _ := hz
  fail_if_success
    (have _ : ¬ (forwardShift z ≠ lam • z) := by aesop)
  fail_if_success
    (have _ : ¬ (forwardShift z ≠ lam • z) := by simp)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.Checks.forward_shift_no_eigenvalue_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms forward_shift_no_eigenvalue_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module5.Chapter1.Checks
