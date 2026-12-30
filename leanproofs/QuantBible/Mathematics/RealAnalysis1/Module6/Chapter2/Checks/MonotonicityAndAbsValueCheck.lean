import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.MonotonicityAndAbsValue

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.MonotonicityAndAbsValue
# Markdown Proof: [[Proof of Monotonicity and the Absolute Value Integral Inequality]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks

open MeasureTheory Set

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `h_nonneg` from Theorem 1 and exhibits a concrete integrable function on
-- `[0, 1]` whose integral is strictly negative.
/--
Demonstrates that removing the non-negativity hypothesis `h_nonneg` in
`integral_nonneg_of_nonneg` admits a concrete integrable function with strictly
negative integral.
-/
lemma integral_nonneg_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (a b : ℝ),
      a ≤ b ∧
      IntervalIntegrable f volume a b ∧
      ¬ (0 ≤ ∫ x in a..b, f x) := by
  refine ⟨fun _ => -1, 0, 1, by norm_num, intervalIntegrable_const, ?_⟩
  rw [intervalIntegral.integral_const, smul_eq_mul]
  norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (f : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a ≤ b)
    (h_f_int : IntervalIntegrable f volume a b)
    (h_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x) : True := by
  have _ : a ≤ b ∧ IntervalIntegrable f volume a b ∧ (∀ x ∈ Set.Icc a b, 0 ≤ f x) :=
    ⟨h_order, h_f_int, h_nonneg⟩
  fail_if_success
    (have _ : ¬ (0 ≤ ∫ x in a..b, f x) := by aesop)
  fail_if_success
    (have _ : ¬ (0 ≤ ∫ x in a..b, f x) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks.integral_nonneg_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_nonneg_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks
