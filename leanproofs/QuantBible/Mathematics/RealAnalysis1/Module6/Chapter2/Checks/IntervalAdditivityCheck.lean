import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.IntervalAdditivity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.IntervalAdditivity
# Markdown Proof: [[Proof of Interval Additivity of the Definite Integral]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks

open MeasureTheory Set

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `h_int` (integrability on `[a, b]`) and exhibits a concrete model
-- with `a < c < b` where `f` is not interval-integrable on `[a, b]`.
/--
Demonstrates that dropping the integrability premise `h_int` admits a concrete
function `f x = x⁻¹` on `[-1, 1]` split at `0` that fails interval integrability.
-/
lemma interval_additivity_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (a b c : ℝ),
      a < c ∧
      c < b ∧
      ¬ IntervalIntegrable f volume a b := by
  refine ⟨fun x => x⁻¹, -1, 1, 0, by norm_num, by norm_num, ?_⟩
  rw [intervalIntegrable_inv_iff]
  simp
  norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f : ℝ → ℝ)
    (a b c : ℝ)
    (h_ac : a < c)
    (h_cb : c < b)
    (h_int : IntervalIntegrable f volume a b) : True := by
  have _ := h_ac
  have _ := h_cb
  have _ := h_int
  fail_if_success
    (have _ : (∫ x in a..b, f x) ≠ (∫ x in a..c, f x) + (∫ x in c..b, f x) := by aesop)
  fail_if_success
    (have _ : (∫ x in a..b, f x) ≠ (∫ x in a..c, f x) + (∫ x in c..b, f x) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks.interval_additivity_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms interval_additivity_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks
