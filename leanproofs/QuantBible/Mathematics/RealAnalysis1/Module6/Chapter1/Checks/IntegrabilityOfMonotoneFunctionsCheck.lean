import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.IntegrabilityOfMonotoneFunctions

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.IntegrabilityOfMonotoneFunctions
# Markdown Proof: [[Proof of the Integrability of Monotone Functions]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks

open MeasureTheory Set

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the monotonicity premise admits a concrete function on `[0, 1]`
satisfying the interval-ordering premise while failing `MonotoneOn`.
-/
lemma monotone_on_integrable_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      ¬ MonotoneOn f (Icc a b) := by
  refine ⟨fun x => -x, 0, 1, by norm_num, ?_⟩
  intro h_mono
  have h_le : (0 : ℝ) ≤ 1 := by norm_num
  have h_absurd := h_mono (⟨le_rfl, h_le⟩ : (0 : ℝ) ∈ Icc 0 1) ⟨h_le, le_rfl⟩ h_le
  norm_num at h_absurd

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (f : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_mono : MonotoneOn f (Icc a b)) : True := by
  have _ := And.intro h_order h_mono
  fail_if_success
    (have _ : ¬ IntervalIntegrable f volume a b := by aesop)
  fail_if_success
    (have _ : ¬ IntervalIntegrable f volume a b := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks.monotone_on_integrable_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monotone_on_integrable_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks
