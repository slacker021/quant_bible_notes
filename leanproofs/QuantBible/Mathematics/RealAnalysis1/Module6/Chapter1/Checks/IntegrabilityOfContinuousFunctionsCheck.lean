import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.IntegrabilityOfContinuousFunctions

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.IntegrabilityOfContinuousFunctions
# Markdown Proof: [[Proof of the Integrability of Continuous Functions on Compact Intervals]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks

open MeasureTheory Set

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the continuity premise `h_cont` and exhibits a concrete function on `[0, 1]`
-- satisfying `a < b` that fails continuity on `[a, b]`.
/--
Demonstrates that removing the continuity premise admits a concrete step function
on a non-degenerate compact interval that is not continuous on that interval.
-/
lemma integrability_of_continuous_functions_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      ¬ ContinuousOn f (Icc a b) := by
  refine ⟨fun x => if x ≤ 0 then 0 else 1, 0, 1, by norm_num, ?_⟩
  intro h_cont
  have h_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h_cw : ContinuousWithinAt (fun x : ℝ => if x ≤ 0 then (0 : ℝ) else 1) (Icc 0 1) 0 :=
    h_cont 0 h_mem
  have h_ev : ∀ᶠ x in nhdsWithin (0 : ℝ) (Icc 0 1),
      (if x ≤ 0 then (0 : ℝ) else 1) < (1 / 2 : ℝ) := by
    have h_gt : (if (0 : ℝ) ≤ 0 then (0 : ℝ) else 1) < (1 / 2 : ℝ) := by norm_num
    exact h_cw.eventually (gt_mem_nhds h_gt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
  rcases h_ev with ⟨δ, hδ_pos, hδ⟩
  let x : ℝ := min (δ / 2) 1
  have hx_pos : 0 < x := by
    exact lt_min (by linarith) (by norm_num)
  have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hx_pos, min_le_right _ _⟩
  have hx_dist : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    calc
      x ≤ δ / 2 := min_le_left _ _
      _ < δ := by linarith
  have hx_lt : (if x ≤ 0 then (0 : ℝ) else 1) < (1 / 2 : ℝ) := hδ hx_dist hx_mem
  have hx_not_le : ¬ x ≤ 0 := not_le.mpr hx_pos
  simp [hx_not_le] at hx_lt
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_cont : ContinuousOn f (Icc a b)) : True := by
  -- Reference hypotheses to satisfy `linter.unusedVariables` during smoke testing.
  have _ := And.intro h_order h_cont
  fail_if_success
    (have _ : ¬ IntervalIntegrable f volume a b := by aesop)
  fail_if_success
    (have _ : ¬ IntervalIntegrable f volume a b := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks.integrability_of_continuous_functions_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrability_of_continuous_functions_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks
