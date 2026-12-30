import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.GeneralizedOrientationAdditivity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.GeneralizedOrientationAdditivity
# Markdown Proof: [[Proof of the Generalized Orientation Additivity Formula]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks

open MeasureTheory intervalIntegral

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the interval-integrability premise `h_int` and exhibits a concrete
-- non-integrable function `f x = x⁻¹` on `J = Set.Icc (-1) 1` where
-- `IntervalIntegrable f volume 0 1` fails.
/--
Demonstrates that removing the interval-integrability premise admits a concrete
real function on a non-degenerate closed interval whose subinterval integral is
not `IntervalIntegrable`.
-/
lemma generalized_orientation_additivity_sensitivity_counterexample :
    ∃ (J : Set ℝ) (f : ℝ → ℝ) (a b c : ℝ),
      J.OrdConnected ∧
      a ∈ J ∧ b ∈ J ∧ c ∈ J ∧
      ¬ (∀ u v : ℝ, u ∈ J → v ∈ J → u ≤ v → IntervalIntegrable f volume u v) := by
  refine ⟨Set.Icc (-1 : ℝ) 1, fun x => x⁻¹, -1, 0, 1, Set.ordConnected_Icc,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro h_int
  have h_01 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 :=
    h_int 0 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h_not : ¬ IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 :=
    by simp [intervalIntegrable_inv_iff]
  exact h_not h_01

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (J : Set ℝ)
    (f : ℝ → ℝ)
    (h_interval : J.OrdConnected)
    (h_int : ∀ u v : ℝ, u ∈ J → v ∈ J → u ≤ v → IntervalIntegrable f volume u v)
    (a b c : ℝ)
    (ha : a ∈ J)
    (hb : b ∈ J)
    (hc : c ∈ J) : True := by
  have _ := h_interval
  have _ := h_int
  have _ := ha
  have _ := hb
  have _ := hc
  fail_if_success
    (have _ : (∫ x in a..b, f x) ≠ (∫ x in a..c, f x) + (∫ x in c..b, f x) := by aesop)
  fail_if_success
    (have _ : (∫ x in a..b, f x) ≠ (∫ x in a..c, f x) + (∫ x in c..b, f x) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks.generalized_orientation_additivity_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_orientation_additivity_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks
