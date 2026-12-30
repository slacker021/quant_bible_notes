import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.GeneralizedFirstMeanValueTheorem

/-!
# Audit File for: GeneralizedFirstMeanValueTheorem
# Module: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.GeneralizedFirstMeanValueTheorem
# Markdown Proof: [[Proof of the Generalized First Mean-Value Theorem for Integrals]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks

open MeasureTheory Set

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the non-sign-changing weight premise `h_sign` and exhibits concrete
-- continuous functions on `[-1, 1]` where `∫ f * g ≠ μ * ∫ g` for all `μ`.
/--
Demonstrates that removing the non-sign-changing hypothesis on `g` allows
`f(x) = g(x) = x` on `[-1, 1]`, for which `∫ g = 0` while `∫ f * g = 2 / 3 ≠ 0`.
-/
lemma generalized_first_mvt_sensitivity_counterexample :
    ∃ (f g : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      ContinuousOn f (Icc a b) ∧
      IntervalIntegrable g volume a b ∧
      IntervalIntegrable (fun x => f x * g x) volume a b ∧
      ¬ (∃ μ : ℝ, (∫ x in a..b, f x * g x) = μ * (∫ x in a..b, g x)) := by
  refine ⟨fun x => x, fun x => x, -1, 1, by norm_num, continuousOn_id, ?_, ?_, ?_⟩
  · exact continuousOn_id.intervalIntegrable_of_Icc (by norm_num)
  · exact (continuousOn_id.mul continuousOn_id).intervalIntegrable_of_Icc (by norm_num)
  · rintro ⟨μ, h_eq⟩
    have h_int_g : (∫ x in (-1 : ℝ)..1, x) = 0 := by
      rw [integral_id]
      norm_num
    have h_int_fg : (∫ x in (-1 : ℝ)..1, x * x) = 2 / 3 := by
      have h_pow : (fun x : ℝ => x * x) = (fun x : ℝ => x ^ 2) := by
        ext x
        ring
      rw [h_pow, integral_pow]
      norm_num
    rw [h_int_g, h_int_fg, mul_zero] at h_eq
    norm_num at h_eq

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f g : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_cont : ContinuousOn f (Icc a b))
    (h_int_g : IntervalIntegrable g volume a b)
    (h_int_fg : IntervalIntegrable (fun x => f x * g x) volume a b)
    (h_sign : (∀ x ∈ Icc a b, 0 ≤ g x) ∨ (∀ x ∈ Icc a b, g x ≤ 0)) : True := by
  -- Reference hypotheses to satisfy `linter.unusedVariables` during smoke testing.
  have _ := h_order
  have _ := h_cont
  have _ := h_int_g
  have _ := h_int_fg
  have _ := h_sign
  fail_if_success
    (have _ : ¬ (∃ ξ ∈ Icc a b, (∫ x in a..b, f x * g x) = f ξ * (∫ x in a..b, g x)) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ ξ ∈ Icc a b, (∫ x in a..b, f x * g x) = f ξ * (∫ x in a..b, g x)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks.generalized_first_mvt_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_first_mvt_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks
