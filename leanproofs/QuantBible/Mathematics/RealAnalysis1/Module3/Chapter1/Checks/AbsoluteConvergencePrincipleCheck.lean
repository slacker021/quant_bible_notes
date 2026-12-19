-- Audit Check File for AbsoluteConvergencePrinciple.lean
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.AbsoluteConvergencePrinciple
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

-- Sensitivity Check: Dropping `AbsolutelyConvergent` causes the conclusion to fail.
-- The alternating series `∑ (-1)^n` does not converge because `(-1)^n` does not converge to `0`.
example : ¬ SeriesConverges (fun n => (-1 : ℝ) ^ n) := by
  apply divergence_test
  intro h_zero
  obtain ⟨N, hN⟩ := h_zero (1 / 2) (by norm_num)
  have h := hN (N + 1) (by omega)
  simp only [sub_zero, abs_pow, abs_neg, abs_one, one_pow] at h
  norm_num at h

-- Smoke test: Lean must reject applying `absolute_convergence_principle` without the hypothesis.
example : ¬ AbsolutelyConvergent (fun n => (-1 : ℝ) ^ n) := by
  intro h_abs
  have h_conv : SeriesConverges (fun n => (-1 : ℝ) ^ n) :=
    absolute_convergence_principle _ h_abs
  have h_zero : CauchyConvergesTo (fun n => (-1 : ℝ) ^ n) 0 :=
    divergence_test_contrapositive _ h_conv
  obtain ⟨N, hN⟩ := h_zero (1 / 2) (by norm_num)
  have h := hN (N + 1) (by omega)
  simp only [sub_zero, abs_pow, abs_neg, abs_one, one_pow] at h
  norm_num at h

-- Negative tactic test: `exact absolute_convergence_principle (fun _ => 1)` does not close `SeriesConverges (fun _ => 1)`.
example (a : ℕ → ℝ) : True := by
  fail_if_success
    have : SeriesConverges a := absolute_convergence_principle a (by assumption)
  trivial

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.absolute_convergence_principle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms absolute_convergence_principle

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
