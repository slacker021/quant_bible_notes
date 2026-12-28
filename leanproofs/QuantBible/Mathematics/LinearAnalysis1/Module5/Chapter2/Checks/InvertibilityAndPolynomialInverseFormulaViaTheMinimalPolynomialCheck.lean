import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.InvertibilityAndPolynomialInverseFormulaViaTheMinimalPolynomial

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2
  .InvertibilityAndPolynomialInverseFormulaViaTheMinimalPolynomial
# Markdown Proof: [[Proof of Invertibility and Polynomial Inverse Formula via the Minimal Polynomial]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample (dropping invertibility fails
  Part 1's nonzero constant term condition and Part 3's span condition) and automated-solver
  smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.Checks

open Polynomial

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- For the zero operator T = 0 on ℝ, T is not invertible, (minpoly ℝ T).eval 0 = 0,
-- and 1 ∉ span(T).
/--
Demonstrates that invertibility is genuinely necessary: on `ℝ`, the zero operator satisfies
`(minpoly ℝ 0).eval 0 = 0`, is not bijective, and does not have `1 ∈ span(0)`.
-/
lemma invertibility_sensitivity_counterexample :
    ∃ (T : ℝ →ₗ[ℝ] ℝ),
      ¬ Function.Bijective T ∧
      (minpoly ℝ T).eval 0 = 0 ∧
      (1 : ℝ →ₗ[ℝ] ℝ) ∉
        Submodule.span ℝ (Set.range fun k : Fin (Module.finrank ℝ ℝ) => T ^ (k.val + 1)) := by
  let T : ℝ →ₗ[ℝ] ℝ := 0
  have h_not_bij : ¬ Function.Bijective T := by
    intro h
    have h01 : (0 : ℝ) = 1 := h.1 (by simp [T])
    exact zero_ne_one h01
  have h_eval : (minpoly ℝ T).eval 0 = 0 :=
    (not_invertible_iff_minpoly_eval_zero T).mp h_not_bij
  have h_not_span :
      (1 : ℝ →ₗ[ℝ] ℝ) ∉
        Submodule.span ℝ (Set.range fun k : Fin (Module.finrank ℝ ℝ) => T ^ (k.val + 1)) := by
    intro h
    exact h_not_bij ((invertible_iff_one_mem_span_powers T).mpr h)
  exact ⟨T, h_not_bij, h_eval, h_not_span⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : V →ₗ[𝔽] V) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ (¬ Function.Bijective T ↔ (minpoly 𝔽 T).eval 0 = 0) := by aesop)
  fail_if_success
    (have _ : ¬ (¬ Function.Bijective T ↔ (minpoly 𝔽 T).eval 0 = 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
set_option linter.style.longLine false in
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.Checks.invertibility_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.Checks.invertibility_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.Checks
