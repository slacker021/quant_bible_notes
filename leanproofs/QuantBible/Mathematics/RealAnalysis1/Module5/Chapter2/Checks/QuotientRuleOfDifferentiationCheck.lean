import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.QuotientRuleOfDifferentiation

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.QuotientRuleOfDifferentiation
# Markdown Proof: [[Proof of The Quotient Rule of Differentiation]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the nonzero-denominator premise `hg_ne : g x₀ ≠ 0` and exhibits `f x = 1`, `g x = x`
-- at `x₀ = 0`, where `f / g = fun x => 1 / x` is not differentiable at `0`.
/--
Demonstrates that removing the nonzero-denominator premise admits concrete differentiable
functions `f x = 1` and `g x = x` at `x₀ = 0` for which the quotient rule conclusion fails.
-/
lemma quotient_rule_of_differentiation_sensitivity_counterexample :
    ∃ (f g : ℝ → ℝ) (f' g' x₀ : ℝ),
      HasDerivAt f f' x₀ ∧
      HasDerivAt g g' x₀ ∧
      ¬ HasDerivAt (fun x => f x / g x) ((f' * g x₀ - f x₀ * g') / (g x₀) ^ 2) x₀ := by
  refine ⟨fun _ => 1, fun x => x, 0, 1, 0, hasDerivAt_const 0 1, hasDerivAt_id 0, ?_⟩
  intro h_deriv
  have h_cont : ContinuousAt (fun x : ℝ => (1 : ℝ) / x) 0 := h_deriv.continuousAt
  rw [Metric.continuousAt_iff] at h_cont
  obtain ⟨δ, hδ, h_close⟩ := h_cont 1 (by norm_num)
  let x : ℝ := min (δ / 2) (1 / 2)
  have hx_pos : 0 < x := lt_min (half_pos hδ) (by norm_num)
  have hx_lt_δ : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hx_le_half : x ≤ 1 / 2 := min_le_right _ _
  have h_val : dist ((1 : ℝ) / x) ((1 : ℝ) / 0) < 1 := h_close hx_lt_δ
  rw [div_zero, Real.dist_eq, sub_zero, abs_of_pos (div_pos one_pos hx_pos)] at h_val
  have h_ge : (2 : ℝ) ≤ 1 / x := by
    rw [le_div_iff₀ hx_pos]
    linarith
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f g : ℝ → ℝ)
    (f' g' x₀ : ℝ)
    (hf : HasDerivAt f f' x₀)
    (hg : HasDerivAt g g' x₀)
    (hg_ne : g x₀ ≠ 0) : True := by
  have _ : HasDerivAt f f' x₀ ∧ HasDerivAt g g' x₀ ∧ g x₀ ≠ 0 := ⟨hf, hg, hg_ne⟩
  fail_if_success
    (have _ : ¬ HasDerivAt (fun x => f x / g x) ((f' * g x₀ - f x₀ * g') / (g x₀) ^ 2) x₀ := by
      aesop)
  fail_if_success
    (have _ : ¬ HasDerivAt (fun x => f x / g x) ((f' * g x₀ - f x₀ * g') / (g x₀) ^ 2) x₀ := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks.quotient_rule_of_differentiation_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quotient_rule_of_differentiation_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks
