import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.StrictMonotonicityIsolatedZeros

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.StrictMonotonicityIsolatedZeros
# Markdown Proof: [[Proof of Strict Monotonicity Under Isolated Stationary Zeros]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the isolated-zeros premise `hno_open` and exhibits the constant function `f(x) = 0`
-- on `(0, 1)`, which is differentiable with `f'(x) = 0 ≥ 0` everywhere, yet is NOT strictly
-- increasing on `(0, 1)`.
/--
Demonstrates that removing the premise that the stationary zero set contains no non-empty
open subinterval admits a differentiable function with `deriv f x ≥ 0` on `(a, b)` that
fails to be strictly increasing.
-/
lemma strict_monotonicity_isolated_zeros_sensitivity_counterexample :
    ∃ (a b : ℝ) (f : ℝ → ℝ),
      a < b ∧
      DifferentiableOn ℝ f (Set.Ioo a b) ∧
      (∀ x ∈ Set.Ioo a b, 0 ≤ deriv f x) ∧
      ¬ StrictMonoOn f (Set.Ioo a b) := by
  refine ⟨0, 1, fun _ => 0, by norm_num, differentiableOn_const 0, ?_, ?_⟩
  · intro x _
    rw [deriv_const]
  · intro hsm
    have hlt := hsm (show (0.25 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
      (show (0.75 : ℝ) ∈ Set.Ioo 0 1 by norm_num) (by norm_num)
    norm_num at hlt

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (a b : ℝ)
    (f : ℝ → ℝ)
    (hab : a < b)
    (hf : DifferentiableOn ℝ f (Set.Ioo a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, 0 ≤ deriv f x)
    (hno_open : ¬ ∃ α β : ℝ, α < β ∧ Set.Ioo α β ⊆ {x ∈ Set.Ioo a b | deriv f x = 0}) :
    True := by
  have _ : a < b ∧ DifferentiableOn ℝ f (Set.Ioo a b) ∧
      (∀ x ∈ Set.Ioo a b, 0 ≤ deriv f x) ∧
      (¬ ∃ α β : ℝ, α < β ∧ Set.Ioo α β ⊆ {x ∈ Set.Ioo a b | deriv f x = 0}) :=
    ⟨hab, hf, hderiv, hno_open⟩
  fail_if_success
    (have _ : ¬ StrictMonoOn f (Set.Ioo a b) := by aesop)
  fail_if_success
    (have _ : ¬ StrictMonoOn f (Set.Ioo a b) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks.strict_monotonicity_isolated_zeros_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strict_monotonicity_isolated_zeros_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks
