import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.BolzanoCauchyZeroTheorem
import Aesop

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.BolzanoCauchyZeroTheorem
# Markdown Proof: [[Proof of the Bolzano-Cauchy Zero Theorem]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `ContinuousOn f (Set.Icc a b)` and exhibits the sign-step function
-- `f(x) = -1` for `x ≤ 0` and `f(x) = 1` for `x > 0` on `[-1, 1]`.
/--
Demonstrates that removing the continuity premise allows a function on a non-degenerate
closed interval with opposite signs at the endpoints to admit no zero in `(a, b)`.
-/
lemma bolzano_cauchy_zero_theorem_sensitivity_counterexample :
    ∃ (a b : ℝ) (f : ℝ → ℝ),
      a < b ∧
      f a * f b < 0 ∧
      ¬ ContinuousOn f (Set.Icc a b) ∧
      ¬ (∃ ξ ∈ Set.Ioo a b, f ξ = 0) := by
  classical
  let f : ℝ → ℝ := fun x => if x ≤ 0 then -1 else 1
  refine ⟨-1, 1, f, by norm_num, ?_, ?_, ?_⟩
  · norm_num [f]
  · intro h_cont
    have h_no_zero : ¬ (∃ ξ ∈ Set.Ioo (-1 : ℝ) 1, f ξ = 0) := by
      rintro ⟨ξ, _, h_zero⟩
      dsimp only [f] at h_zero
      split_ifs at h_zero <;> norm_num at h_zero
    have h_sign : f (-1) * f 1 < 0 := by norm_num [f]
    exact h_no_zero (bolzano_cauchy_zero_theorem (-1) 1 f (by norm_num) h_cont h_sign)
  · rintro ⟨ξ, _, h_zero⟩
    dsimp only [f] at h_zero
    split_ifs at h_zero <;> norm_num at h_zero

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (a b : ℝ)
    (f : ℝ → ℝ)
    (h_order : a < b)
    (h_cont : ContinuousOn f (Set.Icc a b))
    (h_sign : f a * f b < 0) : True := by
  have _ := And.intro h_order (And.intro h_cont h_sign)
  fail_if_success
    (have _ : ¬ (∃ ξ ∈ Set.Ioo a b, f ξ = 0) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ ξ ∈ Set.Ioo a b, f ξ = 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks.bolzano_cauchy_zero_theorem_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bolzano_cauchy_zero_theorem_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks
