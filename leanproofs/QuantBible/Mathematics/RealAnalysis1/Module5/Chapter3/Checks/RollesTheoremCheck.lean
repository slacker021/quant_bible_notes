import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.RollesTheorem

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.RollesTheorem
# Markdown Proof: [[Proof of Rolle's Theorem]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the endpoint-equality premise `heq : f a = f b` (taking `f = id` on `[0, 1]`)
-- and shows the conclusion fails because `deriv id ξ = 1 ≠ 0` everywhere.
/--
Demonstrates that removing the boundary equality premise `f a = f b` allows the
conclusion of `rolles_theorem` to fail on `[0, 1]` with `f = id`.
-/
lemma rolles_theorem_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      ContinuousOn f (Set.Icc a b) ∧
      DifferentiableOn ℝ f (Set.Ioo a b) ∧
      ¬ (∃ ξ ∈ Set.Ioo a b, deriv f ξ = 0) := by
  refine ⟨id, 0, 1, by norm_num, continuous_id.continuousOn, differentiable_id.differentiableOn, ?_⟩
  rintro ⟨ξ, _, hξ⟩
  rw [deriv_id] at hξ
  norm_num at hξ

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f : ℝ → ℝ)
    (a b : ℝ)
    (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (heq : f a = f b) : True := by
  have _ : a < b ∧ ContinuousOn f (Set.Icc a b) ∧
      DifferentiableOn ℝ f (Set.Ioo a b) ∧ f a = f b :=
    ⟨hab, hcont, hdiff, heq⟩
  fail_if_success
    (have _ : ¬ (∃ ξ ∈ Set.Ioo a b, deriv f ξ = 0) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ ξ ∈ Set.Ioo a b, deriv f ξ = 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks.rolles_theorem_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rolles_theorem_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks
