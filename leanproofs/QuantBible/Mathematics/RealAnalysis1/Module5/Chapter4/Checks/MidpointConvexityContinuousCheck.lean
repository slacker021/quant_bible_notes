import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.MidpointConvexityContinuous

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.MidpointConvexityContinuous
# Markdown Proof: [[Proof of Midpoint-Convexity Characterization of Continuous Mappings]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the midpoint-convexity premise (taking the smooth concave function `f(x) = -x ^ 2`
-- on `Set.Ioo 0 2`) and proves that `ConvexOn ℝ (Set.Ioo 0 2) f` fails.
/--
Demonstrates that removing the midpoint-convexity premise from
`midpoint_convex_continuous_convexOn_Ioo` admits a continuous function on a non-empty open interval
that is not convex.
-/
lemma midpoint_convex_continuous_sensitivity_counterexample :
    ∃ (a b : ℝ) (f : ℝ → ℝ),
      a < b ∧
      ContinuousOn f (Set.Ioo a b) ∧
      ¬ ConvexOn ℝ (Set.Ioo a b) f := by
  refine ⟨0, 2, fun x => -(x ^ 2), by norm_num, (continuous_pow 2).neg.continuousOn, ?_⟩
  intro hconv
  have h := hconv.2 (show (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 by norm_num)
    (show (3 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  norm_num [smul_eq_mul] at h

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {s : Set ℝ}
    {f : ℝ → ℝ}
    (hs : Convex ℝ s)
    (hcont : ContinuousOn f s)
    (hmid : ∀ x₁ ∈ s, ∀ x₂ ∈ s, f ((x₁ + x₂) / 2) ≤ (f x₁ + f x₂) / 2) : True := by
  have _ := And.intro hs (And.intro hcont hmid)
  fail_if_success
    (have _ : ¬ ConvexOn ℝ s f := by
      aesop)
  fail_if_success
    (have _ : ¬ ConvexOn ℝ s f := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks.midpoint_convex_continuous_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms midpoint_convex_continuous_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks
