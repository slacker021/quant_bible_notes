import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.DifferentialCurvaturePlanar

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.DifferentialCurvaturePlanar
# Markdown Proof: [[Proof of Differential Curvature and Geometric Osculation of Planar Curves]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the non-vanishing premise `hne : deriv (deriv f) x ≠ 0` and exhibits the
-- constant zero function `f(x) = 0` at `x = 0`: `deriv f` is differentiable everywhere,
-- yet `signedCurvature f 0 = 0` and `radiusOfCurvature f 0 = 0` (no positive radius).
/--
Demonstrates that removing `deriv (deriv f) x ≠ 0` allows a twice-differentiable curve
(`f(x) = 0`) whose signed curvature vanishes and whose radius of curvature is not positive.
-/
lemma differential_curvature_planar_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (x : ℝ),
      DifferentiableAt ℝ (deriv f) x ∧
      deriv (deriv f) x = 0 ∧
      signedCurvature f x = 0 ∧
      ¬ (0 < radiusOfCurvature f x) := by
  let f : ℝ → ℝ := fun _ => 0
  have hd1 : deriv f = fun _ => 0 := by
    ext t; simp [f]
  have hdiff2 : DifferentiableAt ℝ (deriv f) 0 := by
    rw [hd1]
    exact differentiableAt_const 0
  have hd2 : deriv (deriv f) 0 = 0 := by
    rw [hd1]; simp
  have hk : signedCurvature f 0 = 0 := by
    rw [signedCurvature_eq f 0 hdiff2, hd2, zero_div]
  refine ⟨f, 0, hdiff2, hd2, hk, ?_⟩
  unfold radiusOfCurvature
  rw [hk]
  norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (f : ℝ → ℝ)
    (x : ℝ)
    (hdiff2 : DifferentiableAt ℝ (deriv f) x)
    (hne : deriv (deriv f) x ≠ 0) : True := by
  have _ : DifferentiableAt ℝ (deriv f) x ∧ deriv (deriv f) x ≠ 0 :=
    ⟨hdiff2, hne⟩
  fail_if_success
    (have _ : signedCurvature f x = 0 := by aesop)
  fail_if_success
    (have _ : radiusOfCurvature f x ≤ 0 := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks.differential_curvature_planar_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differential_curvature_planar_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks
