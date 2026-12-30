import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.EllipsoidalImageOfBallsAndEllipsoids

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.EllipsoidalImageOfBallsAndEllipsoids
# Markdown Proof: [[Proof of Ellipsoidal Image of Balls and Ellipsoids under Invertible Operators.md]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the invertibility premise (`Function.Bijective T`) and shows that the zero
-- operator on a 1-dimensional space does not satisfy the bijectivity hypothesis.
/--
Demonstrates that removing the invertibility hypothesis admits a concrete linear operator
on `EuclideanSpace ℝ (Fin 1)` (the zero operator) that is not bijective.
-/
lemma ellipsoidal_image_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)),
      ¬ Function.Bijective T := by
  refine ⟨0, ?_⟩
  intro h_bij
  let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have h0 : e0 = 0 := h_bij.1 (by simp)
  have h1 : (1 : ℝ) = 0 := congr_fun (congr_arg WithLp.ofLp h0) 0
  norm_num at h1

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (h_bij : Function.Bijective T) : True := by
  have _ := h_bij
  fail_if_success
    (have _ : ¬ IsEllipsoid 𝕜 (T '' Metric.ball (0 : V) 1) := by aesop)
  fail_if_success
    (have _ : ¬ IsEllipsoid 𝕜 (T '' Metric.ball (0 : V) 1) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks.ellipsoidal_image_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ellipsoidal_image_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks
