/-
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.ImageOfParallelepipedsAndSvdAlignedBoxes
# Markdown Proof: [[Proof of Image of Parallelepipeds and SVD-Aligned Boxes under Invertible Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.ImageOfParallelepipedsAndSvdAlignedBoxes

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks

open scoped BigOperators

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the invertibility premise on `T` (taking the zero linear map `T = 0` on `ℝ`)
-- and demonstrates that the image of a linearly independent tuple is no longer linearly independent.
/--
Demonstrates that removing invertibility permits a linear map on `ℝ` that sends a
linearly independent basis vector to `0`, destroying linear independence.
-/
lemma image_of_parallelepiped_sensitivity_counterexample :
    ∃ (T : ℝ →ₗ[ℝ] ℝ) (v : Fin 1 → ℝ),
      LinearIndependent ℝ v ∧
      ¬ LinearIndependent ℝ (fun k => T (v k)) := by
  refine ⟨0, fun _ => (1 : ℝ), ?_, ?_⟩
  · exact linearIndependent_unique_iff.mpr one_ne_zero
  · intro h_indep
    have h_ne : (0 : ℝ) ≠ 0 := linearIndependent_unique_iff.mp h_indep
    exact h_ne rfl

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {n : ℕ}
    (T : V ≃ₗ[𝕜] V)
    (u : V)
    (v : Fin n → V)
    (h_indep : LinearIndependent 𝕜 v) : True := by
  have _ := (T, u, v)
  have _ := h_indep
  fail_if_success
    (have _ : ¬ (LinearIndependent 𝕜 (fun k => T (v k))) := by aesop)
  fail_if_success
    (have _ : ¬ (LinearIndependent 𝕜 (fun k => T (v k))) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks.image_of_parallelepiped_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms image_of_parallelepiped_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks
