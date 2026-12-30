/-
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.NonEuclideanNatureOfTheOperatorNorm
# Markdown Proof: [[Proof of Non-Euclidean Nature of the Operator Norm]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.NonEuclideanNatureOfTheOperatorNorm

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- When `dim V = 1` (dropping `1 < dim V`), the operator norm on `ℝ →L[ℝ] ℝ` IS Euclidean,
-- because it satisfies the parallelogram equality (it is isometric to `ℝ`).
/--
Demonstrates that removing the hypothesis `1 < Module.finrank ℝ V` allows a space
(`V = W = ℝ`) whose operator norm satisfies the parallelogram equality.
-/
lemma non_euclidean_operator_norm_sensitivity_counterexample :
    Module.finrank ℝ ℝ = 1 ∧
      ∀ S T : ℝ →L[ℝ] ℝ,
        ‖S + T‖ ^ 2 + ‖S - T‖ ^ 2 = 2 * (‖S‖ ^ 2 + ‖T‖ ^ 2) := by
  refine ⟨Module.finrank_self ℝ, ?_⟩
  intro S T
  have h_op : ∀ A : ℝ →L[ℝ] ℝ, ‖A‖ = |A 1| := fun A => by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound A (abs_nonneg (A 1)) ?_
      intro x
      have : A x = x * A 1 := by
        have := A.map_smul x (1 : ℝ)
        simpa [smul_eq_mul] using this
      rw [this, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
    · have := A.le_opNorm (1 : ℝ)
      simpa [Real.norm_eq_abs] using this
  rw [h_op (S + T), h_op (S - T), h_op S, h_op T]
  simp only [add_apply, sub_apply, sq_abs]
  ring

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (hV : 1 < Module.finrank 𝕜 V)
    (hW : 1 < Module.finrank 𝕜 W) : True := by
  have _ := And.intro hV hW
  fail_if_success
    (have _ :
      ∃ (s : InnerProductSpace.Core 𝕜 (V →L[𝕜] W)),
        ∀ A : V →L[𝕜] W, ‖A‖ = Real.sqrt (RCLike.re (s.inner A A)) := by aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks.non_euclidean_operator_norm_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_euclidean_operator_norm_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks
