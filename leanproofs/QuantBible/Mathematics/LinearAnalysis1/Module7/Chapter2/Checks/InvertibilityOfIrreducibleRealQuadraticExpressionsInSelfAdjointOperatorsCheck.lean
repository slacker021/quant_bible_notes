import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.InvertibilityOfIrreducibleRealQuadraticExpressionsInSelfAdjointOperators

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.InvertibilityOfIrreducibleRealQuadraticExpressionsInSelfAdjointOperators
# Markdown Proof: [[Proof of Invertibility of Irreducible Real Quadratic Expressions in Self-Adjoint Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the discriminant hypothesis `b ^ 2 < 4 * c` allows
the quadratic expression `T ^ 2 + b • T + c • id` to fail to be bijective:
for `T = id`, `b = 0`, and `c = -1` on `ℝ²`, the expression collapses to the
zero operator.
-/
lemma invertibility_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (b c : ℝ),
      T.IsSymmetric ∧
      ¬ (b ^ 2 < 4 * c) ∧
      ¬ Function.Bijective
        (T ^ 2 + (b : ℝ) • T + (c : ℝ) • (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨LinearMap.id, 0, -1, ?_, by norm_num, ?_⟩
  · intro x y
    rfl
  · intro h_bij
    have h_eq :
        (LinearMap.id ^ 2 + (0 : ℝ) • LinearMap.id + (-1 : ℝ) • LinearMap.id :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) 0 =
        (LinearMap.id ^ 2 + (0 : ℝ) • LinearMap.id + (-1 : ℝ) • LinearMap.id :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace.single 0 1) := by
      simp [sq]
    have h_zero : (0 : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 1 := h_bij.1 h_eq
    have h_coord := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h_zero
    simp at h_coord

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (b c : ℝ)
    (h_sa : T.IsSymmetric)
    (h_disc : b ^ 2 < 4 * c) : True := by
  have _ := h_sa
  have _ := h_disc
  fail_if_success
    (have _ : ¬ Function.Bijective
      (T ^ 2 + (b : 𝕜) • T + (c : 𝕜) • (LinearMap.id : V →ₗ[𝕜] V)) := by aesop)
  fail_if_success
    (have _ : ¬ Function.Bijective
      (T ^ 2 + (b : 𝕜) • T + (c : 𝕜) • (LinearMap.id : V →ₗ[𝕜] V)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
set_option linter.style.longLine false in
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks.invertibility_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invertibility_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks
