import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.AdjointInjectivitySurjectivityRankNullityDuality

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.AdjointInjectivitySurjectivityRankNullityDuality
# Markdown Proof: [[Proof of Injectivity, Surjectivity, and Rank-Nullity Duality of the Adjoint]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks

-- Audit 1: Hypothesis-Sensitivity Check
-- Demonstrates that the conclusion `Function.Surjective (LinearMap.adjoint T)` is not
-- automatically true without `Function.Injective T`, witnessed by the zero map on `ℝ`.
/--
Demonstrates that omitting injectivity of `T` allows the adjoint to fail to be surjective,
confirming that the injectivity hypothesis is genuinely load-bearing in the implication
`Function.Injective T → Function.Surjective (LinearMap.adjoint T)`.
-/
lemma injective_adjoint_surjective_sensitivity :
    ∃ (T : ℝ →ₗ[ℝ] ℝ),
      ¬ Function.Injective T ∧ ¬ Function.Surjective (LinearMap.adjoint T) := by
  refine ⟨0, ?_, ?_⟩
  · intro h_inj
    have : (0 : ℝ) = 1 := h_inj (by simp)
    norm_num at this
  · intro h_surj
    have h_inj : Function.Injective (0 : ℝ →ₗ[ℝ] ℝ) :=
      (injective_iff_surjective_adjoint (0 : ℝ →ₗ[ℝ] ℝ)).mpr h_surj
    have : (0 : ℝ) = 1 := h_inj (by simp)
    norm_num at this

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (T : V →ₗ[𝕜] W) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ (Function.Injective T ↔ Function.Surjective (LinearMap.adjoint T)) := by aesop)
  fail_if_success
    (have _ : ¬ (Function.Surjective T ↔ Function.Injective (LinearMap.adjoint T)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks.injective_adjoint_surjective_sensitivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injective_adjoint_surjective_sensitivity

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks
