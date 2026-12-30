import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.PolarDecomposition

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.PolarDecomposition
# Markdown Proof: [[Proof of Polar Decomposition]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks

open scoped InnerProductSpace

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the injectivity/invertibility premise `h_inj` and exhibits the zero operator on `ℝ`
-- admitting two distinct unitary factors `S₁ = id` and `S₂ = -id` with `T = Sᵢ ∘ₗ P`.
/--
Demonstrates that removing the invertibility hypothesis from
`polar_decomposition_unique_unitary_of_invertible` allows two distinct unitary
operators yielding the same right polar decomposition.
-/
lemma polar_decomposition_unitary_sensitivity_counterexample :
    ∃ (T P S₁ S₂ : ℝ →ₗ[ℝ] ℝ),
      P.IsPositive ∧
      P * P = LinearMap.adjoint T ∘ₗ T ∧
      LinearMap.adjoint S₁ ∘ₗ S₁ = LinearMap.id ∧
      LinearMap.adjoint S₂ ∘ₗ S₂ = LinearMap.id ∧
      T = S₁ ∘ₗ P ∧
      T = S₂ ∘ₗ P ∧
      S₁ ≠ S₂ := by
  refine ⟨0, 0, LinearMap.id, -LinearMap.id, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro u v
      simp
    · intro v
      simp
  · ext
    simp
  · ext
    simp
  · ext
    simp [map_neg]
  · ext
    simp
  · ext
    simp
  · intro h
    have h1 := LinearMap.congr_fun h 1
    simp at h1
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    (T P S₁ S₂ : V →ₗ[𝔽] V)
    (hP_sq : P * P = LinearMap.adjoint T ∘ₗ T)
    (h_inj : Function.Injective T)
    (h₁ : T = S₁ ∘ₗ P)
    (h₂ : T = S₂ ∘ₗ P) : True := by
  have _ := And.intro hP_sq (And.intro h_inj (And.intro h₁ h₂))
  fail_if_success
    (have _ : S₁ ≠ S₂ := by aesop)
  fail_if_success
    (have _ : S₁ ≠ S₂ := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks.polar_decomposition_unitary_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polar_decomposition_unitary_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks
