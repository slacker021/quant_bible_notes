import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.UniquenessOfClosestPoints

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module6.Chapter1.UniquenessOfClosestPoints
# Markdown Proof:
  [[Proof of Uniqueness of Closest Points on Midpoint-Convex Sets and the Unit Sphere]]
# Purpose: Automated-solver smoke test for uniqueness of closest points.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module6.Chapter1.Checks

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (E : Set V)
    (hE : ∀ u ∈ E, ∀ v ∈ E, ((1 / 2 : ℝ) : 𝕜) • (u + v) ∈ E)
    (w u₁ u₂ : V)
    (hu₁ : u₁ ∈ E) (hu₂ : u₂ ∈ E)
    (hmin₁ : ∀ x ∈ E, ‖w - u₁‖ ≤ ‖w - x‖)
    (hmin₂ : ∀ x ∈ E, ‖w - u₂‖ ≤ ‖w - x‖) : True := by
  have _ := And.intro hE (And.intro hu₁ (And.intro hu₂ (And.intro hmin₁ hmin₂)))
  fail_if_success (have _ : u₁ ≠ u₂ := by aesop)
  fail_if_success (have _ : u₁ ≠ u₂ := by linarith)
  trivial

example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (v u : V) (hv : v ≠ 0) (hu : ‖u‖ = 1) : True := by
  have _ := And.intro hv hu
  fail_if_success (have _ : ‖v - u‖ < ‖v - ((‖v‖⁻¹ : ℝ) : 𝕜) • v‖ := by aesop)
  fail_if_success (have _ : ‖v - u‖ < ‖v - ((‖v‖⁻¹ : ℝ) : 𝕜) • v‖ := by linarith)
  trivial

end QuantBible.LinearAnalysis1.Module6.Chapter1.Checks
