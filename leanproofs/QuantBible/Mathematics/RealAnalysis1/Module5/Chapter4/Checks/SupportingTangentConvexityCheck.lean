import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.SupportingTangentConvexity

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.SupportingTangentConvexity
# Markdown Proof: [[Proof of Supporting Tangent Characterization of Convexity]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Shows that without convexity (e.g., for the concave differentiable function `f(x) = -x^2`
-- on the open convex set `Set.univ`), the supporting tangent inequality fails strictly.
/--
Demonstrates that removing the convexity hypothesis allows a differentiable function
`f(x) = -x^2` on `Set.univ` whose tangent line at `x₀ = 0` lies strictly above `f(1)`.
-/
lemma supporting_tangent_sensitivity_counterexample :
    ∃ (s : Set ℝ) (f : ℝ → ℝ),
      IsOpen s ∧
      Convex ℝ s ∧
      DifferentiableOn ℝ f s ∧
      ∃ x₀ ∈ s, ∃ x ∈ s, f x < f x₀ + deriv f x₀ * (x - x₀) := by
  let s : Set ℝ := Set.univ
  let f : ℝ → ℝ := fun x => -(x ^ 2)
  have hf : DifferentiableOn ℝ f s :=
    ((differentiable_pow 2).neg).differentiableOn
  refine ⟨s, f, isOpen_univ, convex_univ, hf, 0, Set.mem_univ 0, 1, Set.mem_univ 1, ?_⟩
  have hderiv : deriv f 0 = 0 := by
    dsimp only [f]
    simp [deriv.neg, deriv_pow]
  rw [hderiv]
  dsimp only [f]
  norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s)
    (hconv : ConvexOn ℝ s f) : True := by
  have _ : IsOpen s ∧ Convex ℝ s ∧ DifferentiableOn ℝ f s ∧ ConvexOn ℝ s f :=
    ⟨hs_open, hs_conv, hf, hconv⟩
  fail_if_success
    (have _ : ¬ ∀ x₀ ∈ s, ∀ x ∈ s, f x₀ + deriv f x₀ * (x - x₀) ≤ f x := by aesop)
  fail_if_success
    (have _ : ¬ ∀ x₀ ∈ s, ∀ x ∈ s, f x₀ + deriv f x₀ * (x - x₀) ≤ f x := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks.supporting_tangent_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms supporting_tangent_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks
