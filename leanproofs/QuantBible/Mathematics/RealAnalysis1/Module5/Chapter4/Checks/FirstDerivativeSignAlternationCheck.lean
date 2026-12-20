import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.FirstDerivativeSignAlternation

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.FirstDerivativeSignAlternation
# Markdown Proof: [[Proof of First-Derivative Sign-Alternation Criterion]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the continuity premise `hcont : ContinuousOn f (Set.Ioo (x₀ - δ) (x₀ + δ))`
-- and exhibits `f x = if x = 0 then -1 else -(x^2)` on `(-1, 1)`.
-- Away from `0`, `f` agrees locally with `-(x^2)`, so `f'(x) > 0` on `(-1, 0)` and
-- `f'(x) < 0` on `(0, 1)`, yet `f 0 = -1 < -1/4 = f (1/2)`, so `0` is NOT a strict local max.
/--
Demonstrates that removing the continuity premise at `x₀` admits a function `f`
differentiable on `(-1, 1) \ {0}` with `f'(x) > 0` on `(-1, 0)` and `f'(x) < 0` on `(0, 1)`,
yet `x₀ = 0` is not a strict local maximum of `f`.
-/
lemma first_derivative_sign_alternation_sensitivity_counterexample :
    ∃ (x₀ δ : ℝ) (f : ℝ → ℝ),
      0 < δ ∧
      DifferentiableOn ℝ f (Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}) ∧
      (∀ x ∈ Set.Ioo (x₀ - δ) x₀, 0 < deriv f x) ∧
      (∀ x ∈ Set.Ioo x₀ (x₀ + δ), deriv f x < 0) ∧
      ¬ (∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}, f x < f x₀) := by
  let f : ℝ → ℝ := fun x => if x = 0 then -1 else -(x ^ 2)
  have hev_eq : ∀ x : ℝ, x ≠ 0 → f =ᶠ[nhds x] -(fun y => y ^ 2) := by
    intro x hx
    have hmem : ({0}ᶜ : Set ℝ) ∈ nhds x := isOpen_compl_singleton.mem_nhds hx
    exact Filter.eventually_of_mem hmem fun y hy => by
      dsimp only [f]
      exact ite_eq_right hy
  have hdiff : DifferentiableOn ℝ f (Set.Ioo (0 - 1 : ℝ) (0 + 1) \ {0}) := by
    intro x hx
    have hd : DifferentiableAt ℝ (fun y : ℝ => -(y ^ 2)) x :=
      ((differentiable_pow 2).neg).differentiableAt
    exact (hd.congr_of_eventuallyEq (hev_eq x hx.2)).differentiableWithinAt
  have hderiv : ∀ x : ℝ, x ≠ 0 → deriv f x = -(2 * x) := by
    intro x hx
    rw [(hev_eq x hx).deriv_eq, deriv.neg, deriv_pow_field]
    simp [mul_comm]
  refine ⟨0, 1, f, by norm_num, hdiff, ?_, ?_, ?_⟩
  · intro x hx
    rw [hderiv x (ne_of_lt hx.2)]
    linarith [hx.2]
  · intro x hx
    rw [hderiv x (ne_of_gt hx.1)]
    linarith [hx.1]
  · intro hall
    have h := hall (1 / 2) ⟨by norm_num, by norm_num⟩
    dsimp only [f] at h
    norm_num at h

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (x₀ δ : ℝ)
    (f : ℝ → ℝ)
    (hδ : 0 < δ)
    (hcont : ContinuousOn f (Set.Ioo (x₀ - δ) (x₀ + δ)))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}))
    (hleft : ∀ x ∈ Set.Ioo (x₀ - δ) x₀, 0 < deriv f x)
    (hright : ∀ x ∈ Set.Ioo x₀ (x₀ + δ), deriv f x < 0) : True := by
  have _ : 0 < δ ∧ ContinuousOn f (Set.Ioo (x₀ - δ) (x₀ + δ)) ∧
      DifferentiableOn ℝ f (Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}) ∧
      (∀ x ∈ Set.Ioo (x₀ - δ) x₀, 0 < deriv f x) ∧
      (∀ x ∈ Set.Ioo x₀ (x₀ + δ), deriv f x < 0) :=
    ⟨hδ, hcont, hdiff, hleft, hright⟩
  fail_if_success
    (have _ : ¬ (∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}, f x < f x₀) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}, f x < f x₀) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks.first_derivative_sign_alternation_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_derivative_sign_alternation_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks
