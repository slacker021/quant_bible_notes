import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.LandauKolmogorovInequalities

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.LandauKolmogorovInequalities
# Markdown Proof: [[Proof of the Landau-Kolmogorov Derivative Inequalities]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the uniform bound `hbound0 : ∀ x, |f x| ≤ M₀` (taking `f = id`, `M₀ = 0`, `M₂ = 0`)
-- and shows the conclusion of `landau_kolmogorov_prop1` fails because `|deriv id 0| = 1 > 0`.
/--
Demonstrates that removing the uniform bound `∀ x, |f x| ≤ M₀` allows the
conclusion of `landau_kolmogorov_prop1` to fail with `f = id`, `M₀ = 0`, `M₂ = 0`.
-/
lemma landau_kolmogorov_prop1_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (M₀ M₂ : ℝ),
      0 ≤ M₀ ∧ 0 ≤ M₂ ∧
      Differentiable ℝ f ∧
      Differentiable ℝ (deriv f) ∧
      (∀ x, |deriv (deriv f) x| ≤ M₂) ∧
      ¬ (∀ x, |deriv f x| ≤ Real.sqrt (2 * M₀ * M₂)) := by
  refine ⟨id, 0, 0, le_rfl, le_rfl, differentiable_id, ?_, ?_, ?_⟩
  · have h1 : deriv (id : ℝ → ℝ) = fun _ => 1 := by ext t; exact deriv_id t
    rw [h1]
    exact differentiable_const 1
  · intro x
    have h1 : deriv (id : ℝ → ℝ) = fun _ => 1 := by ext t; exact deriv_id t
    rw [h1, deriv_const, abs_zero]
  · intro h
    have h0 := h 0
    rw [deriv_id] at h0
    norm_num at h0

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f : ℝ → ℝ) (M₀ M₂ : ℝ)
    (hM₀ : 0 ≤ M₀) (hM₂ : 0 ≤ M₂)
    (hdiff1 : Differentiable ℝ f)
    (hdiff2 : Differentiable ℝ (deriv f))
    (hbound0 : ∀ x, |f x| ≤ M₀)
    (hbound2 : ∀ x, |deriv (deriv f) x| ≤ M₂) : True := by
  have _ : 0 ≤ M₀ ∧ 0 ≤ M₂ ∧ Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
      (∀ x, |f x| ≤ M₀) ∧ (∀ x, |deriv (deriv f) x| ≤ M₂) :=
    ⟨hM₀, hM₂, hdiff1, hdiff2, hbound0, hbound2⟩
  fail_if_success
    (have _ : ¬ (∀ x, |deriv f x| ≤ Real.sqrt (2 * M₀ * M₂)) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ x, |deriv f x| ≤ Real.sqrt (2 * M₀ * M₂)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks.landau_kolmogorov_prop1_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms landau_kolmogorov_prop1_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks
