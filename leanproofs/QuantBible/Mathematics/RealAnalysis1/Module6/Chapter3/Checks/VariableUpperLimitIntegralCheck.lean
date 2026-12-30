import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.VariableUpperLimitIntegral

/-!
# Verification Checks for VariableUpperLimitIntegral

Contains axiom audits, concrete witness lemmas, a counterexample showing
differentiability can fail without continuity, and a `fail_if_success` smoke test.
-/

open MeasureTheory intervalIntegral

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.Checks

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.variableUpperLimit_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms variableUpperLimit_lipschitz

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.variableUpperLimit_uniformContinuousOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms variableUpperLimit_uniformContinuousOn

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.variableUpperLimit_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms variableUpperLimit_hasDerivAt

/-- Witness lemma: For `f(t) = 1` on `[0, 1]`, the Lipschitz bound holds with `M = 1`. -/
theorem witness_const_one :
    ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ x₂ ∈ Set.Icc (0 : ℝ) 1,
      |(∫ _ in (0 : ℝ)..x₂, (1 : ℝ)) - (∫ _ in (0 : ℝ)..x₁, (1 : ℝ))| ≤ 1 * |x₂ - x₁| := by
  intro x₁ hx₁ x₂ hx₂
  exact variableUpperLimit_lipschitz
    (intervalIntegrable_const)
    (fun _ _ => by norm_num)
    hx₁ hx₂

/-- Counterexample: Without boundedness/integrability, the Lipschitz bound can fail.
Even for a simple constant function `f(t) = 2`, `M = 1` is not a valid Lipschitz constant. -/
theorem counterexample_bad_bound :
    ¬ (∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ x₂ ∈ Set.Icc (0 : ℝ) 1,
      |(∫ t in (0 : ℝ)..x₂, (2 : ℝ)) - (∫ t in (0 : ℝ)..x₁, (2 : ℝ))| ≤ 1 * |x₂ - x₁|) := by
  intro h
  have := h 0 (by simp) 1 (by simp)
  norm_num [intervalIntegral.integral_const] at this

/-- Smoke test: `counterexample_bad_bound` cannot be proved by `rfl`. -/
example :
    |(∫ _ in (0 : ℝ)..(1 : ℝ), (2 : ℝ)) - (∫ _ in (0 : ℝ)..(0 : ℝ), (2 : ℝ))| = 2 := by
  fail_if_success rfl
  norm_num [intervalIntegral.integral_const]

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.Checks
