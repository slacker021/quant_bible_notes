import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.PreservationUnderComplexification

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module3.Chapter2.PreservationUnderComplexification
# Markdown Proof:
  [[Proof of Preservation of Linearity Injectivity and Surjectivity under Complexification]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that omitting injectivity of `T` yields a concrete real-linear map
(the zero map on `ℝ`) whose complexification fails to be injective.
-/
lemma complexification_injectivity_sensitivity_counterexample :
    ∃ (T : ℝ →ₗ[ℝ] ℝ),
      ¬ Function.Injective T ∧
      ¬ Function.Injective (complexifyMap T) := by
  refine ⟨0, ?_, ?_⟩
  · intro h_inj
    have h_eq : (0 : ℝ) = 1 := h_inj rfl
    norm_num at h_eq
  · intro h_inj
    exact absurd ((proposition_2 (0 : ℝ →ₗ[ℝ] ℝ)).mp h_inj) (by
      intro h_t_inj
      have h_eq : (0 : ℝ) = 1 := h_t_inj rfl
      norm_num at h_eq)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (T : V →ₗ[ℝ] W) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ (Function.Injective (complexifyMap T) ↔ Function.Injective T) := by aesop)
  fail_if_success
    (have _ : ¬ (Function.Injective (complexifyMap T) ↔ Function.Injective T) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.Checks.complexification_injectivity_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complexification_injectivity_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module3.Chapter2.Checks
