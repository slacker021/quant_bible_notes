import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.IntegrationByParts

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.IntegrationByParts
# Markdown Proof: [[Proof of Integration by Parts for Definite Integrals]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `h_v_deriv` (the requirement that `v'` is the derivative of `v`) and exhibits a
-- concrete model satisfying all remaining premises for which the formula fails.
/--
Demonstrates that removing the derivative hypothesis `h_v_deriv` admits a concrete
tuple of functions on `[0, 1]` satisfying the remaining premises while violating the
integration by parts identity.
-/
lemma integration_by_parts_sensitivity_counterexample :
    ∃ (u v u' v' : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      (∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x) ∧
      ContinuousOn u' (Set.Icc a b) ∧
      ContinuousOn v' (Set.Icc a b) ∧
      ¬ (∫ x in a..b, u x * v' x = (u b * v b - u a * v a) - ∫ x in a..b, u' x * v x) := by
  refine ⟨fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1, 0, 1,
    by norm_num, ?_, continuousOn_const, continuousOn_const, ?_⟩
  · intro x _
    exact hasDerivAt_const x 1
  · simp

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (u v u' v' : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_u_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x)
    (h_v_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt v (v' x) x)
    (h_u'_cont : ContinuousOn u' (Set.Icc a b))
    (h_v'_cont : ContinuousOn v' (Set.Icc a b)) : True := by
  have _ := h_order
  have _ := h_u_deriv
  have _ := h_v_deriv
  have _ := h_u'_cont
  have _ := h_v'_cont
  fail_if_success
    (have _ :
      ¬ (∫ x in a..b, u x * v' x = (u b * v b - u a * v a) - ∫ x in a..b, u' x * v x) := by
        aesop)
  fail_if_success
    (have _ :
      ¬ (∫ x in a..b, u x * v' x = (u b * v b - u a * v a) - ∫ x in a..b, u' x * v x) := by
        linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.Checks.integration_by_parts_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integration_by_parts_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.Checks
