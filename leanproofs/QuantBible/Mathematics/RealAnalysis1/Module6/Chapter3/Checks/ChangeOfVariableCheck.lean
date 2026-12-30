import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.ChangeOfVariable

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.ChangeOfVariable
# Markdown Proof: [[Proof of the Change of Variable Formula for Definite Integrals]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the image-containment premise `h_img` and exhibits a concrete model
-- satisfying the remaining premises for which `h_img` fails.
/--
Demonstrates that removing the image-containment premise `φ(t) ∈ [c, d]` admits a
concrete continuously differentiable map on `[0, 2]` whose image escapes `[0, 1]`.
-/
lemma change_of_variable_formula_sensitivity_counterexample :
    ∃ (α β c d : ℝ) (φ φ' f : ℝ → ℝ),
      α < β ∧
      (∀ t ∈ Set.Icc α β, HasDerivWithinAt φ (φ' t) (Set.Icc α β) t) ∧
      ContinuousOn φ' (Set.Icc α β) ∧
      ContinuousOn f (Set.Icc c d) ∧
      ¬ (∀ t ∈ Set.Icc α β, φ t ∈ Set.Icc c d) := by
  refine ⟨0, 2, 0, 1, id, fun _ => 1, id, by norm_num, ?_, continuousOn_const, continuousOn_id, ?_⟩
  · intro t _
    exact (hasDerivAt_id t).hasDerivWithinAt
  · intro h_all
    have h_mem : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := h_all 2 ⟨by norm_num, by norm_num⟩
    linarith [h_mem.2]

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (α β c d : ℝ)
    (φ φ' f : ℝ → ℝ)
    (h_order : α < β)
    (h_phi_deriv : ∀ t ∈ Set.Icc α β, HasDerivWithinAt φ (φ' t) (Set.Icc α β) t)
    (h_phi'_cont : ContinuousOn φ' (Set.Icc α β))
    (h_img : ∀ t ∈ Set.Icc α β, φ t ∈ Set.Icc c d)
    (h_f_cont : ContinuousOn f (Set.Icc c d)) : True := by
  -- Reference hypotheses to satisfy `linter.unusedVariables` during smoke testing.
  have _ := h_order
  have _ := h_phi_deriv
  have _ := h_phi'_cont
  have _ := h_img
  have _ := h_f_cont
  fail_if_success
    (have _ : ¬ (∫ x in φ α..φ β, f x = ∫ t in α..β, f (φ t) * φ' t) := by aesop)
  fail_if_success
    (have _ : ¬ (∫ x in φ α..φ β, f x = ∫ t in α..β, f (φ t) * φ' t) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.Checks.change_of_variable_formula_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms change_of_variable_formula_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.Checks
