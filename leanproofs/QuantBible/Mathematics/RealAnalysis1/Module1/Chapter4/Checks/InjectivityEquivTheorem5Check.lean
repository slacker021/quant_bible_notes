import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.InjectivityEquivTheorem5
import Mathlib.Tactic.Linarith

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.InjectivityEquivTheorem5
# Markdown Proof: [[Proof of Equivalent Characterizations of Injectivity]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping subset difference preservation admits a concrete
mapping `Bool → Unit` that fails to be injective.
-/
lemma injectivity_equiv_theorem_5_sensitivity_counterexample :
    ∃ (f : Bool → Unit),
      ¬ Function.Injective f := by
  refine ⟨fun _ => (), ?_⟩
  intro h_inj
  exact Bool.false_ne_true (h_inj rfl)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {X Y : Type*}
    (f : X → Y)
    (h_diff : ∀ A B : Set X, B ⊆ A → f '' (A \ B) = f '' A \ f '' B) : True := by
  have _ := h_diff
  fail_if_success
    (have _ : ¬ Function.Injective f := by aesop)
  fail_if_success
    (have _ : ¬ Function.Injective f := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks.injectivity_equiv_theorem_5_sensitivity_counterexample' does not depend on any axioms
-/
#guard_msgs in
#print axioms injectivity_equiv_theorem_5_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks
