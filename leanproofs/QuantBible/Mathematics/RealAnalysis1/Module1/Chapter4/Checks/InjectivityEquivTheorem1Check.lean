import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.InjectivityEquivTheorem1
import Mathlib.Tactic.Linarith

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.InjectivityEquivTheorem1
# Markdown Proof: [[Proof of Equivalent Characterizations of Injectivity]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping injectivity admits a concrete mapping `Bool → Unit`
for which `∀ A, f ⁻¹' (f '' A) = A` fails.
-/
lemma injectivity_equiv_theorem_1_sensitivity_counterexample :
    ∃ (f : Bool → Unit),
      ¬ Function.Injective f ∧
      ¬ (∀ A : Set Bool, f ⁻¹' (f '' A) = A) := by
  let f : Bool → Unit := fun _ => ()
  refine ⟨f, ?_, ?_⟩
  · intro h_inj
    exact Bool.false_ne_true (h_inj rfl)
  · intro h_all
    have h_eq : f ⁻¹' (f '' ({false} : Set Bool)) = {false} := h_all {false}
    have h_true_pre : true ∈ f ⁻¹' (f '' ({false} : Set Bool)) :=
      ⟨false, Set.mem_singleton false, rfl⟩
    rw [h_eq] at h_true_pre
    exact Bool.false_ne_true (Set.mem_singleton_iff.mp h_true_pre).symm

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {X Y : Type*}
    (f : X → Y)
    (h_inj : Function.Injective f) : True := by
  have _ := h_inj
  fail_if_success
    (have _ : ¬ (∀ A : Set X, f ⁻¹' (f '' A) = A) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ A : Set X, f ⁻¹' (f '' A) = A) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks.injectivity_equiv_theorem_1_sensitivity_counterexample' does not depend on any axioms
-/
#guard_msgs in
#print axioms injectivity_equiv_theorem_1_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks
