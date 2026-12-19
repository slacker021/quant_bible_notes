import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.InjectivityEquivTheorem2
import Mathlib.Tactic.Linarith

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.InjectivityEquivTheorem2
# Markdown Proof: [[Proof of Equivalent Characterizations of Injectivity]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping the preimage-image identity premise admits a concrete
mapping `Bool → Unit` for which `∀ A B, f '' (A ∩ B) = f '' A ∩ f '' B` fails.
-/
lemma injectivity_equiv_theorem_2_sensitivity_counterexample :
    ∃ (f : Bool → Unit),
      ¬ (∀ A B : Set Bool, f '' (A ∩ B) = f '' A ∩ f '' B) := by
  let f : Bool → Unit := fun _ => ()
  refine ⟨f, ?_⟩
  intro h_inter
  have h_eq := h_inter {false} {true}
  have h_mem_rhs : () ∈ f '' ({false} : Set Bool) ∩ f '' ({true} : Set Bool) :=
    ⟨⟨false, Set.mem_singleton false, rfl⟩, ⟨true, Set.mem_singleton true, rfl⟩⟩
  rw [← h_eq] at h_mem_rhs
  obtain ⟨x, ⟨hxF, hxT⟩, _⟩ := h_mem_rhs
  exact Bool.false_ne_true
    ((Set.mem_singleton_iff.mp hxF).symm.trans (Set.mem_singleton_iff.mp hxT))

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {X Y : Type*}
    (f : X → Y)
    (h_pre_img : ∀ S : Set X, f ⁻¹' (f '' S) = S) : True := by
  have _ := h_pre_img
  fail_if_success
    (have _ : ¬ (∀ A B : Set X, f '' (A ∩ B) = f '' A ∩ f '' B) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ A B : Set X, f '' (A ∩ B) = f '' A ∩ f '' B) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks.injectivity_equiv_theorem_2_sensitivity_counterexample' does not depend on any axioms
-/
#guard_msgs in
#print axioms injectivity_equiv_theorem_2_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks
