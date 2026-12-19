import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.InjectivityEquivTheorem4
import Mathlib.Tactic.Linarith

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.InjectivityEquivTheorem4
# Markdown Proof: [[Proof of Equivalent Characterizations of Injectivity]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping disjointness preservation admits a concrete mapping
`Bool → Unit` for which `∀ A B, B ⊆ A → f '' (A \ B) = f '' A \ f '' B` fails.
-/
lemma injectivity_equiv_theorem_4_sensitivity_counterexample :
    ∃ (f : Bool → Unit),
      ¬ (∀ A B : Set Bool, B ⊆ A → f '' (A \ B) = f '' A \ f '' B) := by
  let f : Bool → Unit := fun _ => ()
  refine ⟨f, ?_⟩
  intro h_diff
  have h_sub : ({true} : Set Bool) ⊆ Set.univ := Set.subset_univ _
  have h_eq := h_diff Set.univ {true} h_sub
  have h_mem_lhs : () ∈ f '' (Set.univ \ ({true} : Set Bool)) :=
    ⟨false, ⟨Set.mem_univ false, by decide⟩, rfl⟩
  rw [h_eq] at h_mem_lhs
  have h_mem_B : () ∈ f '' ({true} : Set Bool) := ⟨true, Set.mem_singleton true, rfl⟩
  exact h_mem_lhs.2 h_mem_B

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {X Y : Type*}
    (f : X → Y)
    (h_disj : ∀ U V : Set X, U ∩ V = ∅ → f '' U ∩ f '' V = ∅) : True := by
  have _ := h_disj
  fail_if_success
    (have _ : ¬ (∀ A B : Set X, B ⊆ A → f '' (A \ B) = f '' A \ f '' B) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ A B : Set X, B ⊆ A → f '' (A \ B) = f '' A \ f '' B) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks.injectivity_equiv_theorem_4_sensitivity_counterexample' does not depend on any axioms
-/
#guard_msgs in
#print axioms injectivity_equiv_theorem_4_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks
