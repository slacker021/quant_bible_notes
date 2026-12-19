import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.CantorsTheorem
import Mathlib.Tactic.Linarith

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.CantorsTheorem
# Markdown Proof: [[Proof of Cantor's Theorem]]
# Purpose: Concrete non-surjectivity check and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks

-- Audit 1: Concrete Non-Surjectivity Witness on `Bool`
/--
Certifies that the singleton embedding `Bool → Set Bool` fails to be surjective
by exhibiting the empty subset outside its range.
-/
lemma cantors_theorem_non_surjectivity_example :
    ¬ Function.Surjective (fun x : Bool => ({x} : Set Bool)) := by
  intro h_surj
  obtain ⟨b, hb⟩ := h_surj (∅ : Set Bool)
  have h_mem : b ∈ (∅ : Set Bool) := by
    rw [← hb]
    exact Set.mem_singleton b
  exact h_mem

-- Audit 2: Lightweight Poison-Pill Smoke Test
example (X : Type*) : True := by
  have _ := X
  fail_if_success
    (have _ : ¬ (Cardinal.mk X < Cardinal.mk (Set X)) := by aesop)
  fail_if_success
    (have _ : ¬ (Cardinal.mk X < Cardinal.mk (Set X)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks.cantors_theorem_non_surjectivity_example' does not depend on any axioms
-/
#guard_msgs in
#print axioms cantors_theorem_non_surjectivity_example

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks
