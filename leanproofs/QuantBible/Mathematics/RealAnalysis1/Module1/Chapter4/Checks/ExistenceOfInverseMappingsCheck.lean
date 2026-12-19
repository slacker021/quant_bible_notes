import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.ExistenceOfInverseMappings
import Mathlib.Tactic.Linarith

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.ExistenceOfInverseMappings
# Markdown Proof: [[Proof of the Existence of Inverse Mappings]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping injectivity (keeping surjectivity) admits a concrete
mapping `Bool → Unit` that lacks a two-sided inverse.
-/
lemma existence_of_inverse_mappings_sensitivity_counterexample :
    ∃ (f : Bool → Unit),
      Function.Surjective f ∧
      ¬ (∃! g : Unit → Bool, g ∘ f = id ∧ f ∘ g = id) := by
  let f : Bool → Unit := fun _ => ()
  refine ⟨f, ?_, ?_⟩
  · intro u
    exact ⟨false, rfl⟩
  · intro h_uniq
    have h_bij : Function.Bijective f := (existence_of_inverse_mappings f).mpr h_uniq
    have h_eq : false = true := h_bij.1 rfl
    exact Bool.false_ne_true h_eq

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {X Y : Type*}
    (f : X → Y)
    (h_bij : Function.Bijective f) : True := by
  have _ := h_bij
  fail_if_success
    (have _ : ¬ (∃! g : Y → X, g ∘ f = id ∧ f ∘ g = id) := by aesop)
  fail_if_success
    (have _ : ¬ (∃! g : Y → X, g ∘ f = id ∧ f ∘ g = id) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks.existence_of_inverse_mappings_sensitivity_counterexample' depends on axioms: [Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existence_of_inverse_mappings_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks
