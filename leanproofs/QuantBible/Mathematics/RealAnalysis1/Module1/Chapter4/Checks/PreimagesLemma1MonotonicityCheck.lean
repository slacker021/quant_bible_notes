import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.PreimagesLemma1Monotonicity
import Mathlib.Tactic.Linarith

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.PreimagesLemma1Monotonicity
# Markdown Proof: [[Proof of Fundamental Boolean Properties of Preimages]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping the subset hypothesis `A' ⊆ B'` admits a concrete
mapping and codomain subsets for which `f ⁻¹' A' ⊆ f ⁻¹' B'` fails.
-/
lemma preimage_monotonicity_sensitivity_counterexample :
    ∃ (f : Bool → Bool) (A' B' : Set Bool),
      ¬ (A' ⊆ B') ∧ ¬ (f ⁻¹' A' ⊆ f ⁻¹' B') := by
  refine ⟨id, {false}, {true}, ?_, ?_⟩
  · intro h_sub
    have h_mem : false ∈ ({true} : Set Bool) := h_sub (Set.mem_singleton false)
    exact Bool.false_ne_true (Set.mem_singleton_iff.mp h_mem)
  · intro h_sub
    have h_mem : false ∈ id ⁻¹' ({true} : Set Bool) := h_sub (Set.mem_singleton false)
    exact Bool.false_ne_true (Set.mem_singleton_iff.mp h_mem)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {X Y : Type*}
    (f : X → Y)
    (A' B' : Set Y)
    (h_sub : A' ⊆ B') : True := by
  have _ := (f, A', B')
  have _ := h_sub
  fail_if_success
    (have _ : ¬ (f ⁻¹' A' ⊆ f ⁻¹' B') := by aesop)
  fail_if_success
    (have _ : ¬ (f ⁻¹' A' ⊆ f ⁻¹' B') := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks.preimage_monotonicity_sensitivity_counterexample' does not depend on any axioms
-/
#guard_msgs in
#print axioms preimage_monotonicity_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks
