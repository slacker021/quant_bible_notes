import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.ImagePreimageCompProp2Contraction
import Mathlib.Tactic.Linarith

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.ImagePreimageCompProp2Contraction
# Markdown Proof: [[Proof of Composition of Image and Preimage Operators]]
# Purpose: Strict-inclusion counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks

-- Audit 1: Concrete Counterexample to Reverse Inclusion
/--
Demonstrates that `B' ⊆ f '' (f ⁻¹' B')` fails in general for a non-surjective
mapping, justifying why only the contraction bound holds unconditionally.
-/
lemma image_preimage_contraction_strict_counterexample :
    ∃ (f : Unit → Bool) (B' : Set Bool),
      ¬ (B' ⊆ f '' (f ⁻¹' B')) := by
  let f : Unit → Bool := fun _ => false
  refine ⟨f, {true}, ?_⟩
  intro h_sub
  have h_mem : true ∈ f '' (f ⁻¹' ({true} : Set Bool)) := h_sub (Set.mem_singleton true)
  obtain ⟨_, _, hfx⟩ := h_mem
  exact Bool.false_ne_true hfx

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {X Y : Type*}
    (f : X → Y)
    (B' : Set Y) : True := by
  have _ := (f, B')
  fail_if_success
    (have _ : ¬ (f '' (f ⁻¹' B') ⊆ B') := by aesop)
  fail_if_success
    (have _ : ¬ (f '' (f ⁻¹' B') ⊆ B') := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks.image_preimage_contraction_strict_counterexample' does not depend on any axioms
-/
#guard_msgs in
#print axioms image_preimage_contraction_strict_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks
