import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.ImagePreimageCompProp1Expansion
import Mathlib.Tactic.Linarith

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.ImagePreimageCompProp1Expansion
# Markdown Proof: [[Proof of Composition of Image and Preimage Operators]]
# Purpose: Strict-inclusion counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks

-- Audit 1: Concrete Counterexample to Reverse Inclusion
/--
Demonstrates that `f ⁻¹' (f '' A) ⊆ A` fails in general for a non-injective
mapping, justifying why only the expansion bound holds unconditionally.
-/
lemma image_preimage_expansion_strict_counterexample :
    ∃ (f : Bool → Unit) (A : Set Bool),
      ¬ (f ⁻¹' (f '' A) ⊆ A) := by
  let f : Bool → Unit := fun _ => ()
  refine ⟨f, {false}, ?_⟩
  intro h_sub
  have h_true_pre : true ∈ f ⁻¹' (f '' ({false} : Set Bool)) :=
    ⟨false, Set.mem_singleton false, rfl⟩
  have h_true_mem : true ∈ ({false} : Set Bool) := h_sub h_true_pre
  exact Bool.false_ne_true (Set.mem_singleton_iff.mp h_true_mem).symm

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {X Y : Type*}
    (f : X → Y)
    (A : Set X) : True := by
  have _ := (f, A)
  fail_if_success
    (have _ : ¬ (A ⊆ f ⁻¹' (f '' A)) := by aesop)
  fail_if_success
    (have _ : ¬ (A ⊆ f ⁻¹' (f '' A)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks.image_preimage_expansion_strict_counterexample' does not depend on any axioms
-/
#guard_msgs in
#print axioms image_preimage_expansion_strict_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks
