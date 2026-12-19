import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.DirectImageProp3IntersectionSubdistributivity
import Mathlib.Tactic.Linarith

/-!
# Audit File for:
QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.DirectImageProp3IntersectionSubdistributivity
# Markdown Proof: [[Proof of Properties of the Direct Image]]
# Purpose: Concrete strict-inclusion counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks

-- Audit 1: Concrete Counterexample to Reverse Inclusion (Strict Sub-Distributivity)
/--
Demonstrates that `f '' (A ∩ B) = f '' A ∩ f '' B` fails in general for a
non-injective mapping, justifying why only subset inclusion holds unconditionally.
-/
lemma direct_image_intersection_strict_counterexample :
    ∃ (f : Bool → Unit) (A B : Set Bool),
      f '' (A ∩ B) ≠ f '' A ∩ f '' B := by
  let f : Bool → Unit := fun _ => ()
  refine ⟨f, {false}, {true}, ?_⟩
  intro h_eq
  have h_mem_rhs : () ∈ f '' ({false} : Set Bool) ∩ f '' ({true} : Set Bool) :=
    ⟨⟨false, Set.mem_singleton false, rfl⟩, ⟨true, Set.mem_singleton true, rfl⟩⟩
  rw [← h_eq] at h_mem_rhs
  obtain ⟨x, ⟨hxF, hxT⟩, _⟩ := h_mem_rhs
  have h_eq_bool : false = true :=
    (Set.mem_singleton_iff.mp hxF).symm.trans (Set.mem_singleton_iff.mp hxT)
  exact Bool.false_ne_true h_eq_bool

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {X Y : Type*}
    (f : X → Y)
    (A B : Set X) : True := by
  have _ := (f, A, B)
  fail_if_success
    (have _ : ¬ (f '' (A ∩ B) ⊆ f '' A ∩ f '' B) := by aesop)
  fail_if_success
    (have _ : ¬ (f '' (A ∩ B) ⊆ f '' A ∩ f '' B) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks.direct_image_intersection_strict_counterexample' does not depend on any axioms
-/
#guard_msgs in
#print axioms direct_image_intersection_strict_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks
