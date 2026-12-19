import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.DirectImageProp1Monotonicity
import Mathlib.Tactic.Linarith

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.DirectImageProp1Monotonicity
# Markdown Proof: [[Proof of Properties of the Direct Image]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping the subset hypothesis `A ⊆ B` admits a concrete
mapping and subsets for which `f '' A ⊆ f '' B` fails.
-/
lemma direct_image_monotonicity_sensitivity_counterexample :
    ∃ (f : Bool → Bool) (A B : Set Bool),
      ¬ (A ⊆ B) ∧ ¬ (f '' A ⊆ f '' B) := by
  refine ⟨id, {false}, {true}, ?_, ?_⟩
  · intro h_sub
    have h_mem : false ∈ ({true} : Set Bool) := h_sub (Set.mem_singleton false)
    exact Bool.false_ne_true (Set.mem_singleton_iff.mp h_mem)
  · intro h_sub
    have h_mem : false ∈ id '' ({true} : Set Bool) :=
      h_sub ⟨false, Set.mem_singleton false, rfl⟩
    obtain ⟨x, hx, hfx⟩ := h_mem
    have hx_true : x = true := Set.mem_singleton_iff.mp hx
    rw [hx_true] at hfx
    exact Bool.false_ne_true hfx.symm

/--
Demonstrates that the converse of direct-image monotonicity fails in general,
matching the constant-mapping counterexample in the Markdown proof.
-/
lemma direct_image_monotonicity_converse_counterexample :
    ∃ (f : Bool → Unit) (A B : Set Bool),
      f '' A ⊆ f '' B ∧ ¬ (A ⊆ B) := by
  let f : Bool → Unit := fun _ => ()
  refine ⟨f, {false}, {true}, ?_, ?_⟩
  · intro u hu
    obtain ⟨_, _, hfu⟩ := hu
    exact ⟨true, Set.mem_singleton true, hfu⟩
  · intro h_sub
    have h_mem : false ∈ ({true} : Set Bool) := h_sub (Set.mem_singleton false)
    exact Bool.false_ne_true (Set.mem_singleton_iff.mp h_mem)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {X Y : Type*}
    (f : X → Y)
    (A B : Set X)
    (h_sub : A ⊆ B) : True := by
  have _ := (f, A, B)
  have _ := h_sub
  fail_if_success
    (have _ : ¬ (f '' A ⊆ f '' B) := by aesop)
  fail_if_success
    (have _ : ¬ (f '' A ⊆ f '' B) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks.direct_image_monotonicity_sensitivity_counterexample' does not depend on any axioms
-/
#guard_msgs in
#print axioms direct_image_monotonicity_sensitivity_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks.direct_image_monotonicity_converse_counterexample' does not depend on any axioms
-/
#guard_msgs in
#print axioms direct_image_monotonicity_converse_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks
