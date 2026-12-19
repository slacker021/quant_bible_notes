import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.InjectivityEquivTheorem3
import Mathlib.Tactic.Linarith

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.InjectivityEquivTheorem3
# Markdown Proof: [[Proof of Equivalent Characterizations of Injectivity]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping intersection preservation admits a concrete mapping
`Bool → Unit` that fails to preserve disjointness of subsets.
-/
lemma injectivity_equiv_theorem_3_sensitivity_counterexample :
    ∃ (f : Bool → Unit),
      ¬ (∀ A B : Set Bool, A ∩ B = ∅ → f '' A ∩ f '' B = ∅) := by
  let f : Bool → Unit := fun _ => ()
  refine ⟨f, ?_⟩
  intro h_disj
  have h_ab : ({false} : Set Bool) ∩ ({true} : Set Bool) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro ⟨hxF, hxT⟩
    exact Bool.false_ne_true (hxF.symm.trans hxT)
  have h_img := h_disj {false} {true} h_ab
  have h_mem : () ∈ (∅ : Set Unit) := by
    rw [← h_img]
    exact ⟨⟨false, Set.mem_singleton false, rfl⟩, ⟨true, Set.mem_singleton true, rfl⟩⟩
  exact h_mem

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {X Y : Type*}
    (f : X → Y)
    (h_inter : ∀ U V : Set X, f '' (U ∩ V) = f '' U ∩ f '' V) : True := by
  have _ := h_inter
  fail_if_success
    (have _ : ¬ (∀ A B : Set X, A ∩ B = ∅ → f '' A ∩ f '' B = ∅) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ A B : Set X, A ∩ B = ∅ → f '' A ∩ f '' B = ∅) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks.injectivity_equiv_theorem_3_sensitivity_counterexample' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms injectivity_equiv_theorem_3_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks
