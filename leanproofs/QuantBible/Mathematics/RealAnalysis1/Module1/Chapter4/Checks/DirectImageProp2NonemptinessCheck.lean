import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.DirectImageProp2Nonemptiness
import Mathlib.Tactic.Linarith

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.DirectImageProp2Nonemptiness
# Markdown Proof: [[Proof of Properties of the Direct Image]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping the non-emptiness hypothesis `A ≠ ∅` admits a
concrete subset whose direct image is empty.
-/
lemma direct_image_nonemptiness_sensitivity_counterexample :
    ∃ (f : Bool → Bool) (A : Set Bool),
      A = ∅ ∧ f '' A = ∅ := by
  exact ⟨id, ∅, rfl, Set.image_empty id⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {X Y : Type*}
    (f : X → Y)
    (A : Set X)
    (h_ne : A ≠ ∅) : True := by
  have _ := (f, A)
  have _ := h_ne
  fail_if_success
    (have _ : f '' A = ∅ := by aesop)
  fail_if_success
    (have _ : f '' A = ∅ := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks.direct_image_nonemptiness_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms direct_image_nonemptiness_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.Checks
