import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.EmptyProductIdentity

/-!
# Audit File for: EmptyProductIdentity
# Markdown Proof: [[Proof of the Empty Product Identity]]
# Purpose: Kernel-checked non-triviality check and automated-solver smoke test.
-/

set_option linter.style.header false
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.Checks

-- Audit 1: Kernel-Checked Structural Counterexample
-- Demonstrates that replacing disjunction with conjunction in the empty product identity fails.
/--
Demonstrates that requiring both factors to be empty is strictly too strong for `X ×ˢ Y = ∅`.
-/
lemma empty_product_conjunction_counterexample :
    ∃ (X Y : Set ℕ),
      X ×ˢ Y = ∅ ∧ ¬ (X = ∅ ∧ Y = ∅) := by
  refine ⟨∅, {0}, (empty_product_identity (∅ : Set ℕ) {0}).mpr (Or.inl rfl), ?_⟩
  rintro ⟨_, hY⟩
  have h0 : (0 : ℕ) ∈ (∅ : Set ℕ) := by
    rw [← hY]
    exact Set.mem_singleton 0
  exact h0

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {α β : Type*}
    (X : Set α)
    (Y : Set β) : True := by
  have _ := (X, Y)
  fail_if_success
    (have _ : ¬ (X ×ˢ Y = ∅ ↔ X = ∅ ∨ Y = ∅) := by aesop)
  fail_if_success
    (have _ : ¬ (X ×ˢ Y = ∅ ↔ X = ∅ ∨ Y = ∅) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.Checks.empty_product_conjunction_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms empty_product_conjunction_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.Checks
