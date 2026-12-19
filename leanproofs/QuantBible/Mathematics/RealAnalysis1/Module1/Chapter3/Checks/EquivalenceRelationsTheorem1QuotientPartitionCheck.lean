import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.EquivalenceRelationsTheorem1QuotientPartition

/-!
# Audit File for: EquivalenceRelationsTheorem1QuotientPartition
# Markdown Proof: [[Proof of the Fundamental Theorem of Equivalence Relations]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.style.header false
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops reflexivity (`h_refl`): the empty relation on `ℕ` is symmetric and transitive,
-- yet its quotient family contains `∅`, violating non-emptiness.
/--
Demonstrates that removing the reflexivity premise admits a symmetric and transitive relation
on `ℕ` whose quotient family violates the partition non-emptiness condition.
-/
lemma theorem1_drop_refl_counterexample :
    ∃ (R : ℕ → ℕ → Prop),
      (∀ x y : ℕ, R x y → R y x) ∧
      (∀ x y z : ℕ, R x y → R y z → R x z) ∧
      ¬ (∀ A ∈ quotientFamily R, A ≠ ∅) := by
  refine ⟨fun _ _ => False, ?_, ?_, ?_⟩
  · intro _ _ h
    exact False.elim h
  · intro _ _ _ h _
    exact False.elim h
  · intro h_nonempty
    have h_mem : (∅ : Set ℕ) ∈ quotientFamily (fun _ _ => False) := by
      refine ⟨0, ?_⟩
      ext y
      simp [equivClass]
    exact h_nonempty ∅ h_mem rfl

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {X : Type*}
    (R : X → X → Prop)
    (h_refl : ∀ x : X, R x x)
    (h_symm : ∀ x y : X, R x y → R y x)
    (h_trans : ∀ x y z : X, R x y → R y z → R x z) : True := by
  have _ := h_refl
  have _ := h_symm
  have _ := h_trans
  fail_if_success
    (have _ : ¬ ((∀ A ∈ quotientFamily R, A ≠ ∅) ∧
      (∀ A ∈ quotientFamily R, ∀ B ∈ quotientFamily R, A ≠ B → A ∩ B = ∅) ∧
      (⋃₀ quotientFamily R = Set.univ)) := by aesop)
  fail_if_success
    (have _ : ¬ ((∀ A ∈ quotientFamily R, A ≠ ∅) ∧
      (∀ A ∈ quotientFamily R, ∀ B ∈ quotientFamily R, A ≠ B → A ∩ B = ∅) ∧
      (⋃₀ quotientFamily R = Set.univ)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.Checks.theorem1_drop_refl_counterexample' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms theorem1_drop_refl_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.Checks
