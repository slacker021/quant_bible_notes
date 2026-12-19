import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.ComplementationLemma3DoubleComplement

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.ComplementationLemma3DoubleComplement
# Markdown Proof: [[Proof of Elementary Lemma of Set Complementation]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the premise `hA : A ⊆ M` and exhibits a concrete model where
-- `M \ (M \ A) ≠ A`.
/--
Demonstrates that removing the ambient subset premise `A ⊆ M` admits concrete sets
`M, A : Set ℕ` for which the double-complement involution fails.
-/
lemma complementation_lemma3_double_complement_sensitivity_counterexample :
    ∃ (M A : Set ℕ),
      M \ (M \ A) ≠ A := by
  refine ⟨∅, {0}, ?_⟩
  intro h_eq
  have h0 : (0 : ℕ) ∈ (∅ : Set ℕ) \ ((∅ : Set ℕ) \ {0}) :=
    h_eq.symm ▸ (rfl : (0 : ℕ) ∈ ({0} : Set ℕ))
  exact h0.1

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {α : Type*}
    (M A : Set α)
    (hA : A ⊆ M) : True := by
  have _ := (M, A)
  have _ := hA
  fail_if_success
    (have _ : ¬ (M \ (M \ A) = A) := by aesop)
  fail_if_success
    (have _ : ¬ (M \ (M \ A) = A) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.Checks.complementation_lemma3_double_complement_sensitivity_counterexample' does not depend on any axioms
-/
#guard_msgs in
#print axioms complementation_lemma3_double_complement_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.Checks
