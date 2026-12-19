import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.ComplementationLemma2InclusionReversal

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.ComplementationLemma2InclusionReversal
# Markdown Proof: [[Proof of Elementary Lemma of Set Complementation]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the premise `hA : A ⊆ M` and exhibits a concrete model where
-- `M \ B ⊆ M \ A` holds while `A ⊆ B` fails, falsifying the equivalence.
/--
Demonstrates that removing the ambient subset premise `A ⊆ M` admits concrete sets
`M, A, B : Set ℕ` for which the inclusion-reversal equivalence fails.
-/
lemma complementation_lemma2_inclusion_reversal_sensitivity_counterexample :
    ∃ (M A B : Set ℕ),
      ¬ (A ⊆ B ↔ M \ B ⊆ M \ A) := by
  refine ⟨∅, {0}, ∅, ?_⟩
  intro h_iff
  have h_comp : (∅ : Set ℕ) \ ∅ ⊆ (∅ : Set ℕ) \ {0} := by
    intro x hx
    exact False.elim hx.1
  have h_sub : ({0} : Set ℕ) ⊆ ∅ := h_iff.mpr h_comp
  exact h_sub (rfl : (0 : ℕ) ∈ ({0} : Set ℕ))

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {α : Type*}
    (M A B : Set α)
    (hA : A ⊆ M) : True := by
  have _ := (M, A, B)
  have _ := hA
  fail_if_success
    (have _ : ¬ (A ⊆ B ↔ M \ B ⊆ M \ A) := by aesop)
  fail_if_success
    (have _ : ¬ (A ⊆ B ↔ M \ B ⊆ M \ A) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.Checks.complementation_lemma2_inclusion_reversal_sensitivity_counterexample' does not depend on any axioms
-/
#guard_msgs in
#print axioms complementation_lemma2_inclusion_reversal_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.Checks
