import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.InclusionOfCartesianProducts

/-!
# Audit File for: InclusionOfCartesianProducts
# Markdown Proof: [[Proof of the Inclusion of Cartesian Products]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.style.header false
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `hA : A.Nonempty`: with `A = ∅`, `B = {0, 1}`, `X = {0}`, `Y = {0}`,
-- `A ×ˢ B = ∅ ⊆ X ×ˢ Y` holds while `B ⊆ Y` fails.
/--
Demonstrates that removing `A.Nonempty` admits a concrete model where `A ×ˢ B ⊆ X ×ˢ Y` holds
yet `B ⊆ Y` fails.
-/
lemma inclusion_drop_nonempty_counterexample :
    ∃ (A X B Y : Set ℕ),
      B.Nonempty ∧
      A ×ˢ B ⊆ X ×ˢ Y ∧
      ¬ (A ⊆ X ∧ B ⊆ Y) := by
  refine ⟨∅, {0}, {0, 1}, {0}, ⟨0, Set.mem_insert 0 {1}⟩, ?_, ?_⟩
  · rintro ⟨a, _⟩ ⟨ha, _⟩
    exact False.elim ha
  · rintro ⟨_, hBY⟩
    have h1 : (1 : ℕ) ∈ ({0} : Set ℕ) :=
      hBY (Set.mem_insert_of_mem 0 (Set.mem_singleton 1))
    exact Nat.one_ne_zero (Set.mem_singleton_iff.mp h1)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {α β : Type*}
    (A X : Set α)
    (B Y : Set β)
    (hA : A.Nonempty)
    (hB : B.Nonempty) : True := by
  have _ := (A, X, B, Y)
  have _ := hA
  have _ := hB
  fail_if_success
    (have _ : ¬ (A ×ˢ B ⊆ X ×ˢ Y ↔ A ⊆ X ∧ B ⊆ Y) := by aesop)
  fail_if_success
    (have _ : ¬ (A ×ˢ B ⊆ X ×ˢ Y ↔ A ⊆ X ∧ B ⊆ Y) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.Checks.inclusion_drop_nonempty_counterexample' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms inclusion_drop_nonempty_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.Checks
