import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.PigeonholePrinciple

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.PigeonholePrinciple
# Markdown Proof: [[Proof of the Pigeonhole Principle]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that relaxing `m ≥ n + 1` to `m = n` admits an injection (`id : Fin n → Fin n`),
so no collision is forced.
-/
lemma pigeonhole_equal_card_counterexample :
    ∃ (m n : ℕ), 1 ≤ n ∧ m = n ∧ ∃ f : Fin m → Fin n, ¬ (∃ a b : Fin m, a ≠ b ∧ f a = f b) := by
  refine ⟨2, 2, by omega, rfl, id, ?_⟩
  rintro ⟨a, b, hne, hab⟩
  exact hne hab

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    {m n : ℕ}
    (hn : 1 ≤ n)
    (hm : n + 1 ≤ m)
    (f : Fin m → Fin n) : True := by
  have _ := hn
  have _ := hm
  have _ := f
  fail_if_success (have _ : ¬ (∃ a b : Fin m, a ≠ b ∧ f a = f b) := by aesop)
  fail_if_success (have _ : ¬ (∃ a b : Fin m, a ≠ b ∧ f a = f b) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.pigeonhole_equal_card_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pigeonhole_equal_card_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
