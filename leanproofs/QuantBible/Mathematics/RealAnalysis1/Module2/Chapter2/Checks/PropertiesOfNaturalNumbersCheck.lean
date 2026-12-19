import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.PropertiesOfNaturalNumbers

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.PropertiesOfNaturalNumbers
# Markdown Proof: [[Proof of the Properties of Natural Numbers]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexamples and automated-solver smoke tests.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples

/--
Demonstrates that removing `n ≠ 1` from `realNat_sub_one_mem` admits `n = 1`,
for which `n - 1 = 0 ∉ RealNat`.
-/
lemma realNat_sub_one_at_one_counterexample :
    ∃ n : ℝ, n ∈ RealNat ∧ n - 1 ∉ RealNat := by
  refine ⟨1, one_mem_realNat, ?_⟩
  intro h0
  have h_le : (1 : ℝ) ≤ 1 - 1 := one_le_of_mem_realNat h0
  linarith

/--
Demonstrates that removing non-emptiness from `realNat_well_ordering` admits `∅`,
which is a subset of `RealNat` with no least element.
-/
lemma realNat_well_ordering_empty_counterexample :
    ∃ S : Set ℝ, S ⊆ RealNat ∧ ¬ (∃ m : ℝ, IsLeast S m) := by
  refine ⟨∅, Set.empty_subset _, ?_⟩
  rintro ⟨m, hm, _⟩
  exact hm

-- Audit 2: Lightweight Poison-Pill Smoke Tests

example (S : Set ℝ) (h_sub : S ⊆ RealNat) (h_ne : S.Nonempty) : True := by
  have _ := h_sub
  have _ := h_ne
  fail_if_success (have _ : ¬ (∃! m : ℝ, IsLeast S m) := by aesop)
  fail_if_success (have _ : ¬ (∃! m : ℝ, IsLeast S m) := by linarith)
  trivial

example {m n : ℝ} (hm : m ∈ RealNat) (hn : n ∈ RealNat) (h_lt : n < m) : True := by
  have _ := hm
  have _ := hn
  have _ := h_lt
  fail_if_success (have _ : ¬ (n + 1 ≤ m) := by aesop)
  fail_if_success (have _ : ¬ (n + 1 ≤ m) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.realNat_sub_one_at_one_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realNat_sub_one_at_one_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.realNat_well_ordering_empty_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realNat_well_ordering_empty_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
