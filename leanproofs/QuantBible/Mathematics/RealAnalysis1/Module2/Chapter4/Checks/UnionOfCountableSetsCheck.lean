-- Targeted Imports
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.UnionOfCountableSets

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.UnionOfCountableSets
# Markdown Proof: [[Proof of the Union of Countable Sets]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples

/--
Demonstrates that removing the member countability premise admits a non-empty
finite family whose union is uncountable, namely the single set `ℝ`.
-/
lemma union_of_countable_drop_member_countable :
    ∃ (A : Unit → Set ℝ),
      Nonempty Unit ∧
      ¬ (⋃ i : Unit, A i).Countable := by
  refine ⟨fun _ => Set.univ, ⟨()⟩, ?_⟩
  intro h_cnt
  have h_eq : (⋃ _ : Unit, (Set.univ : Set ℝ)) = Set.univ := by
    ext x
    simp
  rw [h_eq] at h_cnt
  exact Cardinal.not_countable_real h_cnt

/--
Demonstrates that removing the countability of the index type admits a
non-empty family of countable (singleton) sets indexed by `ℝ` whose union is
uncountable.
-/
lemma union_of_countable_drop_index_countable :
    ∃ (A : ℝ → Set ℝ),
      Nonempty ℝ ∧
      (∀ i : ℝ, (A i).Countable) ∧
      ¬ (⋃ i : ℝ, A i).Countable := by
  refine ⟨fun r => {r}, ⟨0⟩, ?_, ?_⟩
  · intro r
    exact Set.countable_singleton r
  · intro h_cnt
    have h_eq : (⋃ r : ℝ, ({r} : Set ℝ)) = Set.univ := by
      ext x
      simp
    rw [h_eq] at h_cnt
    exact Cardinal.not_countable_real h_cnt

-- Audit 2: Lightweight Poison-Pill Smoke Tests

example
    {α : Type*}
    {I : Type*}
    [Countable I]
    (h_nonempty : Nonempty I)
    (A : I → Set α)
    (h_countable : ∀ i : I, (A i).Countable) : True := by
  have _ := h_nonempty
  have _ := h_countable
  fail_if_success
    (have _ : ¬ (⋃ i : I, A i).Countable := by aesop)
  fail_if_success
    (have _ : ¬ (⋃ i : I, A i).Countable := by linarith)
  trivial

example
    {α : Type*}
    {I : Type*}
    [Countable I]
    (A : I → Set α)
    (h_countable : ∀ i : I, (A i).Countable)
    (h_exists_inf : ∃ i₀ : I, (A i₀).Infinite) : True := by
  have _ := h_countable
  have _ := h_exists_inf
  fail_if_success
    (have _ : ¬ ((⋃ i : I, A i).Countable ∧ (⋃ i : I, A i).Infinite) := by aesop)
  fail_if_success
    (have _ : ¬ ((⋃ i : I, A i).Countable ∧ (⋃ i : I, A i).Infinite) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks.union_of_countable_drop_member_countable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms union_of_countable_drop_member_countable

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks.union_of_countable_drop_index_countable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms union_of_countable_drop_index_countable

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks
