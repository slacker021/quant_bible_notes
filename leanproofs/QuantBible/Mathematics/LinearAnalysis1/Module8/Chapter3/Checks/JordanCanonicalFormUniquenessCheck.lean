import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.JordanCanonicalFormUniqueness

/-!
# Audit File: QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.JordanCanonicalFormUniqueness
# Markdown Proof: [[Proof of Uniqueness of the Jordan Canonical Form up to Block Permutation]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the Weyl-Ferrers counting premise `weyr_cum`: two block multisets with positive
-- sizes summing to `3` need not agree up to permutation.
/--
Demonstrates that omitting the `weyr_cum` hypothesis allows two distinct Jordan block
multisets of the same total size `3` (`(J₂(2), J₁(5))` vs `(J₁(2), J₁(2), J₁(5))`) that
are not permutations of one another.
-/
lemma jordanCanonicalForm_uniqueness_sensitivity_counterexample :
    ∃ (α : Fin 2 → ℂ) (s : Fin 2 → ℕ) (α' : Fin 3 → ℂ) (s' : Fin 3 → ℕ),
      (∀ i, 1 ≤ s i) ∧
      (∀ j, 1 ≤ s' j) ∧
      (∑ i : Fin 2, s i) = (∑ j : Fin 3, s' j) ∧
      ¬ ∃ e : Fin 3 ≃ Fin 2, ∀ j : Fin 3, α' j = α (e j) ∧ s' j = s (e j) := by
  refine ⟨![2, 5], ![2, 1], ![2, 2, 5], ![1, 1, 1], ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp
  · intro j; fin_cases j <;> simp
  · norm_num [Fin.sum_univ_two, Fin.sum_univ_three]
  · rintro ⟨e, _⟩
    have hcard := Fintype.card_congr e
    simp at hcard

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V)
    {p q : ℕ} {α : Fin p → ℂ} {s : Fin p → ℕ} {α' : Fin q → ℂ} {s' : Fin q → ℕ}
    (d₁ : JordanDecomp T p α s) (d₂ : JordanDecomp T q α' s') : True := by
  let _ := T
  let _ := d₁
  let _ := d₂
  fail_if_success
    (have _ : ∃ e : Fin q ≃ Fin p, ∀ j : Fin q, α' j = α (e j) ∧ s' j = s (e j) := by aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.Checks.jordanCanonicalForm_uniqueness_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jordanCanonicalForm_uniqueness_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.Checks
