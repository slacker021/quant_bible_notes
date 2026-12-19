import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.InductionPrinciple

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.InductionPrinciple
# Markdown Proof: [[Proof that Induction Works]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexamples and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples

/--
Demonstrates that removing the base-case premise `(1 : ℝ) ∈ E` admits the empty set `∅`,
which is a subset of `RealNat` closed under succession yet not equal to `RealNat`.
-/
lemma induction_no_base_counterexample :
    ∃ E : Set ℝ,
      E ⊆ RealNat ∧
      (∀ n ∈ RealNat, n ∈ E → n + 1 ∈ E) ∧
      E ≠ RealNat := by
  refine ⟨∅, Set.empty_subset _, fun _ _ h => False.elim h, ?_⟩
  intro h_eq
  have h1 : (1 : ℝ) ∈ (∅ : Set ℝ) := by
    rw [h_eq]
    exact one_mem_realNat
  exact h1

/--
Demonstrates that removing the inductive-step premise admits the singleton `{1}`,
which is a subset of `RealNat` containing `1` yet not equal to `RealNat`.
-/
lemma induction_no_step_counterexample :
    ∃ E : Set ℝ,
      E ⊆ RealNat ∧
      (1 : ℝ) ∈ E ∧
      E ≠ RealNat := by
  refine ⟨{(1 : ℝ)}, ?_, Set.mem_singleton 1, ?_⟩
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact one_mem_realNat
  · intro h_eq
    have h2_mem : (2 : ℝ) ∈ RealNat := by
      have h_two : (1 : ℝ) + 1 = 2 := by norm_num
      rw [← h_two]
      exact add_one_mem_realNat one_mem_realNat
    rw [← h_eq] at h2_mem
    have h2_eq : (2 : ℝ) = 1 := Set.mem_singleton_iff.mp h2_mem
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    (E : Set ℝ)
    (h_sub : E ⊆ RealNat)
    (h_base : (1 : ℝ) ∈ E)
    (h_step : ∀ n ∈ RealNat, n ∈ E → n + 1 ∈ E) : True := by
  have _ := h_sub
  have _ := h_base
  have _ := h_step
  fail_if_success (have _ : E ≠ RealNat := by aesop)
  fail_if_success (have _ : E ≠ RealNat := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.induction_no_base_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms induction_no_base_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.induction_no_step_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms induction_no_step_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
