import QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.SubspaceCriterion
import Mathlib.Tactic.Linarith

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.SubspaceCriterion
# Markdown Proof: [[Proof of the Subspace Criterion]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the additive-identity premise `(0 : V) ∈ U` and exhibits `U = ∅ : Set ℝ`,
-- which satisfies both closure conditions yet is not a subspace of `ℝ`.
/--
Demonstrates that removing the additive-identity requirement `(0 : V) ∈ U`
admits the empty subset `∅ ⊆ ℝ`, which is vacuously closed under addition and
scalar multiplication yet fails to be a subspace.
-/
lemma subspace_criterion_sensitivity_counterexample :
    ∃ (U : Set ℝ),
      (∀ u ∈ U, ∀ w ∈ U, u + w ∈ U) ∧
      (∀ (a : ℝ), ∀ u ∈ U, a • u ∈ U) ∧
      ¬ (∃ S : Submodule ℝ ℝ, (S : Set ℝ) = U) := by
  refine ⟨∅, ?_, ?_, ?_⟩
  · intro u hu
    exact False.elim hu
  · intro a u hu
    exact False.elim hu
  · rintro ⟨S, hS⟩
    have h_zero : (0 : ℝ) ∈ (∅ : Set ℝ) := by
      rw [← hS]
      exact S.zero_mem
    exact h_zero

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (U : Set V)
    (h_zero : (0 : V) ∈ U)
    (h_add : ∀ u ∈ U, ∀ w ∈ U, u + w ∈ U)
    (h_smul : ∀ (a : 𝔽), ∀ u ∈ U, a • u ∈ U) : True := by
  have _ := And.intro h_zero (And.intro h_add h_smul)
  fail_if_success
    (have _ : ¬ (∃ S : Submodule 𝔽 V, (S : Set V) = U) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ S : Submodule 𝔽 V, (S : Set V) = U) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.Checks.subspace_criterion_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_criterion_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.Checks
