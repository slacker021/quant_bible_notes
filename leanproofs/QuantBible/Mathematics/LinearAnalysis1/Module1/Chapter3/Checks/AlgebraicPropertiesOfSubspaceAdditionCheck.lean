import QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.AlgebraicPropertiesOfSubspaceAddition

/-!
# Audit File for: Chapter3.AlgebraicPropertiesOfSubspaceAddition
# Markdown Proof: [[Proof of Algebraic Properties of Subspace Addition]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the identity hypothesis from
`subspace_add_identity_unique` admits a concrete subspace of `ℝ` that is
distinct from `⊥`.
-/
lemma subspace_add_identity_unique_sensitivity_counterexample :
    ∃ (Z : Submodule ℝ ℝ),
      ¬ (∀ U : Submodule ℝ ℝ, U ⊔ Z = U) ∧ Z ≠ ⊥ := by
  refine ⟨⊤, ?_, top_ne_bot⟩
  intro h_id
  have h_bot : (⊥ : Submodule ℝ ℝ) ⊔ ⊤ = ⊥ := h_id ⊥
  rw [bot_sup_eq] at h_bot
  exact top_ne_bot h_bot

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽] {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (U W : Submodule 𝔽 V)
    (Z : Submodule 𝔽 V)
    (h_id : ∀ A : Submodule 𝔽 V, A ⊔ Z = A) : True := by
  have _ := U
  have _ := W
  have _ := h_id
  fail_if_success
    (have _ : ¬ (U ⊔ W = W ⊔ U) := by aesop)
  fail_if_success
    (have _ : ¬ (Z = ⊥) := by aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.Checks.subspace_add_identity_unique_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_add_identity_unique_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.Checks
