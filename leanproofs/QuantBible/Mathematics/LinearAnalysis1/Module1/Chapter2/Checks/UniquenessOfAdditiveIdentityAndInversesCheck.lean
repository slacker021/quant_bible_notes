import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.UniquenessOfAdditiveIdentityAndInverses

/-!
# Audit File for: UniquenessOfAdditiveIdentityAndInverses
# Markdown Proof: [[Proof of Uniqueness of Additive Identity and Inverses]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the additive-identity hypothesis `h_z₂` and exhibits distinct elements in `ℝ`
-- where only `z₁` is an additive identity and `z₂ ≠ z₁`.
/--
Demonstrates that removing the additive identity assumption on `z₂` permits distinct elements
in `ℝ` such that `z₁` is an additive identity while `z₂ ≠ z₁`.
-/
lemma unique_additive_identity_sensitivity_counterexample :
    ∃ (z₁ z₂ : ℝ),
      (∀ v : ℝ, v + z₁ = v) ∧
      z₂ ≠ z₁ := by
  refine ⟨0, 1, ?_, by norm_num⟩
  intro v
  exact add_zero v

-- Drops the additive-inverse hypothesis `h_w₂` and exhibits distinct elements `w₁, w₂` in `ℝ`
-- such that `w₁` is an additive inverse of `v = 1` while `w₁ ≠ w₂`.
/--
Demonstrates that removing the additive inverse assumption on `w₂` permits distinct elements
in `ℝ` such that `w₁` satisfies `v + w₁ = z` while `w₁ ≠ w₂`.
-/
lemma unique_additive_inverse_sensitivity_counterexample :
    ∃ (z v w₁ w₂ : ℝ),
      (∀ x : ℝ, x + z = x) ∧
      v + w₁ = z ∧
      w₁ ≠ w₂ := by
  refine ⟨0, 1, -1, 0, ?_, by norm_num, by norm_num⟩
  intro x
  exact add_zero x

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (z₁ z₂ : V)
    (h_z₁ : ∀ v : V, v + z₁ = v)
    (h_z₂ : ∀ v : V, v + z₂ = v) : True := by
  have _ := h_z₁
  have _ := h_z₂
  fail_if_success
    (have _ : z₂ ≠ z₁ := by aesop)
  fail_if_success
    (have _ : z₂ ≠ z₁ := by linarith)
  trivial

example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (z : V)
    (h_z : ∀ x : V, x + z = x)
    (v w₁ w₂ : V)
    (h_w₁ : v + w₁ = z)
    (h_w₂ : v + w₂ = z) : True := by
  have _ := h_z
  have _ := h_w₁
  have _ := h_w₂
  fail_if_success
    (have _ : w₁ ≠ w₂ := by aesop)
  fail_if_success
    (have _ : w₁ ≠ w₂ := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for Counterexamples
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.Checks.unique_additive_identity_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unique_additive_identity_sensitivity_counterexample

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.Checks.unique_additive_inverse_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unique_additive_inverse_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.Checks
