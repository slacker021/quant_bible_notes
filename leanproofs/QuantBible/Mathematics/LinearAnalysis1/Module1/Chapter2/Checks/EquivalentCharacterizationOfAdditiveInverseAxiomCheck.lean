import QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.EquivalentCharacterizationOfAdditiveInverseAxiom

/-!
# Audit File for:
#   QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2
#   .EquivalentCharacterizationOfAdditiveInverseAxiom
# Markdown Proof: [[Proof of Equivalent Characterization of Additive Inverse Axiom]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the scalar distributivity axiom (`h_add_smul`) and exhibits a concrete model on `ℕ`
-- over `ℝ` satisfying the remaining shared axioms and `0 • v = 0`, yet failing the additive
-- inverse axiom.
/--
Demonstrates that removing scalar distributivity breaks the converse direction of
`equivalent_characterization_of_additive_inverse_axiom`: on `ℕ` with standard addition and
indicator scalar multiplication, `0 • v = 0` holds while `1` has no additive inverse.
-/
lemma equivalent_characterization_of_additive_inverse_axiom_sensitivity_counterexample :
    ∃ (smul : ℝ → ℕ → ℕ),
      (∀ u v : ℕ, u + v = v + u) ∧
      (∀ u v w : ℕ, (u + v) + w = u + (v + w)) ∧
      (∀ v : ℕ, v + 0 = v) ∧
      (∀ v : ℕ, smul 1 v = v) ∧
      (∀ (a b : ℝ) (v : ℕ), smul (a * b) v = smul a (smul b v)) ∧
      (∀ (a : ℝ) (u v : ℕ), smul a (u + v) = smul a u + smul a v) ∧
      (∀ v : ℕ, smul 0 v = 0) ∧
      ¬ (∀ v : ℕ, ∃ w : ℕ, v + w = 0) := by
  classical
  refine ⟨fun a v => if a = 0 then 0 else v, add_comm, add_assoc, add_zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    simp
  · intro a b v
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
  · intro a u v
    by_cases ha : a = 0 <;> simp [ha]
  · intro v
    simp
  · intro h_inv
    obtain ⟨w, hw⟩ := h_inv 1
    omega

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝔽 V : Type*}
    [Field 𝔽]
    [Add V]
    [SMul 𝔽 V]
    (zero_V : V)
    (h_add_comm : ∀ u v : V, u + v = v + u)
    (h_add_assoc : ∀ u v w : V, (u + v) + w = u + (v + w))
    (h_add_zero : ∀ v : V, v + zero_V = v)
    (h_one_smul : ∀ v : V, (1 : 𝔽) • v = v)
    (h_mul_smul : ∀ (a b : 𝔽) (v : V), (a * b) • v = a • (b • v))
    (h_smul_add : ∀ (a : 𝔽) (u v : V), a • (u + v) = a • u + a • v)
    (h_add_smul : ∀ (a b : 𝔽) (v : V), (a + b) • v = a • v + b • v) : True := by
  let _ := zero_V
  have _ := h_add_comm
  have _ := h_add_assoc
  have _ := h_add_zero
  have _ := h_one_smul
  have _ := h_mul_smul
  have _ := h_smul_add
  have _ := h_add_smul
  fail_if_success
    (have _ : ¬ ((∀ v : V, ∃ w : V, v + w = zero_V) ↔ (∀ v : V, (0 : 𝔽) • v = zero_V)) := by
      simp)
  fail_if_success
    (have _ : ¬ ((∀ v : V, ∃ w : V, v + w = zero_V) ↔ (∀ v : V, (0 : 𝔽) • v = zero_V)) := by
      tauto)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.Checks.equivalent_characterization_of_additive_inverse_axiom_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalent_characterization_of_additive_inverse_axiom_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.Checks
