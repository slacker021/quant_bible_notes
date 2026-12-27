import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.StructuralPropertiesTranslates

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module3.Chapter5.StructuralPropertiesTranslates
# Markdown Proof: [[Proof of Structural Properties of Translates and Linear Solution Sets]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter5.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the nonempty hypothesis in Proposition 3 still fails to
produce a translate when `A = ∅`, since every translate contains its base point.
-/
lemma structural_properties_translates_empty_counterexample :
    (∀ v ∈ (∅ : Set ℝ), ∀ w ∈ (∅ : Set ℝ), ∀ lam : ℝ,
      lam • v + (1 - lam) • w ∈ (∅ : Set ℝ)) ∧
    ¬ ∃ (a : ℝ) (U : Submodule ℝ ℝ),
      (∅ : Set ℝ) = {z : ℝ | ∃ u ∈ U, z = a + u} := by
  constructor
  · intro _ hv
    exact False.elim hv
  · rintro ⟨a, U, h_eq⟩
    have ha : a ∈ {z : ℝ | ∃ u ∈ U, z = a + u} := ⟨0, U.zero_mem, by rw [add_zero]⟩
    rw [← h_eq] at ha
    exact ha

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (U W : Submodule 𝔽 V)
    (v x : V) : True := by
  have _ := (U, W, v, x)
  fail_if_success
    (have _ : ¬ ({z : V | ∃ u ∈ U, z = v + u} = {z : V | ∃ w ∈ W, z = x + w} → U = W) :=
      by aesop)
  fail_if_success
    (have _ : ¬ ({z : V | ∃ u ∈ U, z = v + u} = {z : V | ∃ w ∈ W, z = x + w} → U = W) :=
      by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.Checks.structural_properties_translates_empty_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms structural_properties_translates_empty_counterexample

end QuantBible.LinearAnalysis1.Module3.Chapter5.Checks
