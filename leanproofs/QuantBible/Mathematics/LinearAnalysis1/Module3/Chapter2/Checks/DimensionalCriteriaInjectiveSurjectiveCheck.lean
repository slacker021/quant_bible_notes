import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.DimensionalCriteriaInjectiveSurjective

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.DimensionalCriteriaInjectiveSurjective
# Markdown Proof: [[Proof of Dimensional Criteria for Existence of Injective and Surjective Linear Maps]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexamples and automated-solver smoke tests.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples
/--
Demonstrates that dropping the dimension inequality $\dim V \le \dim W$ admits
concrete finite-dimensional real vector spaces ($\mathbb{R}^2$ and $\mathbb{R}^1$)
with no injective linear map between them.
-/
lemma proposition_1_sensitivity_counterexample :
    Module.finrank ℝ (Fin 1 → ℝ) < Module.finrank ℝ (Fin 2 → ℝ) ∧
    ¬ ∃ T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ), Function.Injective T := by
  constructor
  · rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 1)),
        Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 2))]
    simp
  · intro h_exists
    have h_le : Module.finrank ℝ (Fin 2 → ℝ) ≤ Module.finrank ℝ (Fin 1 → ℝ) :=
      (QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.proposition_1).mp h_exists
    rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 2)),
        Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 1))] at h_le
    simp at h_le

/--
Demonstrates that dropping the dimension inequality $\dim W \le \dim V$ admits
concrete finite-dimensional real vector spaces ($\mathbb{R}^1$ and $\mathbb{R}^2$)
with no surjective linear map from $\mathbb{R}^1$ to $\mathbb{R}^2$.
-/
lemma proposition_2_sensitivity_counterexample :
    Module.finrank ℝ (Fin 1 → ℝ) < Module.finrank ℝ (Fin 2 → ℝ) ∧
    ¬ ∃ T : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), Function.Surjective T := by
  constructor
  · rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 1)),
        Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 2))]
    simp
  · intro h_exists
    have h_le : Module.finrank ℝ (Fin 2 → ℝ) ≤ Module.finrank ℝ (Fin 1 → ℝ) :=
      (QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.proposition_2).mp h_exists
    rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 2)),
        Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 1))] at h_le
    simp at h_le

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Module.Finite 𝔽 V]
    {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Module.Finite 𝔽 W] : True := by
  fail_if_success
    (have _ : ¬ ((∃ T : V →ₗ[𝔽] W, Function.Injective T) ↔
        Module.finrank 𝔽 V ≤ Module.finrank 𝔽 W) := by aesop)
  fail_if_success
    (have _ : ¬ ((∃ T : V →ₗ[𝔽] W, Function.Surjective T) ↔
        Module.finrank 𝔽 W ≤ Module.finrank 𝔽 V) := by aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks.proposition_1_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_1_sensitivity_counterexample

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks.proposition_2_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_2_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks
