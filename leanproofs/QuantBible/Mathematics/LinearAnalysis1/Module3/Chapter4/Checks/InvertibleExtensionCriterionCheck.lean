import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.InvertibleExtensionCriterion

/-!
# Audit File for: InvertibleExtensionCriterion
# Markdown Proof: [[Proof of Invertible Extension Criterion for Injective Maps on Subspaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping injectivity (taking the zero map on the entire space
`Fin 2 → ℝ`) prevents any extension to an invertible linear operator.
-/
lemma invertible_extension_criterion_sensitivity_counterexample :
    ∃ (U : Submodule ℝ (Fin 2 → ℝ))
      (S : U →ₗ[ℝ] (Fin 2 → ℝ)),
      ¬ Function.Injective S ∧
      ¬ ∃ T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
          (∃ R : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), R.comp T = LinearMap.id ∧ T.comp R = LinearMap.id) ∧
          ∀ u : U, T u = S u := by
  let U : Submodule ℝ (Fin 2 → ℝ) := ⊤
  let S : U →ₗ[ℝ] (Fin 2 → ℝ) := 0
  have h_not_inj : ¬ Function.Injective S := by
    intro h_inj
    let u₁ : U := ⟨0, trivial⟩
    let u₂ : U := ⟨fun _ => 1, trivial⟩
    have h_eq : S u₁ = S u₂ := rfl
    have h_u := h_inj h_eq
    have h_val := congrFun (congrArg Subtype.val h_u) 0
    simp [u₁, u₂] at h_val
  have h_not_ext :
      ¬ ∃ T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
          (∃ R : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), R.comp T = LinearMap.id ∧ T.comp R = LinearMap.id) ∧
          ∀ u : U, T u = S u := by
    intro h_ext
    exact h_not_inj ((invertible_extension_criterion U S).mpr h_ext)
  exact ⟨U, S, h_not_inj, h_not_ext⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F V : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    [FiniteDimensional F V]
    (U : Submodule F V)
    (S : U →ₗ[F] V) : True := by
  have _ := S
  fail_if_success
    (have _ : ¬ (Function.Injective S ↔
      ∃ T : V →ₗ[F] V,
        (∃ R : V →ₗ[F] V, R.comp T = LinearMap.id ∧ T.comp R = LinearMap.id) ∧
        ∀ u : U, T u = S u) := by aesop)
  fail_if_success
    (have _ : ¬ (Function.Injective S ↔
      ∃ T : V →ₗ[F] V,
        (∃ R : V →ₗ[F] V, R.comp T = LinearMap.id ∧ T.comp R = LinearMap.id) ∧
        ∀ u : U, T u = S u) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks.invertible_extension_criterion_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invertible_extension_criterion_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks
