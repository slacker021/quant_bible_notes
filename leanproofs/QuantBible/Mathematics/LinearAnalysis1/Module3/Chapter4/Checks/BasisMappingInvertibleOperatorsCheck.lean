import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.BasisMappingInvertibleOperators

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.BasisMappingInvertibleOperators
# Markdown Proof: [[Proof of Basis-Mapping Characterization of Invertible Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that on the finite-dimensional space `Fin 2 → ℝ`, dropping
invertibility (using the zero operator) violates the basis-mapping property.
-/
lemma basis_mapping_invertible_operators_sensitivity_counterexample :
    ∃ T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
      ¬ (∃ S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
          S.comp T = LinearMap.id ∧ T.comp S = LinearMap.id) ∧
      ¬ (∃ b : Module.Basis (Fin (Module.finrank ℝ (Fin 2 → ℝ))) ℝ (Fin 2 → ℝ),
          LinearIndependent ℝ (T ∘ b) ∧ Submodule.span ℝ (Set.range (T ∘ b)) = ⊤) := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := 0
  have h_not_inv :
      ¬ (∃ S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
          S.comp T = LinearMap.id ∧ T.comp S = LinearMap.id) := by
    rintro ⟨S, hST, _⟩
    have h_app := congrArg (fun f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) => f (fun _ => (1 : ℝ)) 0) hST
    simp [T] at h_app
  have h_equiv := basis_mapping_invertible_operators T
  have h_not_c :
      ¬ (∃ b : Module.Basis (Fin (Module.finrank ℝ (Fin 2 → ℝ))) ℝ (Fin 2 → ℝ),
          LinearIndependent ℝ (T ∘ b) ∧ Submodule.span ℝ (Set.range (T ∘ b)) = ⊤) := by
    intro h_c
    exact h_not_inv (h_equiv.1.mpr (h_equiv.2.mpr h_c))
  exact ⟨T, h_not_inv, h_not_c⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F V : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    [FiniteDimensional F V]
    (T : V →ₗ[F] V) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ (((∃ S : V →ₗ[F] V, S.comp T = LinearMap.id ∧ T.comp S = LinearMap.id) ↔
      (∀ b : Module.Basis (Fin (Module.finrank F V)) F V,
        LinearIndependent F (T ∘ b) ∧ Submodule.span F (Set.range (T ∘ b)) = ⊤)) ∧
      ((∀ b : Module.Basis (Fin (Module.finrank F V)) F V,
        LinearIndependent F (T ∘ b) ∧ Submodule.span F (Set.range (T ∘ b)) = ⊤) ↔
      (∃ b : Module.Basis (Fin (Module.finrank F V)) F V,
        LinearIndependent F (T ∘ b) ∧ Submodule.span F (Set.range (T ∘ b)) = ⊤))) := by aesop)
  fail_if_success
    (have _ : ¬ (((∃ S : V →ₗ[F] V, S.comp T = LinearMap.id ∧ T.comp S = LinearMap.id) ↔
      (∀ b : Module.Basis (Fin (Module.finrank F V)) F V,
        LinearIndependent F (T ∘ b) ∧ Submodule.span F (Set.range (T ∘ b)) = ⊤)) ∧
      ((∀ b : Module.Basis (Fin (Module.finrank F V)) F V,
        LinearIndependent F (T ∘ b) ∧ Submodule.span F (Set.range (T ∘ b)) = ⊤) ↔
      (∃ b : Module.Basis (Fin (Module.finrank F V)) F V,
        LinearIndependent F (T ∘ b) ∧ Submodule.span F (Set.range (T ∘ b)) = ⊤))) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks.basis_mapping_invertible_operators_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms basis_mapping_invertible_operators_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks
