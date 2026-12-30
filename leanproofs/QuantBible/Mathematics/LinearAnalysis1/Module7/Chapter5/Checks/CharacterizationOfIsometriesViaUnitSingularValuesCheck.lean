import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.CharacterizationOfIsometriesViaUnitSingularValues

/-!
# Audit File for: CharacterizationOfIsometriesViaUnitSingularValues
# Markdown Proof: [[Proof of Characterization of Isometries via Unit Singular Values]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the unit-singular-value condition admits a concrete
linear map on `ℝ²` (scaling by `2`) that is not an isometry.
-/
lemma characterization_of_isometries_via_unit_singular_values_counterexample :
    ∃ (S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      ¬ (∀ v : EuclideanSpace ℝ (Fin 2), ‖S v‖ = ‖v‖) := by
  refine ⟨(2 : ℝ) • LinearMap.id, by simp, ?_⟩
  intro h_iso
  have h := h_iso (EuclideanSpace.single 0 1)
  have h_norm : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp [PiLp.norm_single]
  have h_smul : ‖((2 : ℝ) • (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2))) (EuclideanSpace.single 0 (1 : ℝ))‖ = 2 := by
    simp [norm_smul, h_norm]
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (S : V →ₗ[𝕜] W)
    {n : ℕ}
    (hn : Module.finrank 𝕜 V = n) : True := by
  have _ := S
  have _ := hn
  fail_if_success
    (have _ : ¬ ((∀ v : V, ‖S v‖ = ‖v‖) ↔
      ∀ i : Fin n,
        Real.sqrt
          ((LinearMap.isSymmetric_adjoint_comp_self S).eigenvalues hn i) = 1) := by aesop)
  fail_if_success
    (have _ : ¬ ((∀ v : V, ‖S v‖ = ‖v‖) ↔
      ∀ i : Fin n,
        Real.sqrt
          ((LinearMap.isSymmetric_adjoint_comp_self S).eigenvalues hn i) = 1) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks.characterization_of_isometries_via_unit_singular_values_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms characterization_of_isometries_via_unit_singular_values_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks
