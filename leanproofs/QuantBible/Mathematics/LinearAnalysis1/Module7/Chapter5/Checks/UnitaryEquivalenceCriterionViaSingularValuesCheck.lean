import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.UnitaryEquivalenceCriterionViaSingularValues

/-!
# Audit File for: UnitaryEquivalenceCriterionViaSingularValues
# Markdown Proof: [[Proof of Unitary Equivalence Criterion via Singular Values]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks

open scoped InnerProductSpace

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that without the unitary equivalence hypothesis, two linear
operators on `EuclideanSpace ℝ (Fin 2)` can have different eigenspace
dimensions for their Gram operators (here `T₁ = id` and `T₂ = 0` at `μ = 0`).
-/
lemma unitary_equiv_sensitivity_counterexample :
    ∃ (T₁ T₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      (¬ ∃ (S₁ S₂ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)),
        T₁ = S₁.toLinearMap ∘ₗ T₂ ∘ₗ S₂.toLinearMap) ∧
      Module.finrank ℝ (Module.End.eigenspace (LinearMap.adjoint T₁ ∘ₗ T₁) (0 : ℝ)) ≠
        Module.finrank ℝ (Module.End.eigenspace (LinearMap.adjoint T₂ ∘ₗ T₂) (0 : ℝ)) := by
  refine ⟨LinearMap.id, 0, ?_, ?_⟩
  · rintro ⟨S₁, S₂, h_eq⟩
    have h0 := congrArg
      (fun f => f (WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)) 0) h_eq
    simp at h0
  · have h_id : LinearMap.adjoint (LinearMap.id :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ LinearMap.id =
        LinearMap.id := by
      simp
    have h_zero : LinearMap.adjoint (0 :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
        (0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 0 := by
      simp
    rw [h_id, h_zero]
    have h_e1 : Module.End.eigenspace
        (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (0 : ℝ) = ⊥ := by
      ext v
      simp [Module.End.mem_eigenspace_iff]
    have h_e2 : Module.End.eigenspace
        (0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (0 : ℝ) = ⊤ := by
      ext v
      simp [Module.End.mem_eigenspace_iff]
    rw [h_e1, h_e2, finrank_bot, finrank_top]
    have h_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
      simp
    omega

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T₁ T₂ : V →ₗ[𝕜] V)
    (h_equiv : ∃ (S₁ S₂ : V ≃ₗᵢ[𝕜] V), T₁ = S₁.toLinearMap ∘ₗ T₂ ∘ₗ S₂.toLinearMap) : True := by
  have _ := h_equiv
  fail_if_success
    (have _ : ¬ (∀ μ : ℝ,
      Module.finrank 𝕜 (Module.End.eigenspace (LinearMap.adjoint T₁ ∘ₗ T₁) (μ : 𝕜)) =
        Module.finrank 𝕜 (Module.End.eigenspace (LinearMap.adjoint T₂ ∘ₗ T₂) (μ : 𝕜))) := by
      aesop)
  fail_if_success
    (have _ : ¬ (∀ μ : ℝ,
      Module.finrank 𝕜 (Module.End.eigenspace (LinearMap.adjoint T₁ ∘ₗ T₁) (μ : 𝕜)) =
        Module.finrank 𝕜 (Module.End.eigenspace (LinearMap.adjoint T₂ ∘ₗ T₂) (μ : 𝕜))) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks.unitary_equiv_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unitary_equiv_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks
