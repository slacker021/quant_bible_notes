import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.CharacterizationOfOrthogonalProjectionsViaSelfAdjointAndNormalIdempotents

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.CharacterizationOfOrthogonalProjectionsViaSelfAdjointAndNormalIdempotents
# Markdown Proof: [[Proof of Characterization of Orthogonal Projections via Self-Adjoint and Normal Idempotents]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the idempotence hypothesis (`P.comp P = P`) and exhibits a concrete
-- self-adjoint operator on `EuclideanSpace ℝ (Fin 2)` that is not an orthogonal projection
-- onto any subspace.
/--
Demonstrates that removing the idempotence premise admits the scaling operator `2 • id`
on `EuclideanSpace ℝ (Fin 2)`, which is self-adjoint (and hence normal) yet cannot equal
the orthogonal projection onto any subspace.
-/
lemma characterization_of_orthogonal_projections_sensitivity_counterexample :
    ∃ (P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      LinearMap.adjoint P = P ∧
      ¬ (∃ U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
          ∀ v : EuclideanSpace ℝ (Fin 2), P v = (U.orthogonalProjectionOnto v : EuclideanSpace ℝ (Fin 2))) := by
  let P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • LinearMap.id
  refine ⟨P, ?_, ?_⟩
  · simp [P, map_smul]
  · rintro ⟨U, h_proj⟩
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    have h_idem : P (P e₀) = P e₀ := by
      rw [h_proj e₀, h_proj (U.orthogonalProjectionOnto e₀ : EuclideanSpace ℝ (Fin 2))]
      exact congrArg Subtype.val
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (U.orthogonalProjectionOnto e₀))
    have h_coord : (P (P e₀)) 0 = (P e₀) 0 := congrArg (fun x => x 0) h_idem
    simp [P, e₀] at h_coord

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [Nontrivial V]
    (P : V →ₗ[𝕜] V)
    (h_idem : P.comp P = P) : True := by
  have _ := h_idem
  fail_if_success
    (have _ : ¬ (LinearMap.adjoint P = P →
        ∃ U : Submodule 𝕜 V, ∀ v : V, P v = (U.orthogonalProjectionOnto v : V)) := by aesop)
  fail_if_success
    (have _ : ¬ (LinearMap.adjoint P = P →
        ∃ U : Submodule 𝕜 V, ∀ v : V, P v = (U.orthogonalProjectionOnto v : V)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks.characterization_of_orthogonal_projections_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms characterization_of_orthogonal_projections_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks
