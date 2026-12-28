import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.StructuralCharacterizationsOfOrthogonalProjections

/-!
# Audit Check: Structural Characterizations of Orthogonal Projections
# Target Module: QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.StructuralCharacterizationsOfOrthogonalProjections
-/

open QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3

-- Exact type-signature check for the primary theorem.
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (P : V →ₗ[𝕜] V) :
    ((∃ U : Submodule 𝕜 V, P = U.starProjection.toLinearMap) ↔
      (P.comp P = P ∧ ∀ u ∈ LinearMap.range P, ∀ w ∈ LinearMap.ker P, inner 𝕜 w u = 0)) ∧
    ((P.comp P = P ∧ ∀ u ∈ LinearMap.range P, ∀ w ∈ LinearMap.ker P, inner 𝕜 w u = 0) ↔
      (P.comp P = P ∧ ∀ v : V, ‖P v‖ ≤ ‖v‖)) :=
  structural_characterizations_of_orthogonal_projections P

-- Exact type-signature check for the non-vacuity witness.
example :
    ∃ (P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      P ≠ 0 ∧
      P ≠ LinearMap.id ∧
      (∃ U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), P = U.starProjection.toLinearMap) ∧
      (P.comp P = P ∧ ∀ u ∈ LinearMap.range P, ∀ w ∈ LinearMap.ker P, inner ℝ w u = 0) ∧
      (P.comp P = P ∧ ∀ v : EuclideanSpace ℝ (Fin 2), ‖P v‖ ≤ ‖v‖) :=
  structural_characterizations_of_orthogonal_projections_witness

-- Lightweight poison-pill smoke test ensuring the negation is not derivable.
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (P : V →ₗ[𝕜] V) :
    ((∃ U : Submodule 𝕜 V, P = U.starProjection.toLinearMap) ↔
      (P.comp P = P ∧ ∀ u ∈ LinearMap.range P, ∀ w ∈ LinearMap.ker P, inner 𝕜 w u = 0)) ∧
    ((P.comp P = P ∧ ∀ u ∈ LinearMap.range P, ∀ w ∈ LinearMap.ker P, inner 𝕜 w u = 0) ↔
      (P.comp P = P ∧ ∀ v : V, ‖P v‖ ≤ ‖v‖)) := by
  fail_if_success
    exfalso
    linarith
  exact structural_characterizations_of_orthogonal_projections P

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.structural_characterizations_of_orthogonal_projections' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms structural_characterizations_of_orthogonal_projections

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.structural_characterizations_of_orthogonal_projections_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms structural_characterizations_of_orthogonal_projections_witness
