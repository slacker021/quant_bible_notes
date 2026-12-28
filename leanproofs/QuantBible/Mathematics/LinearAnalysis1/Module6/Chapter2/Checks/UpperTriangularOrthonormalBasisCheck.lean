import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.UpperTriangularOrthonormalBasis

/-!
# Audit Check: Upper-Triangular Matrix with Respect to an Orthonormal Basis
# Target Module: QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.UpperTriangularOrthonormalBasis
-/

open QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2

-- Exact type-signature check for the primary theorem.
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (n : ℕ)
    (h_dim : Module.finrank 𝕜 V = n)
    (T : V →ₗ[𝕜] V) :
    (∃ b : OrthonormalBasis (Fin n) 𝕜 V,
      (LinearMap.toMatrix b.toBasis b.toBasis T).IsUpperTriangular) ↔
      (minpoly 𝕜 T).Splits :=
  upper_triangular_orthonormal_basis_iff_minpoly_splits n h_dim T

-- Exact type-signature check for the non-vacuity witness.
example :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))),
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      (LinearMap.toMatrix b.toBasis b.toBasis T).IsUpperTriangular ∧
      (minpoly ℝ T).Splits :=
  upper_triangular_orthonormal_basis_iff_minpoly_splits_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.upper_triangular_orthonormal_basis_iff_minpoly_splits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms upper_triangular_orthonormal_basis_iff_minpoly_splits

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.upper_triangular_orthonormal_basis_iff_minpoly_splits_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms upper_triangular_orthonormal_basis_iff_minpoly_splits_witness
