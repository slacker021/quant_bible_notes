import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.FullLengthOrthonormalBases

/-!
# Audit Check: Full-Length Orthonormal Lists Are Orthonormal Bases
# Target Module: QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.FullLengthOrthonormalBases
-/

open QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2

-- Exact type-signature check for the primary theorem.
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (n : ℕ)
    (h_dim : Module.finrank 𝕜 V = n)
    (e : Fin n → V)
    (h_on : Orthonormal 𝕜 e) :
    ∃ b : OrthonormalBasis (Fin n) 𝕜 V, ∀ i : Fin n, b i = e i :=
  full_length_orthonormal_is_orthonormal_basis n h_dim e h_on

-- Exact type-signature check for the non-vacuity witness.
example :
    ∃ (e : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      Orthonormal ℝ e ∧
      e 0 ≠ e 1 :=
  full_length_orthonormal_is_orthonormal_basis_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.full_length_orthonormal_is_orthonormal_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms full_length_orthonormal_is_orthonormal_basis

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.full_length_orthonormal_is_orthonormal_basis_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms full_length_orthonormal_is_orthonormal_basis_witness
