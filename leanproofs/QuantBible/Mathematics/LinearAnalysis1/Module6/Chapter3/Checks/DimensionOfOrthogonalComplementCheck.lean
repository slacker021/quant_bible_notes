import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.DimensionOfOrthogonalComplement

/-!
# Audit Check: Dimension of the Orthogonal Complement
# Target Module: QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.DimensionOfOrthogonalComplement
-/

open QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3

-- Exact type-signature check for the primary theorem.
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (U : Submodule 𝕜 V) :
    Module.finrank 𝕜 Uᗮ = Module.finrank 𝕜 V - Module.finrank 𝕜 U :=
  dimension_of_orthogonal_complement U

-- Exact type-signature check for the non-vacuity witness.
example :
    ∃ (U : Submodule ℝ (EuclideanSpace ℝ (Fin 3))),
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 ∧
      Module.finrank ℝ U = 2 ∧
      Module.finrank ℝ Uᗮ = 1 ∧
      Module.finrank ℝ Uᗮ =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - Module.finrank ℝ U :=
  dimension_of_orthogonal_complement_witness

-- Lightweight poison-pill smoke test ensuring the negation is not derivable.
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (U : Submodule 𝕜 V) :
    Module.finrank 𝕜 Uᗮ = Module.finrank 𝕜 V - Module.finrank 𝕜 U := by
  fail_if_success
    exfalso
    linarith
  exact dimension_of_orthogonal_complement U

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.dimension_of_orthogonal_complement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimension_of_orthogonal_complement

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.dimension_of_orthogonal_complement_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimension_of_orthogonal_complement_witness
