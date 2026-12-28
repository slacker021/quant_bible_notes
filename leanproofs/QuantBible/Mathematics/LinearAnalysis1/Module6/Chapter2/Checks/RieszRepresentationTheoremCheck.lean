import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.RieszRepresentationTheorem

/-!
# Audit Check: Riesz Representation Theorem
Verifies the exported declarations and signatures of
`QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.RieszRepresentationTheorem`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks

example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (hdim : Module.finrank 𝕜 V = 0)
    (φ : V →ₗ[𝕜] 𝕜) :
    ∃! v : V, ∀ u : V, φ u = inner 𝕜 v u :=
  riesz_representation_zero hdim φ

example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (φ : V →ₗ[𝕜] 𝕜) :
    ∃! v : V, ∀ u : V, φ u = inner 𝕜 v u :=
  riesz_representation_theorem φ

example {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (φ : EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] 𝕜)
      (v : EuclideanSpace 𝕜 (Fin 3)),
      v ≠ 0 ∧
      (∀ u : EuclideanSpace 𝕜 (Fin 3), φ u = inner 𝕜 v u) ∧
      (∀ w : EuclideanSpace 𝕜 (Fin 3), (∀ u, φ u = inner 𝕜 w u) → w = v) :=
  riesz_representation_theorem_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.riesz_representation_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riesz_representation_theorem

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks
