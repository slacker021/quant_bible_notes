import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.FourierExpansionAndParseval

/-!
# Audit Check: Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates
Verifies the exported declarations and signatures of
`QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.FourierExpansionAndParseval`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks

example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (v : V) :
    v = ∑ k : Fin n, inner 𝕜 (e k) v • e k :=
  fourier_expansion e v

example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (v : V) :
    ‖v‖ ^ 2 = ∑ k : Fin n, ‖inner 𝕜 (e k) v‖ ^ 2 :=
  parseval_identity e v

example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (u v : V) :
    inner 𝕜 u v = ∑ k : Fin n, starRingEnd 𝕜 (inner 𝕜 (e k) u) * inner 𝕜 (e k) v :=
  inner_product_coordinates e u v

example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (u v : V) :
    v = ∑ k : Fin n, inner 𝕜 (e k) v • e k ∧
    ‖v‖ ^ 2 = ∑ k : Fin n, ‖inner 𝕜 (e k) v‖ ^ 2 ∧
    inner 𝕜 u v = ∑ k : Fin n, starRingEnd 𝕜 (inner 𝕜 (e k) u) * inner 𝕜 (e k) v :=
  fourier_expansion_and_parseval e u v

example {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (e : OrthonormalBasis (Fin 2) 𝕜 (EuclideanSpace 𝕜 (Fin 2)))
      (u v : EuclideanSpace 𝕜 (Fin 2)),
      u ≠ 0 ∧
      v ≠ 0 ∧
      u ≠ v ∧
      v = ∑ k : Fin 2, inner 𝕜 (e k) v • e k ∧
      ‖v‖ ^ 2 = ∑ k : Fin 2, ‖inner 𝕜 (e k) v‖ ^ 2 ∧
      inner 𝕜 u v = ∑ k : Fin 2, starRingEnd 𝕜 (inner 𝕜 (e k) u) * inner 𝕜 (e k) v :=
  fourier_expansion_and_parseval_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.fourier_expansion_and_parseval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_expansion_and_parseval

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks
