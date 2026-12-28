import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.PythagoreanTheorem

/-!
# Audit Check: Pythagorean Theorem in Inner Product Spaces
Verifies the exported declarations and signatures of
`QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.PythagoreanTheorem`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.Checks

example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v : V)
    (h_orth : inner 𝕜 u v = 0) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 :=
  pythagorean_theorem u v h_orth

example
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : V) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 ↔ inner ℝ u v = 0 :=
  pythagorean_iff_orthogonal_real u v

example
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (u v : V) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 ↔ (inner ℂ u v).re = 0 :=
  pythagorean_iff_re_inner_zero_complex u v

example {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (u v : EuclideanSpace 𝕜 (Fin 2)),
      u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ inner 𝕜 u v = 0 ∧ ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 :=
  pythagorean_theorem_witness

example :
    ∃ (u v : ℂ),
      ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 ∧ inner ℂ u v ≠ 0 :=
  pythagorean_converse_counterexample_complex

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.pythagorean_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pythagorean_theorem

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.Checks
