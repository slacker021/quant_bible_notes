import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.TriangleAndReverseTriangleInequality

/-!
# Audit Check: Triangle Inequality and Reverse Triangle Inequality
Verifies the exported declarations and signatures of
`QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.TriangleAndReverseTriangleInequality`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.Checks

example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v : V) :
    ‖u + v‖ ≤ ‖u‖ + ‖v‖ :=
  triangle_inequality (𝕜 := 𝕜) u v

example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v : V) :
    ‖u + v‖ = ‖u‖ + ‖v‖ ↔
      (∃ c : ℝ, 0 ≤ c ∧ u = (c : 𝕜) • v) ∨ (∃ c : ℝ, 0 ≤ c ∧ v = (c : 𝕜) • u) :=
  triangle_inequality_eq_iff u v

example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v : V) :
    |‖u‖ - ‖v‖| ≤ ‖u - v‖ :=
  reverse_triangle_inequality (𝕜 := 𝕜) u v

example {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (u v : EuclideanSpace 𝕜 (Fin 2)),
      u ≠ 0 ∧ v ≠ 0 ∧
      ‖u + v‖ < ‖u‖ + ‖v‖ ∧
      |‖u‖ - ‖v‖| < ‖u - v‖ :=
  triangle_and_reverse_triangle_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.triangle_inequality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms triangle_inequality

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.triangle_inequality_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms triangle_inequality_eq_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.reverse_triangle_inequality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reverse_triangle_inequality

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.triangle_and_reverse_triangle_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms triangle_and_reverse_triangle_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.Checks
