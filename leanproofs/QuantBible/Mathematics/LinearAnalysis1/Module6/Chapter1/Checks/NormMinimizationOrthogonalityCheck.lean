import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.NormMinimizationOrthogonality

/-!
# Audit Check: Norm-Minimization Characterization of Orthogonality
Verifies the exported declarations and signatures of
`QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.NormMinimizationOrthogonality`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.Checks

example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v : V) :
    inner 𝕜 u v = 0 ↔ ∀ a : 𝕜, ‖u‖ ≤ ‖u + a • v‖ :=
  norm_minimization_iff_orthogonal u v

example {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (u v : EuclideanSpace 𝕜 (Fin 2)),
      u ≠ 0 ∧ v ≠ 0 ∧ inner 𝕜 u v = 0 ∧ ∀ a : 𝕜, ‖u‖ ≤ ‖u + a • v‖ :=
  norm_minimization_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.norm_minimization_iff_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_minimization_iff_orthogonal

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.norm_minimization_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_minimization_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.Checks
