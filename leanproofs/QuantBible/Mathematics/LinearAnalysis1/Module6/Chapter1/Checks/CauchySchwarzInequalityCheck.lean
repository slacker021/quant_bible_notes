import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.CauchySchwarzInequality

/-!
# Audit Check: Cauchy-Schwarz Inequality
Verifies the exported declarations and signatures of
`QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.CauchySchwarzInequality`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.Checks

example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v : V) :
    ‖inner 𝕜 u v‖ ≤ ‖u‖ * ‖v‖ :=
  cauchy_schwarz_inequality u v

example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v : V) :
    ‖inner 𝕜 u v‖ = ‖u‖ * ‖v‖ ↔ (∃ c : 𝕜, u = c • v) ∨ (∃ c : 𝕜, v = c • u) :=
  cauchy_schwarz_eq_iff u v

example {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (u v w : EuclideanSpace 𝕜 (Fin 2)),
      u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
      ‖inner 𝕜 u v‖ < ‖u‖ * ‖v‖ ∧
      ‖inner 𝕜 u w‖ = ‖u‖ * ‖w‖ :=
  cauchy_schwarz_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.cauchy_schwarz_inequality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_schwarz_inequality

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.cauchy_schwarz_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_schwarz_eq_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.cauchy_schwarz_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_schwarz_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.Checks
