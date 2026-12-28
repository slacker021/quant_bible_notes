import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.SchursTheorem

/-!
# Audit Check: Schur's Theorem
Verifies the exported declarations, signatures, non-vacuity witness,
and axiom footprint of
`QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.SchursTheorem`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks

example
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
      ∀ i j : Fin (Module.finrank ℂ V), j < i →
        LinearMap.toMatrix b.toBasis b.toBasis T i j = 0 :=
  schurs_theorem T

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.schurs_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schurs_theorem

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.schurs_theorem_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schurs_theorem_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks
