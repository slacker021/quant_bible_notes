import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.FailureOfRieszInInfiniteDim

/-!
# Audit Check: Failure of Riesz Representation in Infinite-Dimensional Spaces
Verifies the exported declarations, signatures, non-vacuity witness,
and axiom footprint of
`QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.FailureOfRieszInInfiniteDim`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks

example :
    evalZero constOneFun = 1 ∧
    l2Inner constOneFun sqFun = 2 / 3 ∧
    evalZero constOneFun ≠ l2Inner constOneFun sqFun :=
  evalZero_ne_l2Inner_sq_witness

example :
    ¬ ∃ g : CUnitSymmInterval, ∀ f : CUnitSymmInterval, evalZero f = l2Inner f g :=
  failure_of_riesz_in_infinite_dim

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.evalZero_ne_l2Inner_sq_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms evalZero_ne_l2Inner_sq_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.failure_of_riesz_in_infinite_dim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms failure_of_riesz_in_infinite_dim

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks
