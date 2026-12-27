import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.DualityInjectivityDualSurjectivity

/-!
# Verification Check: Duality Between Injectivity and Dual Surjectivity
Imports `QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.DualityInjectivityDualSurjectivity`
and verifies the exported theorem signatures and axioms.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks

open QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.injective_iff_dualMap_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injective_iff_dualMap_surjective

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.injective_iff_dualMap_surjective_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injective_iff_dualMap_surjective_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks
