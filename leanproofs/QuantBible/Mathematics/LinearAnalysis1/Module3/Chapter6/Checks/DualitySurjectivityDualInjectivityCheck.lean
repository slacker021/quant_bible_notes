import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.DualitySurjectivityDualInjectivity

/-!
# Verification Check: Duality Between Surjectivity and Dual Injectivity
Imports `QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.DualitySurjectivityDualInjectivity`
and verifies the exported theorem signatures and axioms.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks

open QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.surjective_iff_dualMap_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms surjective_iff_dualMap_injective

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.surjective_and_dualMap_injective_of_finrank_codomain_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms surjective_and_dualMap_injective_of_finrank_codomain_eq_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.not_surjective_and_not_dualMap_injective_of_finrank_domain_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_surjective_and_not_dualMap_injective_of_finrank_domain_eq_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.surjective_iff_dualMap_injective_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms surjective_iff_dualMap_injective_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks
