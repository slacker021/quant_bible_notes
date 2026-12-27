import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.AnnihilatorDimIntersectionsHyperplanes

/-!
# Verification Check: Annihilator and Dimension of Finite Intersections of Hyperplanes
Imports the `AnnihilatorDimIntersectionsHyperplanes` module
and verifies the exported theorem signatures and axioms.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks

open QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.annihilator_iInf_ker_eq_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms annihilator_iInf_ker_eq_span

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.finrank_iInf_ker_eq_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finrank_iInf_ker_eq_sub

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.annihilator_dim_intersections_hyperplanes_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms annihilator_dim_intersections_hyperplanes_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks
