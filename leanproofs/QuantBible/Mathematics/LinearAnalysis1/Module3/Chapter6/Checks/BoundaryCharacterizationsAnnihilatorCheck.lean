import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.BoundaryCharacterizationsAnnihilator

/-!
# Verification Check: Boundary Characterizations of the Annihilator
Imports `QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.BoundaryCharacterizationsAnnihilator`
and verifies the exported theorem signatures and axioms.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks

open QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_annihilator_eq_bot_iff_eq_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_annihilator_eq_bot_iff_eq_top

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_annihilator_eq_top_iff_eq_bot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_annihilator_eq_top_iff_eq_bot

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.boundary_characterizations_annihilator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundary_characterizations_annihilator

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.boundary_characterizations_annihilator_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundary_characterizations_annihilator_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks
