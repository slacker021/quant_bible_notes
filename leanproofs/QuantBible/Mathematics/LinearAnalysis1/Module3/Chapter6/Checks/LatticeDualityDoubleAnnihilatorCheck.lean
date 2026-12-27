import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.LatticeDualityDoubleAnnihilator

/-!
# Audit File: LatticeDualityDoubleAnnihilator
# Markdown Proof: [[Proof of Lattice Duality and Double-Annihilator Recovery]]
# Purpose: Axiom audit and non-degenerate witness smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks

open QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dualCoannihilator_dualAnnihilator_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dualCoannihilator_dualAnnihilator_eq

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dualAnnihilator_dualCoannihilator_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dualAnnihilator_dualCoannihilator_eq

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dualAnnihilator_anti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dualAnnihilator_anti

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dualAnnihilator_le_dualAnnihilator_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dualAnnihilator_le_dualAnnihilator_iff

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dualAnnihilator_eq_dualAnnihilator_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dualAnnihilator_eq_dualAnnihilator_iff

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dualAnnihilator_sup_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dualAnnihilator_sup_eq

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dualAnnihilator_inf_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dualAnnihilator_inf_eq

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.lattice_duality_witness_fin3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lattice_duality_witness_fin3

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks
