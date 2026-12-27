import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.NullSpaceNullityDualMap

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.NullSpaceNullityDualMap
# Markdown Proof: [[Proof of Null Space and Nullity of the Dual Map]]
# Purpose: Axiom audit and non-degenerate witness smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks

open QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.ker_dualMap_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ker_dualMap_zero

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.ker_dualMap_eq_dualAnnihilator_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ker_dualMap_eq_dualAnnihilator_range

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.finrank_ker_dualMap_add_finrank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms finrank_ker_dualMap_add_finrank

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.finrank_ker_dualMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms finrank_ker_dualMap

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.null_space_nullity_dual_map_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms null_space_nullity_dual_map_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks
