import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.RangeAndRankDualMap

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.RangeAndRankDualMap
# Markdown Proof: [[Proof of Range and Rank of the Dual Map]]
# Purpose: Axiom audit and non-degenerate witness smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks

open QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.range_dualMap_le_dualAnnihilator_ker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms range_dualMap_le_dualAnnihilator_ker

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.finrank_range_dualMap_eq_finrank_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms finrank_range_dualMap_eq_finrank_range

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.range_dualMap_eq_dualAnnihilator_ker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms range_dualMap_eq_dualAnnihilator_ker

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.range_and_rank_dualMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms range_and_rank_dualMap

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.range_and_rank_dualMap_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms range_and_rank_dualMap_zero

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.range_and_rank_dualMap_witness_fin3_fin2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms range_and_rank_dualMap_witness_fin3_fin2

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks
