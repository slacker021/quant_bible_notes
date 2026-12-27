import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.DimensionOfAnnihilator

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.DimensionOfAnnihilator
# Markdown Proof: [[Proof of Dimension of the Annihilator]]
# Purpose: Axiom audit and non-degenerate witness smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks

open QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.finrank_add_finrank_dualAnnihilator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms finrank_add_finrank_dualAnnihilator

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.finrank_dualAnnihilator_eq_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms finrank_dualAnnihilator_eq_sub

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.finrank_dualAnnihilator_bot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms finrank_dualAnnihilator_bot

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.finrank_dualAnnihilator_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms finrank_dualAnnihilator_top

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dimension_of_annihilator_witness_fin3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dimension_of_annihilator_witness_fin3

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks
