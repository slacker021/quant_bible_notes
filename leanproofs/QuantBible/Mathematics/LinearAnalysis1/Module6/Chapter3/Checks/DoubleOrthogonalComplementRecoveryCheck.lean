import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.DoubleOrthogonalComplementRecovery

/-!
# Audit Check: Double Orthogonal Complement Recovery

Verifies that all theorems in `DoubleOrthogonalComplementRecovery` depend only on
standard Lean axioms.
-/

open QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.DoubleOrthogonalComplementRecovery

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.DoubleOrthogonalComplementRecovery.double_orthogonal_complement_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms double_orthogonal_complement_recovery

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.DoubleOrthogonalComplementRecovery.doubleOrthogonal_bot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms doubleOrthogonal_bot

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.DoubleOrthogonalComplementRecovery.le_doubleOrthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms le_doubleOrthogonal

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.DoubleOrthogonalComplementRecovery.doubleOrthogonal_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms doubleOrthogonal_le

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.DoubleOrthogonalComplementRecovery.non_vacuity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms non_vacuity_witness
