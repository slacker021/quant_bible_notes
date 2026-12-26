import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.PartialSumInvariance

/-!
# Axiom Audit for `PartialSumInvariance`

Verifies that all main theorems and witness lemmas depend only on standard Lean axioms.
-/

open QuantBible.LinearAnalysis1.Module2.Chapter1.PartialSumInvariance

/-- info: 'QuantBible.LinearAnalysis1.Module2.Chapter1.PartialSumInvariance.span_partialSum_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms span_partialSum_eq

/-- info: 'QuantBible.LinearAnalysis1.Module2.Chapter1.PartialSumInvariance.linearIndependent_partialSum_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms linearIndependent_partialSum_iff

/-- info: 'QuantBible.LinearAnalysis1.Module2.Chapter1.PartialSumInvariance.witness_partialSum_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms witness_partialSum_zero

/-- info: 'QuantBible.LinearAnalysis1.Module2.Chapter1.PartialSumInvariance.witness_partialSum_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms witness_partialSum_one
