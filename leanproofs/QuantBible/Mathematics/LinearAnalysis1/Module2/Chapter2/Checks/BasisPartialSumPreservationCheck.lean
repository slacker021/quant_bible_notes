import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.BasisPartialSumPreservation

/-!
# Axiom Audit for `BasisPartialSumPreservation`

Verifies that all public theorems and witness lemmas depend only on standard Lean axioms.
-/

open QuantBible.LinearAnalysis1.Module2.Chapter2.BasisPartialSumPreservation

/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter2.BasisPartialSumPreservation.basis_partialSum_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms basis_partialSum_iff

/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter2.BasisPartialSumPreservation.basis_partialSum_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms basis_partialSum_witness
