import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.InfiniteDimSequenceContinuous

/-!
# Axiom Verification for InfiniteDimSequenceContinuous

Verifies that the main theorems depend only on the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

open QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.InfiniteDimSequenceContinuous

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.InfiniteDimSequenceContinuous.not_finite_seqSpace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms not_finite_seqSpace

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.InfiniteDimSequenceContinuous.not_finite_continuousMap_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms not_finite_continuousMap_Icc
