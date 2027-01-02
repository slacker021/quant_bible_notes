import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.DualTensorProductLinearMapsIso

/-!
# Axiom Checks for DualTensorProductLinearMapsIso

Verifies that the main theorems in `DualTensorProductLinearMapsIso` depend only on the standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open QuantBible.LinearAnalysis1.Module9.Chapter4

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter4.phiMap_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms phiMap_unique

/--
info: 'QuantBible.LinearAnalysis1.Module9.Chapter4.finrank_range_phiMap_tmul_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finrank_range_phiMap_tmul_le_one

/--
info: 'QuantBible.LinearAnalysis1.Module9.Chapter4.phiMap_bijective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phiMap_bijective

/--
info: 'QuantBible.LinearAnalysis1.Module9.Chapter4.witness_finrank_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_finrank_range

/--
info: 'QuantBible.LinearAnalysis1.Module9.Chapter4.witness_finrank_eq_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_finrank_eq_four
