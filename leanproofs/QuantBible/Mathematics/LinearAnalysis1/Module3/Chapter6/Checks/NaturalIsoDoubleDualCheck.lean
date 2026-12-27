import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.NaturalIsoDoubleDual

/-!
# Check File for NaturalIsoDoubleDual
# Verifies exported theorem types and axiom dependencies.
-/

open QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

#check @eval_double_dual_linear
#check @eval_double_dual_naturality
#check @eval_double_dual_is_iso
#check @natural_iso_double_dual_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.eval_double_dual_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eval_double_dual_linear

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.eval_double_dual_naturality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eval_double_dual_naturality

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.eval_double_dual_is_iso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eval_double_dual_is_iso

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.natural_iso_double_dual_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms natural_iso_double_dual_witness
