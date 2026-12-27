import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.SeparationByLinearFunctionals

/-!
# Check File for SeparationByLinearFunctionals
# Verifies exported theorem types and axiom dependencies.
-/

open QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

#check @exists_dual_apply_eq_one
#check @exists_nonzero_dual_vanishing_on_subspace
#check @ker_le_ker_iff_exists_smul
#check @separation_and_proportionality_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.exists_dual_apply_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_dual_apply_eq_one

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.exists_nonzero_dual_vanishing_on_subspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_nonzero_dual_vanishing_on_subspace

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.ker_le_ker_iff_exists_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ker_le_ker_iff_exists_smul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.separation_and_proportionality_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms separation_and_proportionality_witness
