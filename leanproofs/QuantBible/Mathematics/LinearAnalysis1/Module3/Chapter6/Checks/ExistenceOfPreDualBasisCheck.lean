import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.ExistenceOfPreDualBasis

/-!
# Check File: ExistenceOfPreDualBasis
Verifies types and axioms for `ExistenceOfPreDualBasis`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks

#check @existence_of_pre_dual_basis
#check @existence_of_pre_dual_basis_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.existence_of_pre_dual_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existence_of_pre_dual_basis

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.existence_of_pre_dual_basis_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existence_of_pre_dual_basis_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks
