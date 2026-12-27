import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.DualBasisIsABasis

/-!
# Check File: DualBasisIsABasis
Verifies types and axioms for `QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.DualBasisIsABasis`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks

#check @dual_basis_linear_independent
#check @dual_basis_is_a_basis
#check @dual_basis_is_a_basis_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_basis_linear_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_basis_linear_independent

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_basis_is_a_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_basis_is_a_basis

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_basis_is_a_basis_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_basis_is_a_basis_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks
