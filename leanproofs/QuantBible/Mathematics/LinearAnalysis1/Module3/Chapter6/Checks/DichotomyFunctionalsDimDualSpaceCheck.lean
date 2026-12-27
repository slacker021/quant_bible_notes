import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.DichotomyFunctionalsDimDualSpace

/-!
# Check File for DichotomyFunctionalsDimDualSpace
# Verifies exported theorem types and axiom dependencies.
-/

open QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

#check @linear_functional_dichotomy
#check @finrank_dual_eq_finrank
#check @dichotomy_and_dim_dual_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.linear_functional_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_functional_dichotomy

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.finrank_dual_eq_finrank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finrank_dual_eq_finrank

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dichotomy_and_dim_dual_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dichotomy_and_dim_dual_witness
