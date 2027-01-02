import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.TensorProductOfLinearOperators

/-!
# Verification Companion: TensorProductOfLinearOperators
# Target Module: QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.TensorProductOfLinearOperators
-/

section TensorProductOfLinearOperatorsCheck

open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4

#check @tensorProduct_map_exists_unique
#check @tensorProduct_map_comp
#check @tensorProduct_map_id
#check @tmul_ne_zero_of_ne_zero
#check @tensorProduct_map_bijective_of_bijective
#check @tensorProduct_map_bijective_iff
#check @tensorProduct_map_adjoint_inner
#check @tensorProduct_of_linear_operators_witness

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.tensorProduct_map_exists_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tensorProduct_map_exists_unique

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.tensorProduct_map_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tensorProduct_map_comp

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.tensorProduct_map_bijective_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tensorProduct_map_bijective_iff

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.tensorProduct_map_adjoint_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tensorProduct_map_adjoint_inner

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.tensorProduct_of_linear_operators_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tensorProduct_of_linear_operators_witness

end TensorProductOfLinearOperatorsCheck
