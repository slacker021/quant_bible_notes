import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.TensorProductInnerProduct

/-!
# Verification Companion: TensorProductInnerProduct
# Target Module: QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.TensorProductInnerProduct
-/

section TensorProductInnerProductCheck

open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4

#check @tensorProductInnerCoreOfBasis
#check @tensorProductInnerCoreOfBasis_tmul
#check @tensorProductInnerCore_unique
#check @exists_and_unique_tensorProduct_innerProduct
#check @tensorProduct_innerProduct_witness

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.tensorProductInnerCoreOfBasis_tmul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tensorProductInnerCoreOfBasis_tmul

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.tensorProductInnerCore_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tensorProductInnerCore_unique

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.exists_and_unique_tensorProduct_innerProduct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_and_unique_tensorProduct_innerProduct

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.tensorProduct_innerProduct_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tensorProduct_innerProduct_witness

end TensorProductInnerProductCheck
