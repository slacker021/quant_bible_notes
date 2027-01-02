import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.MultiFoldTensorInnerProduct

/-!
# Verification Companion: MultiFoldTensorInnerProduct
# Target Module: QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.MultiFoldTensorInnerProduct
-/

section MultiFoldTensorInnerProductCheck

open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4

#check @multiFoldTensorInnerCoreOfBasis
#check @multiFoldTensorBasis_repr_pureTensor
#check @multiFoldTensorInnerCoreOfBasis_pureTensor
#check @multiFoldTensorInnerCore_unique
#check @exists_and_unique_multiFoldTensor_innerProduct
#check @multiFoldTensor_norm_sq_pureTensor
#check @multiFoldTensor_norm_pureTensor
#check @multiFoldTensor_orthonormalBasis_inner
#check @multiFoldTensor_innerProduct_witness

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.multiFoldTensorBasis_repr_pureTensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms multiFoldTensorBasis_repr_pureTensor

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.multiFoldTensorInnerCoreOfBasis_pureTensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms multiFoldTensorInnerCoreOfBasis_pureTensor

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.multiFoldTensorInnerCore_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms multiFoldTensorInnerCore_unique

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.exists_and_unique_multiFoldTensor_innerProduct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_and_unique_multiFoldTensor_innerProduct

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.multiFoldTensor_norm_sq_pureTensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms multiFoldTensor_norm_sq_pureTensor

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.multiFoldTensor_norm_pureTensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms multiFoldTensor_norm_pureTensor

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.multiFoldTensor_orthonormalBasis_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms multiFoldTensor_orthonormalBasis_inner

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.multiFoldTensor_innerProduct_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms multiFoldTensor_innerProduct_witness

end MultiFoldTensorInnerProductCheck
