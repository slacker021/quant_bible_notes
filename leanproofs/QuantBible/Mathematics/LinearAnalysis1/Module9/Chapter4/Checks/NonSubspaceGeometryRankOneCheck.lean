import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.NonSubspaceGeometryRankOne

/-!
# Verification Companion: NonSubspaceGeometryRankOne
# Target Module: QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.NonSubspaceGeometryRankOne
-/

section NonSubspaceGeometryRankOneCheck

open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4

#check @elemTensorSet
#check @exists_dual_pair_of_linearIndependent_two
#check @sum_elemTensor_not_mem_elemTensorSet
#check @elemTensorSet_not_subspace
#check @tensorToMatrix
#check @tensorToMatrix_elemTensor
#check @tensorToMatrix_image_elemTensorSet
#check @nonSubspaceGeometryRankOne_witness

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.elemTensorSet_not_subspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms elemTensorSet_not_subspace

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.tensorToMatrix_image_elemTensorSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tensorToMatrix_image_elemTensorSet

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.nonSubspaceGeometryRankOne_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonSubspaceGeometryRankOne_witness

end NonSubspaceGeometryRankOneCheck
