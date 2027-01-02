import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.MultiFoldTensorProducts

/-!
# Verification Companion: MultiFoldTensorProducts
# Target Module: QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.MultiFoldTensorProducts
-/

section MultiFoldTensorProductsCheck

open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4

#check @multilinearEquivArray
#check @finrank_multilinearMap
#check @finrank_multiFoldTensor
#check @linearIndependent_pureTensor_basis
#check @multiFoldTensorBasis
#check @universal_property_existsUnique_linearMap
#check @universal_property_existsUnique_multilinearMap
#check @multiFoldTensor_witness

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.finrank_multilinearMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms finrank_multilinearMap

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.finrank_multiFoldTensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms finrank_multiFoldTensor

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.multiFoldTensorBasis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms multiFoldTensorBasis

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.universal_property_existsUnique_linearMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms universal_property_existsUnique_linearMap

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.universal_property_existsUnique_multilinearMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms universal_property_existsUnique_multilinearMap

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.multiFoldTensor_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms multiFoldTensor_witness

end MultiFoldTensorProductsCheck
