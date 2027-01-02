import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.OrthonormalBasisTensorProduct

/-!
# Verification Companion: OrthonormalBasisTensorProduct
# Target Module: QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.OrthonormalBasisTensorProduct
-/

section OrthonormalBasisTensorProductCheck

open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4

#check @tensorProduct_orthonormal_inner
#check @orthonormalBasis_tensorProduct
#check @orthonormalBasis_tensorProduct_witness

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.tensorProduct_orthonormal_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tensorProduct_orthonormal_inner

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.orthonormalBasis_tensorProduct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms orthonormalBasis_tensorProduct

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.orthonormalBasis_tensorProduct_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms orthonormalBasis_tensorProduct_witness

end OrthonormalBasisTensorProductCheck
