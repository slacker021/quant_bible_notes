import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.BilinearityAndZeroVanishing

/-!
# Verification Companion: BilinearityAndZeroVanishing
# Target Module: QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.BilinearityAndZeroVanishing
-/

section BilinearityAndZeroVanishingCheck

open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4

#check @elemTensor
#check @elemTensor_apply
#check @elemTensor_add_left
#check @elemTensor_add_right
#check @elemTensor_smul_left
#check @elemTensor_smul_right
#check @exists_dual_eq_one_of_ne_zero
#check @elemTensor_eq_zero_iff
#check @eq_zero_of_sum_elemTensor_eq_zero
#check @elemTensor_witness

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.elemTensor_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms elemTensor_eq_zero_iff

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.eq_zero_of_sum_elemTensor_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eq_zero_of_sum_elemTensor_eq_zero

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.elemTensor_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms elemTensor_witness

end BilinearityAndZeroVanishingCheck
