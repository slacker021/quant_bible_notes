import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.VolumeScalingLaw

/-!
# Verification Companion: VolumeScalingLaw
# Target Module: QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.VolumeScalingLaw
-/

section VolumeScalingLawCheck

open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

#check @volume_image_linearMap_eq_abs_det_mul
#check @volume_scaling_law_witness

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.volume_image_linearMap_eq_abs_det_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms volume_image_linearMap_eq_abs_det_mul

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.volume_scaling_law_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms volume_scaling_law_witness

end VolumeScalingLawCheck
