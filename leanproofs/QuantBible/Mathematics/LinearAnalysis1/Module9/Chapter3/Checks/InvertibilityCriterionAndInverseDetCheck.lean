import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.InvertibilityCriterionAndInverseDet

/-!
# Axiom checks for InvertibilityCriterionAndInverseDet
-/

set_option autoImplicit false
set_option linter.style.whitespace false

namespace QuantBible.LinearAnalysis1.Module9.Chapter3.Checks

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.det_mul_det_inv_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms det_mul_det_inv_eq_one

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.det_ne_zero_of_linearEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms det_ne_zero_of_linearEquiv

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.det_inv_eq_inv_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms det_inv_eq_inv_det

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.det_ne_zero_of_isUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms det_ne_zero_of_isUnit

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.injective_of_det_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms injective_of_det_ne_zero

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.bijective_iff_det_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bijective_iff_det_ne_zero

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.isUnit_iff_det_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isUnit_iff_det_ne_zero

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.matrix_isUnit_iff_det_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms matrix_isUnit_iff_det_ne_zero

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.matrix_det_inv_eq_inv_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms matrix_det_inv_eq_inv_det

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.nonVacuityWitness_det_T' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonVacuityWitness_det_T

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.nonVacuityWitness_det_T_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonVacuityWitness_det_T_ne_zero

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.nonVacuityWitness_det_T_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonVacuityWitness_det_T_inv

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.nonVacuityWitness_isUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonVacuityWitness_isUnit

end QuantBible.LinearAnalysis1.Module9.Chapter3.Checks
