import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.ElementaryScalingAndEigenbasis

/-!
# Axiom checks for ElementaryScalingAndEigenbasis
-/

set_option autoImplicit false
set_option linter.style.whitespace false

namespace QuantBible.LinearAnalysis1.Module9.Chapter3.Checks

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.isOperatorDet_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isOperatorDet_unique

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.pullbackForm_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pullbackForm_id

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.isOperatorDet_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isOperatorDet_id

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.pullbackForm_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pullbackForm_smul

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.isOperatorDet_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isOperatorDet_smul

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.isOperatorDet_smul_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isOperatorDet_smul_id

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.det_eq_prod_eigenvalues_of_isOperatorDet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms det_eq_prod_eigenvalues_of_isOperatorDet

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.det_id_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_id_eq_one

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.det_smul_eq_pow_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms det_smul_eq_pow_mul

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.det_smul_id_eq_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms det_smul_id_eq_pow

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.det_eq_prod_eigenvalues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms det_eq_prod_eigenvalues

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.nonVacuityWitness_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonVacuityWitness_id

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.nonVacuityWitness_five_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonVacuityWitness_five_id

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.nonVacuityWitness_T' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonVacuityWitness_T

/-- info: 'QuantBible.LinearAnalysis1.Module9.Chapter3.nonVacuityWitness_five_T' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonVacuityWitness_five_T

end QuantBible.LinearAnalysis1.Module9.Chapter3.Checks
