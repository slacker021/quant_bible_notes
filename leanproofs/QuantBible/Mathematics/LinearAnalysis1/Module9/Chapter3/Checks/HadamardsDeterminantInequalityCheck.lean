import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.HadamardsDeterminantInequality

/-!
# Verification Companion: HadamardsDeterminantInequality
# Target Module:
  QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.HadamardsDeterminantInequality
-/

section HadamardsDeterminantInequalityCheck

open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

#check @hadamard_det_ineq
#check @hadamard_det_eq_iff
#check @hadamard_entrywise_bound
#check @hadamard_non_vacuity_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.hadamard_det_ineq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hadamard_det_ineq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.hadamard_det_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hadamard_det_eq_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.hadamard_entrywise_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hadamard_entrywise_bound

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.hadamard_non_vacuity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hadamard_non_vacuity_witness

end HadamardsDeterminantInequalityCheck
