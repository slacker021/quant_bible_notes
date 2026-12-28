import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.AlgebraicPropertiesOfPseudoinverse

/-!
# Audit Check: Algebraic Properties of the Pseudoinverse

Verifies that all theorems in `AlgebraicPropertiesOfPseudoinverse` depend only on
standard Lean axioms.
-/

open QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.AlgebraicPropertiesOfPseudoinverse

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.AlgebraicPropertiesOfPseudoinverse.pseudoinverse_of_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pseudoinverse_of_equiv

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.AlgebraicPropertiesOfPseudoinverse.comp_pseudoinverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms comp_pseudoinverse

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.AlgebraicPropertiesOfPseudoinverse.pseudoinverse_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pseudoinverse_comp

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.AlgebraicPropertiesOfPseudoinverse.orthProj_range_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms orthProj_range_comp

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.AlgebraicPropertiesOfPseudoinverse.comp_orthProj_ker_orth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms comp_orthProj_ker_orth

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.AlgebraicPropertiesOfPseudoinverse.ker_pseudoinverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ker_pseudoinverse

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.AlgebraicPropertiesOfPseudoinverse.range_pseudoinverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms range_pseudoinverse

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.AlgebraicPropertiesOfPseudoinverse.comp_pseudoinverse_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms comp_pseudoinverse_comp

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.AlgebraicPropertiesOfPseudoinverse.pseudoinverse_comp_pseudoinverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pseudoinverse_comp_pseudoinverse

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.AlgebraicPropertiesOfPseudoinverse.pseudoinverse_pseudoinverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pseudoinverse_pseudoinverse

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.AlgebraicPropertiesOfPseudoinverse.pseudoinverse_orthProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pseudoinverse_orthProj

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.AlgebraicPropertiesOfPseudoinverse.non_vacuity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms non_vacuity_witness
