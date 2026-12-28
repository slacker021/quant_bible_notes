import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.RieszViaOrthogonalComplements

/-!
# Audit Check for Riesz Representation Theorem via Orthogonal Complements

Verifies that all main theorems depend only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

open QuantBible.LinearAnalysis1.Module6.Chapter3.RieszViaOrthogonalComplements

/-- info: 'QuantBible.LinearAnalysis1.Module6.Chapter3.RieszViaOrthogonalComplements.Phi_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Phi_add

/-- info: 'QuantBible.LinearAnalysis1.Module6.Chapter3.RieszViaOrthogonalComplements.Phi_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Phi_smul

/-- info: 'QuantBible.LinearAnalysis1.Module6.Chapter3.RieszViaOrthogonalComplements.Phi_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Phi_injective

/-- info: 'QuantBible.LinearAnalysis1.Module6.Chapter3.RieszViaOrthogonalComplements.Phi_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Phi_surjective

/-- info: 'QuantBible.LinearAnalysis1.Module6.Chapter3.RieszViaOrthogonalComplements.Phi_bijective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Phi_bijective

/-- info: 'QuantBible.LinearAnalysis1.Module6.Chapter3.RieszViaOrthogonalComplements.PhiRealEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms PhiRealEquiv

/-- info: 'QuantBible.LinearAnalysis1.Module6.Chapter3.RieszViaOrthogonalComplements.orthonormal_dual_basis_correspondence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms orthonormal_dual_basis_correspondence

/-- info: 'QuantBible.LinearAnalysis1.Module6.Chapter3.RieszViaOrthogonalComplements.witness_R2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms witness_R2
