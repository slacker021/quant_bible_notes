import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.NaturalIsoSubspaceQuotientDuals

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 6 - Duality
# Target: Audit & Checks for Natural Isomorphisms for Subspace and Quotient Duals
# Related Proof File:
  `QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.NaturalIsoSubspaceQuotientDuals`
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks

/--
Smoke test ensuring automated solvers cannot derive a contradiction from the premises of
`induced_subtype_dualMap_bijective`.
-/
example (F : Type*) [Field F] (V : Type*) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (U : Submodule F V) :
    Function.Bijective (inducedSubtypeDualMap U) := by
  fail_if_success
    have : ¬ Function.Bijective (inducedSubtypeDualMap U) := by aesop
  exact induced_subtype_dualMap_bijective U

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.ker_subtype_dualMap_eq_dualAnnihilator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ker_subtype_dualMap_eq_dualAnnihilator

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.range_subtype_dualMap_eq_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms range_subtype_dualMap_eq_top

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.induced_subtype_dualMap_bijective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms induced_subtype_dualMap_bijective

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.ker_mkQ_dualMap_eq_bot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ker_mkQ_dualMap_eq_bot

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.range_mkQ_dualMap_eq_dualAnnihilator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms range_mkQ_dualMap_eq_dualAnnihilator

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.restricted_mkQ_dualMap_bijective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms restricted_mkQ_dualMap_bijective

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.natural_iso_subspace_quotient_duals_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms natural_iso_subspace_quotient_duals_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks
