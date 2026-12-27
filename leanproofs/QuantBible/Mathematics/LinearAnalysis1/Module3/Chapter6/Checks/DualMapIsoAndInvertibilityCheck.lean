import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.DualMapIsoAndInvertibility

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 6 - Duality
# Target: Audit & Checks for Dual-Map Isomorphism and Invertibility Correspondence
# Related Proof File:
  `QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.DualMapIsoAndInvertibility`
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks

/--
Smoke test ensuring automated solvers cannot derive a contradiction from the premises of
`dual_map_eq_zero_iff`.
-/
example (F : Type*) [Field F] (V W : Type*) [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] (T : V →ₗ[F] W) :
    T.dualMap = 0 ↔ T = 0 := by
  fail_if_success
    have : T.dualMap = 0 ∧ T ≠ 0 := by aesop
  exact dual_map_eq_zero_iff T

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_map_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_map_eq_zero_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_map_bijective_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_map_bijective_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_map_linear_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_map_linear_equiv

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_map_iso_invertibility_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_map_iso_invertibility_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks
