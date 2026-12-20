import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.IdentityTheoremPowerSeries

/-!
# Audit Check — Identity Theorem for Analytic Power Series Expansions
-/

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.IdentityTheoremPowerSeries

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.IdentityTheoremPowerSeries.identity_theorem_power_series' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms identity_theorem_power_series

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.IdentityTheoremPowerSeries.prop1_eventuallyEq_zero_of_frequently' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prop1_eventuallyEq_zero_of_frequently

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.IdentityTheoremPowerSeries.prop1_coeff_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prop1_coeff_eq_zero

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.IdentityTheoremPowerSeries.prop2_identity_coeffs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prop2_identity_coeffs

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.IdentityTheoremPowerSeries.nonvacuity_witness_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonvacuity_witness_zero

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.IdentityTheoremPowerSeries.sensitivity_center_only_insufficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sensitivity_center_only_insufficient

-- Smoke test: agreeing only at the center z₀ = 0 cannot force equal coefficients
example : ¬ (∀ (a b : ℕ → ℂ) (z₀ : ℂ),
    powerSeriesSum a z₀ z₀ = powerSeriesSum b z₀ z₀ → ∀ n : ℕ, a n = b n) := by
  intro h
  exact sensitivity_center_only_insufficient.2
    (h (fun _ => 0) (fun n => if n = 1 then 1 else 0) 0
      sensitivity_center_only_insufficient.1 1)

example : True := by
  fail_if_success
    exact sensitivity_center_only_insufficient.2
      (by rfl : (fun _ : ℕ => (0 : ℂ)) 1 = (fun n : ℕ => if n = 1 then (1 : ℂ) else 0) 1)
  trivial
