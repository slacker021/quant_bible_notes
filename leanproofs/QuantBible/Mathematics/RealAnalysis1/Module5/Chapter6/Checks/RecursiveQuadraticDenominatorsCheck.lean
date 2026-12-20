import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.RecursiveQuadraticDenominators

/-!
# Verification Checks for `RecursiveQuadraticDenominators`

Contains:
- `#guard_msgs in #print axioms` on the main theorems
- Sensitivity counterexample showing the `n ≥ 1` guard is necessary (`n = 0` fails)
- `fail_if_success` smoke test verifying `n = 0` does not satisfy `1 ≤ 0`
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.RecursiveQuadraticDenominatorsCheck

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.RecursiveQuadraticDenominators

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.RecursiveQuadraticDenominators.hasDerivAt_arctan_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_arctan_base

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.RecursiveQuadraticDenominators.hasDerivAt_recurrenceStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_recurrenceStep

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.RecursiveQuadraticDenominators.hasDerivAt_genRecurrenceStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_genRecurrenceStep

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.RecursiveQuadraticDenominators.hasDerivAt_I2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_I2

/-- Sensitivity counterexample: at `n = 0`, `recurrenceStep 0 (fun x => x)` is identically `0`
(due to division by `2 * 0 = 0` in `ℝ`), whose derivative at `0` is `0 ≠ 1 = integrand 1 0`. -/
theorem sensitivity_n_zero_fails :
    ¬ HasDerivAt (recurrenceStep 0 id) (integrand 1 0) 0 := by
  intro h
  have h_zero : recurrenceStep 0 id = fun _ => (0 : ℝ) := by
    ext x
    simp [recurrenceStep]
  rw [h_zero] at h
  have h_eq : (0 : ℝ) = integrand 1 0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique h
  simp [integrand] at h_eq

/-- Smoke test: `hasDerivAt_recurrenceStep` rejects `n = 0` because `1 ≤ 0` is unprovable. -/
example : True := by
  fail_if_success
    have := hasDerivAt_recurrenceStep (n := 0) (by decide) (hasDerivAt_id (0 : ℝ))
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.RecursiveQuadraticDenominatorsCheck
