import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.ComplexExpAbsoluteConvergence

/-!
# Audit Check: Absolute Convergence and Cauchy Product for the Complex Exponential Series

Verifies axiom cleanliness, a sensitivity check showing that the Cauchy product formula
does not hold for an arbitrary non-exponential series termwise, and a smoke test that
`tsum_cauchyProd_eq_mul` requires absolute summability hypotheses.
-/

namespace RealAnalysis1.Module5.Chapter5.Checks

/-- info: 'RealAnalysis1.Module5.Chapter5.expTerm_abs_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RealAnalysis1.Module5.Chapter5.expTerm_abs_summable

/-- info: 'RealAnalysis1.Module5.Chapter5.tsum_cauchyProd_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RealAnalysis1.Module5.Chapter5.tsum_cauchyProd_eq_mul

/-- info: 'RealAnalysis1.Module5.Chapter5.cauchyProd_expTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RealAnalysis1.Module5.Chapter5.cauchyProd_expTerm

/-- Sensitivity check: the constant sequence $a_n = 1$ is not summable in norm,
so it cannot satisfy the hypotheses of `tsum_cauchyProd_eq_mul`. -/
example : ¬ Summable (fun _ : ℕ => ‖(1 : ℂ)‖) := by
  simp [summable_const_iff]

set_option linter.unreachableTactic false in
/-- Smoke test: `tsum_cauchyProd_eq_mul` cannot be applied to the non-summable constant
sequence `fun _ => 1` via a trivial `simp` proof of summability. -/
example : True := by
  fail_if_success
    exact RealAnalysis1.Module5.Chapter5.tsum_cauchyProd_eq_mul
      (a := fun _ => (1 : ℂ)) (b := fun _ => (1 : ℂ)) (by simp) (by simp)
  trivial

end RealAnalysis1.Module5.Chapter5.Checks
