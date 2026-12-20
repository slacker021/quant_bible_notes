import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.CauchyHadamardDerivativeInvariance

/-!
# Audit Check — Cauchy-Hadamard Derivative Invariance
-/

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.CauchyHadamardDerivativeInvariance

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.CauchyHadamardDerivativeInvariance.tendsto_nat_rpow_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_nat_rpow_inv

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.CauchyHadamardDerivativeInvariance.limsup_mul_of_tendsto_ennreal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms limsup_mul_of_tendsto_ennreal

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.CauchyHadamardDerivativeInvariance.cauchy_hadamard_limsup_invariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_hadamard_limsup_invariance

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.CauchyHadamardDerivativeInvariance.cauchy_hadamard_deriv_invariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_hadamard_deriv_invariance

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.CauchyHadamardDerivativeInvariance.cauchy_hadamard_iter_deriv_invariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_hadamard_iter_deriv_invariance

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.CauchyHadamardDerivativeInvariance.const_two_breaks_invariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms const_two_breaks_invariance

-- Smoke test: limsup invariance fails if the multiplier does not tend to 1
example : ¬ (∀ (a b : ℕ → ENNReal),
    Filter.limsup (fun n => a n * b n) Filter.atTop = Filter.limsup a Filter.atTop) := by
  intro h
  exact const_two_breaks_invariance (h (fun _ => 1) (fun _ => 2))

example : True := by
  fail_if_success
    exact const_two_breaks_invariance (by
      exact limsup_mul_of_tendsto_ennreal (a := fun _ => 1) (b := fun _ => 2) (B := 1)
        one_ne_zero ENNReal.one_ne_top tendsto_const_nhds)
  trivial
