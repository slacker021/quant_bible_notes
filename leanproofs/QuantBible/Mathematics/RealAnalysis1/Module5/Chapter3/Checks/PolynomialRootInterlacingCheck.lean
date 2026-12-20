/-
Copyright (c) 2026 Quant Bible. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.PolynomialRootInterlacing

/-!
# Axiom Audit for `PolynomialRootInterlacing`

Verifies that all main theorems and the sensitivity counterexample depend only on
the standard Lean axioms `[propext, Classical.choice, Quot.sound]`, and checks
that dropping the consecutive-root hypothesis fails to close Proposition 1.
-/

open QuantBible.RealAnalysis1.Module5.Chapter3.PolynomialRootInterlacing

/-- info: 'QuantBible.RealAnalysis1.Module5.Chapter3.PolynomialRootInterlacing.odd_sum_multiplicity_derivative_between_consecutive_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms odd_sum_multiplicity_derivative_between_consecutive_roots

/-- info: 'QuantBible.RealAnalysis1.Module5.Chapter3.PolynomialRootInterlacing.rootMultiplicity_derivative_eq_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rootMultiplicity_derivative_eq_sub_one

/-- info: 'QuantBible.RealAnalysis1.Module5.Chapter3.PolynomialRootInterlacing.distinct_real_roots_interlace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms distinct_real_roots_interlace

/-- info: 'QuantBible.RealAnalysis1.Module5.Chapter3.PolynomialRootInterlacing.sensitivity_nonconsecutive_even_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sensitivity_nonconsecutive_even_roots

-- Smoke test: sensitivity statement without consecutive-root hypothesis must fail to close
example : True := by
  fail_if_success
    have : ∀ (P : Polynomial ℝ) (x₁ x₂ : ℝ), x₁ < x₂ → P.IsRoot x₁ → P.IsRoot x₂ →
        Odd ((P.derivative.roots.filter (fun ξ => x₁ < ξ ∧ ξ < x₂)).card) := by
      intro P x₁ x₂ h₁₂ h₁ h₂
      exact odd_sum_multiplicity_derivative_between_consecutive_roots h₁₂ h₁ h₂
  trivial
