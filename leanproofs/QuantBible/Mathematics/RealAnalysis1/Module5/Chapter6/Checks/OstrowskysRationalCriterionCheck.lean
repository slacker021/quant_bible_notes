import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.OstrowskysRationalCriterion

/-!
# Checks for OstrowskysRationalCriterion

* `#guard_msgs in #print axioms` for the main theorems.
* Sensitivity counterexample: the simple pole `1 / x` has residue coefficient `1 ≠ 0`
  at exponent `-1`, so it cannot arise from differentiating any Laurent term.
* `fail_if_success` smoke test confirming `ℓ = 1` cannot satisfy `2 ≤ ℓ`.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.OstrowskysRationalCriterionCheck

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.OstrowskysRationalCriterion

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.OstrowskysRationalCriterion.hasDerivAt_poleTermPrimitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_poleTermPrimitive

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.OstrowskysRationalCriterion.hasDerivAt_sum_poleTermPrimitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_sum_poleTermPrimitive

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.OstrowskysRationalCriterion.laurentTermDeriv_coeff_neg_one_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms laurentTermDeriv_coeff_neg_one_eq_zero

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.OstrowskysRationalCriterion.ostrowsky_rational_criterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ostrowsky_rational_criterion

/-- Sensitivity counterexample: the simple pole `1 / x = 1 * x^(-1)` has residue `1 ≠ 0`,
so it cannot equal `LaurentTermDeriv c n` for any `(c, n)`. -/
theorem counterexample_simple_pole_not_deriv (c : ℝ) (n : ℤ) :
    LaurentTermDeriv c n ≠ ((1 : ℝ), (-1 : ℤ)) := by
  intro h
  have hexp : (LaurentTermDeriv c n).2 = -1 := by rw [h]
  have hzero : (LaurentTermDeriv c n).1 = 0 :=
    laurentTermDeriv_coeff_neg_one_eq_zero c n hexp
  rw [h] at hzero
  norm_num at hzero

/-- Smoke test: a simple pole (`ℓ = 1`) cannot satisfy the higher-order hypothesis `2 ≤ ℓ`. -/
example : True := by
  fail_if_success
    have : (2 : ℕ) ≤ 1 := by decide
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.OstrowskysRationalCriterionCheck
