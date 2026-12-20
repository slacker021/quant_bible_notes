import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.ChebyshevsDifferentialBinomial

/-!
# Verification Checks for `ChebyshevsDifferentialBinomial`

Contains:
- `#guard_msgs in #print axioms` on the main theorems (Cases 1–3)
- Sensitivity counterexample at `q = 0` (`(p + 1) / 0 = 0` in `ℝ`, degenerate integrand `x^p * (a + b)^r`)
- `fail_if_success` smoke test verifying Case 2 rejects `s = 0`
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.ChebyshevsDifferentialBinomialCheck

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.ChebyshevsDifferentialBinomial

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.ChebyshevsDifferentialBinomial.case1_rationalization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms case1_rationalization

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.ChebyshevsDifferentialBinomial.case2_rationalization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms case2_rationalization

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.ChebyshevsDifferentialBinomial.case3_rationalization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms case3_rationalization

/-- Sensitivity counterexample: at `q = 0`, `diffBinomial a b p 0 r x` collapses to
`x^p * (a + b)^r` (independent of `x` in the binomial factor), and `(p + 1) / 0 = 0`
in `ℝ` regardless of `p`. -/
theorem sensitivity_q_zero_degenerates (a b p r x : ℝ) :
    diffBinomial a b p 0 r x = x ^ p * (a + b) ^ r ∧ (p + 1) / (0 : ℝ) = 0 := by
  simp [diffBinomial]

/-- Smoke test: `case2_rationalization` rejects `s = 0` because `0 < 0` is unprovable. -/
example : True := by
  fail_if_success
    have := case2_rationalization (a := 1) (b := 1) (p := 1) (q := 2) (z := 3) (t := 2)
      (k := 1) (u := 1) (s := 0) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.ChebyshevsDifferentialBinomialCheck
