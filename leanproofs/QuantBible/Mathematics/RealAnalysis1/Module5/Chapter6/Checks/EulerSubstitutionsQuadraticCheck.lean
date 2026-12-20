import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.EulerSubstitutionsQuadratic

/-!
# Checks for EulerSubstitutionsQuadratic

* `#guard_msgs in #print axioms` for the main theorems.
* Sensitivity counterexample: degenerate denominator `a - t² = 0` at `a = 1, t = 1`
  and degenerate discriminant `Δ = b² - 4ac = 0` (`a = -1, b = 0, c = 0`, no positive radicand).
* `fail_if_success` smoke test confirming `a - t² ≠ 0` fails when `a = 1, t = 1`.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.EulerSubstitutionsQuadraticCheck

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.EulerSubstitutionsQuadratic

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.EulerSubstitutionsQuadratic.euler1_rationalizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms euler1_rationalizes

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.EulerSubstitutionsQuadratic.euler1_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms euler1_hasDerivAt

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.EulerSubstitutionsQuadratic.euler2_rationalizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms euler2_rationalizes

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.EulerSubstitutionsQuadratic.euler2_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms euler2_hasDerivAt

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.EulerSubstitutionsQuadratic.euler3_rationalizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms euler3_rationalizes

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.EulerSubstitutionsQuadratic.euler3_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms euler3_hasDerivAt

/-- Sensitivity counterexample: when `a = 1` and `t = 1`, the denominator `a - t²` vanishes. -/
theorem counterexample_zero_denominator : (1 : ℝ) - (1 : ℝ) ^ 2 = 0 := by
  norm_num

/-- Sensitivity counterexample: for the degenerate quadratic `a = -1, b = 0, c = 0` (`Δ = 0`),
the radicand is never strictly positive. -/
theorem counterexample_degenerate_discriminant :
    (0 : ℝ) ^ 2 - 4 * (-1) * 0 = 0 ∧ ∀ x : ℝ, ¬ (0 < quadratic (-1) 0 0 x) := by
  refine ⟨by norm_num, ?_⟩
  intro x hx
  unfold quadratic at hx
  nlinarith [sq_nonneg x]

/-- Smoke test: the nonzero-denominator hypothesis cannot be discharged at `a = 1, t = 1`. -/
example : True := by
  fail_if_success
    have : (1 : ℝ) - (1 : ℝ) ^ 2 ≠ 0 := by norm_num
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.EulerSubstitutionsQuadraticCheck
