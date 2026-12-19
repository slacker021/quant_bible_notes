import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.SeriesRearrangementProposition

/-!
# Adversarial Audit Checks for `SeriesRearrangementProposition`
- Sensitivity counterexample: any conditionally convergent series fails `RearrAbsolutelyConvergent`
  and its positive and negative parts diverge (cannot satisfy the hypothesis of
  `series_rearrangement_abs`).
- `fail_if_success` smoke test on a false claim.
- `#guard_msgs` axiom check.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

/-- Sensitivity check: if `x` is conditionally convergent, its positive part cannot converge. -/
example {x : ℕ → ℝ} (hx : ConditionallyConvergent x) :
    ¬ RearrSeriesConverges (posPart x) :=
  (conditionally_convergent_pos_neg_diverge hx).1

/-- Sensitivity check: if `x` is conditionally convergent, its negative part cannot converge. -/
example {x : ℕ → ℝ} (hx : ConditionallyConvergent x) :
    ¬ RearrSeriesConverges (negPart x) :=
  (conditionally_convergent_pos_neg_diverge hx).2

/-- Smoke test: a conditionally convergent series cannot satisfy `RearrAbsolutelyConvergent`. -/
example {x : ℕ → ℝ} (hx : ConditionallyConvergent x) : True := by
  fail_if_success
    have : RearrAbsolutelyConvergent x := hx.1
  trivial

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.conditionally_convergent_infinite_pos_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms conditionally_convergent_infinite_pos_neg

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
