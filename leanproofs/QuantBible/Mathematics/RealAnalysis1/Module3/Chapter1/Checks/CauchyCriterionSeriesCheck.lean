import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.CauchyCriterionSeries

/-!
# Adversarial Audit Checks for `CauchyCriterionSeries`
- Sensitivity counterexample: the constant series `a n = 1` does not satisfy `CauchyConvergesTo a 0`,
  hence fails `SeriesConverges` and `IsCauchySeries`.
- `fail_if_success` smoke test on a false claim.
- `#guard_msgs` axiom check.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

/-- The constant series `a n = 1` diverges by the Divergence Test. -/
example : ¬ SeriesConverges (fun _ : ℕ => (1 : ℝ)) := by
  apply divergence_test
  intro h_zero
  obtain ⟨N, hN⟩ := h_zero 1 (by norm_num)
  have h := hN (N + 1) (Nat.lt_succ_self N)
  norm_num at h

/-- The constant series `a n = 1` fails the Cauchy criterion for series. -/
example : ¬ IsCauchySeries (fun _ : ℕ => (1 : ℝ)) := by
  intro h_cauchy
  have h_conv : SeriesConverges (fun _ : ℕ => (1 : ℝ)) :=
    (cauchy_criterion_series (fun _ : ℕ => (1 : ℝ))).mpr h_cauchy
  have h_zero : CauchyConvergesTo (fun _ : ℕ => (1 : ℝ)) 0 :=
    divergence_test_contrapositive _ h_conv
  obtain ⟨N, hN⟩ := h_zero 1 (by norm_num)
  have h := hN (N + 1) (Nat.lt_succ_self N)
  norm_num at h

/-- Smoke test: `SeriesConverges` does not hold for `fun _ => 1`. -/
example : True := by
  fail_if_success
    have : SeriesConverges (fun _ : ℕ => (1 : ℝ)) :=
      ⟨0, fun _ _ => ⟨0, fun _ _ => by simp [cauchyPartialSum]; assumption⟩⟩
  trivial

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.cauchy_criterion_series_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_criterion_series_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
