import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.TermByTermDiffPowerSeries

/-!
# Audit Check — Term-by-Term Differentiation of Power Series
-/

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.TermByTermDiffPowerSeries

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.TermByTermDiffPowerSeries.term_by_term_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms term_by_term_hasDerivAt

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.TermByTermDiffPowerSeries.term_by_term_deriv_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms term_by_term_deriv_eq

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.TermByTermDiffPowerSeries.kernel_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernel_norm_le

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.TermByTermDiffPowerSeries.diff_quotient_sub_deriv_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diff_quotient_sub_deriv_norm_le

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.TermByTermDiffPowerSeries.boundary_deriv_series_not_summable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundary_deriv_series_not_summable

-- Smoke test: at the boundary w = 1 for c n = 1, the formal derivative series is not summable
example : ¬ (∀ (c : ℕ → ℂ) (z₀ w : ℂ),
    Summable (fun n : ℕ => (n : ℂ) * c n * (w - z₀) ^ (n - 1))) := by
  intro h
  exact boundary_deriv_series_not_summable (h (fun _ => 1) 0 1)

example : True := by
  fail_if_success
    exact boundary_deriv_series_not_summable
      (summable_const (1 : ℂ))
  trivial
