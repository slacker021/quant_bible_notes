import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.DAlembertRatioTestComplex

/-!
# Audit Check: D'Alembert Ratio Test for Complex Series

Verifies axiom cleanliness, a sensitivity counterexample showing that the boundary case
$\ell = 1$ does not satisfy the hypothesis $\ell < 1$, and a smoke test that
`ratio_test_summable` cannot be applied to the constant sequence $a_n = 1$ with $\ell = 1$.
-/

open Filter Topology

namespace RealAnalysis1.Module5.Chapter5.Checks

/-- info: 'RealAnalysis1.Module5.Chapter5.ratio_test_abs_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RealAnalysis1.Module5.Chapter5.ratio_test_abs_summable

/-- info: 'RealAnalysis1.Module5.Chapter5.ratio_test_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RealAnalysis1.Module5.Chapter5.ratio_test_summable

/-- info: 'RealAnalysis1.Module5.Chapter5.ratio_test_not_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RealAnalysis1.Module5.Chapter5.ratio_test_not_summable

/-- Sensitivity check: the constant sequence $a_n = 1$ has ratio norm $1$ everywhere
yet fails to be summable, showing strictness of $\ell < 1$. -/
example :
    Tendsto (RealAnalysis1.Module5.Chapter5.termRatioNorm (fun _ : ℕ => (1 : ℂ)))
      atTop (nhds 1) ∧
    ¬ Summable (fun _ : ℕ => (1 : ℂ)) := by
  refine ⟨?_, ?_⟩
  · have h : RealAnalysis1.Module5.Chapter5.termRatioNorm (fun _ : ℕ => (1 : ℂ)) =
        fun _ => (1 : ℝ) := by
      funext n
      simp [RealAnalysis1.Module5.Chapter5.termRatioNorm]
    rw [h]
    exact tendsto_const_nhds
  · simp [summable_const_iff]

set_option linter.unreachableTactic false in
/-- Smoke test: `ratio_test_summable` cannot be applied to `fun _ => (1 : ℂ)` with $\ell = 1$. -/
example : True := by
  fail_if_success
    exact RealAnalysis1.Module5.Chapter5.ratio_test_summable
      (a := fun _ : ℕ => (1 : ℂ)) (ℓ := 1)
      (fun _ => one_ne_zero)
      (by simp [RealAnalysis1.Module5.Chapter5.termRatioNorm])
      (by norm_num)
  trivial

end RealAnalysis1.Module5.Chapter5.Checks
