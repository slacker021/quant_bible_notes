-- Audit Check for CauchyCondensationTest.lean
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.CauchyCondensationTest

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

/-- Sensitivity counterexample: the harmonic series (`p = 1`) diverges. -/
theorem harmonic_series_diverges :
    ¬ ∃ s : ℝ,
      Filter.Tendsto
        (partialSum (fun n => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (1 : ℝ)))
        Filter.atTop (nhds s) := by
  rw [p_series_converges_iff 1]
  norm_num

/-- Smoke test: `p = 1` cannot prove convergence via `p_series_converges_iff`. -/
example : True := by
  fail_if_success
    have h : (1 : ℝ) < 1 := by norm_num
    have : ∃ s : ℝ,
        Filter.Tendsto
          (partialSum (fun n => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (1 : ℝ)))
          Filter.atTop (nhds s) :=
      (p_series_converges_iff 1).mpr h
  trivial

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.harmonic_series_diverges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms harmonic_series_diverges

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
