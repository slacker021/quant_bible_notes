import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.ImproperCauchyCriterion

/-!
# Audit Checks for Cauchy Criterion for Convergence of Improper Integrals

Verifies axiom cleanliness and hypothesis sensitivity for
`QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.ImproperCauchyCriterion`.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks

open Filter MeasureTheory Topology

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.improper_integral_cauchy_criterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms improper_integral_cauchy_criterion

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.witness_improper_integral_cauchy_criterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_improper_integral_cauchy_criterion

/-- Hypothesis-sensitivity smoke test: the Cauchy condition fails for `f(x) = 1` on `[0, ∞)`,
showing that convergence of the improper integral is not automatic from local integrability. -/
example :
    ¬ (∀ ε > 0, ∃ B₀ ≥ (0 : ℝ), ∀ B₁ > B₀, ∀ B₂ > B₀,
      |∫ x in B₁..B₂, (1 : ℝ)| < ε) := by
  intro hC
  obtain ⟨B₀, _, hB₀⟩ := hC 1 (by norm_num)
  have h := hB₀ (B₀ + 1) (by linarith) (B₀ + 3) (by linarith)
  simp [intervalIntegral.integral_const] at h
  norm_num at h

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks
