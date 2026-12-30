import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.CanonicalPIntegrals

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.CanonicalPIntegrals
# Markdown Proof: [[Proof of the Convergence Criteria for Canonical p-Integrals]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks

open Filter Topology intervalIntegral

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the strict inequality `1 < p` from Case 1 (`canonical_p_integral_atTop_converges`)
-- and exhibits `p = 1, a = 1`, where the improper integral diverges to `+∞`.
/--
Demonstrates that removing `1 < p` from `canonical_p_integral_atTop_converges` allows `p = 1`,
for which the improper integral `∫_1^∞ x^(-1) dx` fails to converge to any finite real limit.
-/
lemma canonical_p_integral_atTop_sensitivity_counterexample :
    ∃ (p a : ℝ),
      0 < a ∧
      ¬ (1 < p) ∧
      ¬ (∃ L : ℝ, Tendsto (fun B => ∫ x in a..B, x ^ (-p)) atTop (𝓝 L)) := by
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  rw [canonical_p_integral_atTop_iff 1 1 (by norm_num)]
  norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (p a : ℝ)
    (ha : 0 < a)
    (hp : 1 < p) : True := by
  have _ := And.intro ha hp
  fail_if_success
    (have _ : ¬ Tendsto (fun B => ∫ x in a..B, x ^ (-p)) atTop (𝓝 (a ^ (1 - p) / (p - 1))) := by
      aesop)
  fail_if_success
    (have _ : ¬ Tendsto (fun B => ∫ x in a..B, x ^ (-p)) atTop (𝓝 (a ^ (1 - p) / (p - 1))) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks.canonical_p_integral_atTop_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_p_integral_atTop_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks
