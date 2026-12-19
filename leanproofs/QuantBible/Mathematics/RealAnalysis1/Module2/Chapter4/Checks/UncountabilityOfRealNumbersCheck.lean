import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.UncountabilityOfRealNumbers

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.UncountabilityOfRealNumbers
# Markdown Proof: [[Proof of the Uncountability of the Real Numbers]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that replacing `ℝ` with `ℚ` preserves density and non-degeneracy of `(0, 1)`,
-- yet violates uncountability because `ℚ ∩ (0, 1)` is countable.
/--
Demonstrates that uncountability fails when the ambient space `ℝ` is replaced by the
countable ordered field `ℚ`: the rational open unit interval is non-empty and non-degenerate
yet countable.
-/
lemma uncountability_fails_over_rationals :
    (Set.Ioo (0 : ℚ) 1).Countable ∧
    ∃ q₁ ∈ Set.Ioo (0 : ℚ) 1, ∃ q₂ ∈ Set.Ioo (0 : ℚ) 1, q₁ ≠ q₂ := by
  refine ⟨Set.to_countable _, 1 / 3, ⟨by norm_num, by norm_num⟩, 2 / 3,
    ⟨by norm_num, by norm_num⟩, by norm_num⟩

-- Audit 1b: Domain-Guard Sensitivity Counterexample for `openUnitIntervalEquivReal`
-- Demonstrates that removing the open-interval strict boundary condition allows the denominator
-- `1 - |2x - 1|` of `h(x) = (2x - 1) / (1 - |2x - 1|)` to vanish at the endpoints `x = 0, 1`.
/--
Demonstrates that the strict inequality `x ∈ (0, 1)` is necessary for the denominator
`1 - |2x - 1|` to remain non-zero; at `x = 0 ∈ [0, 1]` the denominator equals `0`.
-/
lemma open_interval_bijection_denominator_vanishes_at_endpoint :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, 1 - |2 * x - 1| = 0 := by
  refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
  norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example : True := by
  fail_if_success
    (have _ : (Set.Ioo (0 : ℝ) 1).Countable := by aesop)
  fail_if_success
    (have _ : (Set.Ioo (0 : ℝ) 1).Countable := by linarith)
  fail_if_success
    (have _ : (Set.univ : Set ℝ).Countable := by aesop)
  fail_if_success
    (have _ : (Set.univ : Set ℝ).Countable := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks.uncountability_fails_over_rationals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uncountability_fails_over_rationals

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks.open_interval_bijection_denominator_vanishes_at_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms open_interval_bijection_denominator_vanishes_at_endpoint

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks
