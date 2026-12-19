import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.GeometricSequences

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.GeometricSequences
# Markdown Proof: [[Proof of Theorem About r and n]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexamples and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples

/--
Sensitivity counterexample at the lower boundary: `r = -1` violates `-1 < r`
and the sequence `(-1) ^ n` diverges.
-/
lemma geometric_sequence_neg_one_diverges :
    ¬ ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => (-1 : ℝ) ^ n) Filter.atTop (nhds L) :=
  geometric_sequence_not_convergent_of_neg_one

/--
Sensitivity counterexample above the upper boundary: `r = 2` violates `r ≤ 1`
and the sequence `2 ^ n` diverges.
-/
lemma geometric_sequence_two_diverges :
    ¬ ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ n) Filter.atTop (nhds L) :=
  geometric_sequence_not_convergent_of_one_lt (by norm_num)

-- Audit 2: Lightweight Poison-Pill Smoke Test

example (r : ℝ) (h_gt : -1 < r) (h_le : r ≤ 1) : True := by
  have _ := h_gt
  have _ := h_le
  fail_if_success (have _ : ¬ (∃ L : ℝ, Filter.Tendsto (fun n : ℕ => r ^ n) Filter.atTop (nhds L)) := by aesop)
  fail_if_success (have _ : ¬ (∃ L : ℝ, Filter.Tendsto (fun n : ℕ => r ^ n) Filter.atTop (nhds L)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.geometric_sequence_neg_one_diverges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms geometric_sequence_neg_one_diverges

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.geometric_sequence_two_diverges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms geometric_sequence_two_diverges

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
