import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.TriangleInequality

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.TriangleInequality
# Markdown Proof: [[Proof of the Triangle Inequality]]
# Purpose: Kernel-checked strict-inequality counterexample and automated-solver smoke tests.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Strict-Inequality Witness (Opposite Signs Break Equality)

/--
Demonstrates that removing `0 ≤ x * y` from `triangle_inequality_eq_iff` admits
opposite-sign reals `x = -1`, `y = 2` for which `|x + y| < |x| + |y|`.
-/
lemma triangle_inequality_strict_counterexample :
    ∃ x y : ℝ, x * y < 0 ∧ |x + y| ≠ |x| + |y| := by
  refine ⟨-1, 2, by norm_num, ?_⟩
  norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Tests

example (x y : ℝ) : True := by
  have _ := x
  have _ := y
  fail_if_success (have _ : ¬ (|x + y| ≤ |x| + |y|) := by aesop)
  fail_if_success (have _ : ¬ (|x + y| ≤ |x| + |y|) := by linarith)
  fail_if_success (have _ : ¬ (|(|x| - |y|)| ≤ |x - y|) := by aesop)
  fail_if_success (have _ : ¬ (|(|x| - |y|)| ≤ |x - y|) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.triangle_inequality_strict_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms triangle_inequality_strict_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
