import Aesop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.ErrorPropagationMethods

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.ErrorPropagationMethods
# Markdown Proof: [[Proof of Error Propagation Methods]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that removing the relative error bound `|y - y_tilde| / |y_tilde| < 1`
from `error_propagation_div` admits `y = 0` with `y_tilde = 1`, violating `y ≠ 0`.
-/
lemma error_propagation_div_rel_bound_counterexample :
    ∃ (x y x_tilde y_tilde : ℝ),
      y_tilde ≠ 0 ∧
      ¬ (y ≠ 0 ∧
        |x / y - x_tilde / y_tilde| ≤
          (|y_tilde| * |x - x_tilde| + |x_tilde| * |y - y_tilde|) /
            (y_tilde ^ 2 * (1 - |y - y_tilde| / |y_tilde|))) := by
  refine ⟨1, 0, 1, 1, by norm_num, ?_⟩
  rintro ⟨h_y_ne, _⟩
  exact h_y_ne rfl

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    (x y x_tilde y_tilde : ℝ)
    (h_ytilde_ne : y_tilde ≠ 0)
    (h_rel_lt : |y - y_tilde| / |y_tilde| < 1) : True := by
  have _ := x
  have _ := x_tilde
  have _ := h_ytilde_ne
  have _ := h_rel_lt
  fail_if_success
    (have _ : ¬ (y ≠ 0 ∧
      |x / y - x_tilde / y_tilde| ≤
        (|y_tilde| * |x - x_tilde| + |x_tilde| * |y - y_tilde|) /
          (y_tilde ^ 2 * (1 - |y - y_tilde| / |y_tilde|))) := by aesop)
  fail_if_success
    (have _ : ¬ (y ≠ 0 ∧
      |x / y - x_tilde / y_tilde| ≤
        (|y_tilde| * |x - x_tilde| + |x_tilde| * |y - y_tilde|) /
          (y_tilde ^ 2 * (1 - |y - y_tilde| / |y_tilde|))) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.error_propagation_div_rel_bound_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms error_propagation_div_rel_bound_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
