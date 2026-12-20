import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.YoungsConjugateInequality

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.YoungsConjugateInequality
# Markdown Proof: [[Proof of Young's Conjugate Inequality]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `1 < p` premise (choosing `p = 1/2, q = -1`) and shows that
-- the Proposition 1 inequality `a^(1/p) * b^(1/q) ≤ a/p + b/q` fails.
/--
Demonstrates that removing `1 < p` admits valid conjugate exponents `p = 1/2, q = -1`
and positive reals `a = 2, b = 1` for which `a^(1/p) * b^(1/q) ≤ a/p + b/q` fails.
-/
lemma youngs_conjugate_inequality_sensitivity_counterexample :
    ∃ (a b p q : ℝ),
      0 < a ∧ 0 < b ∧ p ≠ 0 ∧ p ≠ 1 ∧ q ≠ 0 ∧ q ≠ 1 ∧
      1 / p + 1 / q = 1 ∧
      ¬ (a ^ (1 / p) * b ^ (1 / q) ≤ a / p + b / q) := by
  refine ⟨2, 1, 1 / 2, -1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (a b p q : ℝ)
    (ha : 0 < a)
    (hb : 0 < b)
    (hp0 : p ≠ 0)
    (hp1 : p ≠ 1)
    (hq0 : q ≠ 0)
    (hq1 : q ≠ 1)
    (hconj : 1 / p + 1 / q = 1)
    (hp : 1 < p) : True := by
  have _ : 0 < a ∧ 0 < b ∧ p ≠ 0 ∧ p ≠ 1 ∧ q ≠ 0 ∧ q ≠ 1 ∧
      1 / p + 1 / q = 1 ∧ 1 < p :=
    ⟨ha, hb, hp0, hp1, hq0, hq1, hconj, hp⟩
  fail_if_success
    (have _ : ¬ (a ^ (1 / p) * b ^ (1 / q) ≤ a / p + b / q) := by aesop)
  fail_if_success
    (have _ : ¬ (a ^ (1 / p) * b ^ (1 / q) ≤ a / p + b / q) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks.youngs_conjugate_inequality_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms youngs_conjugate_inequality_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks
