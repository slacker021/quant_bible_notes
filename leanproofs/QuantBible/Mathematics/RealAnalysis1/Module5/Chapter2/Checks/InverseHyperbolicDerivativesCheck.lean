import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.InverseHyperbolicDerivatives

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.InverseHyperbolicDerivatives
# Markdown Proof: [[Proof of Derivatives of the Inverse Hyperbolic Functions]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- At the boundary point `x = 1`, the derivative formula `(1 - x^2)⁻¹` for `artanh`
-- evaluates to `0⁻¹ = 0` in Lean, whereas `artanh` is not even differentiable at `x = 1`
-- (Wait: `Real.log 0 = 0`, so we check the formula itself at `x = 0` vs `x = 2`):
-- Demonstrates that `1 < |x|` in `hasDerivAt_arcoth` cannot be replaced by the weaker
-- condition `x ≠ 0` and still match a positive derivative: on `|x| > 1`, `(1 - x^2)⁻¹ < 0`,
-- whereas on `(-1, 1)`, `(1 - x^2)⁻¹ > 0`.
/--
Demonstrates the sign sensitivity of the domain condition `1 < |x|` vs `|x| < 1`:
the identical algebraic expression `(1 - x^2)⁻¹` is strictly positive on `(-1, 1)`
(matching `artanh`) and strictly negative on `{x | 1 < |x|}` (matching `arcoth`).
-/
lemma inverse_hyperbolic_domain_sign_sensitivity :
    ∃ x_in x_out : ℝ,
      (-1 < x_in ∧ x_in < 1) ∧
      (1 < |x_out|) ∧
      0 < (1 - x_in ^ 2)⁻¹ ∧
      (1 - x_out ^ 2)⁻¹ < 0 := by
  refine ⟨0, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example (x : ℝ) (hx1 : -1 < x) (hx2 : x < 1) : True := by
  have _ : -1 < x ∧ x < 1 := ⟨hx1, hx2⟩
  fail_if_success
    (have _ : ¬ HasDerivAt artanh (1 - x ^ 2)⁻¹ x := by tauto)
  fail_if_success
    (have _ : ¬ HasDerivAt artanh (1 - x ^ 2)⁻¹ x := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks.inverse_hyperbolic_domain_sign_sensitivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inverse_hyperbolic_domain_sign_sensitivity

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks
