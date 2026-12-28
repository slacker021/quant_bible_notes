import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.AlgebraicPropertiesOfOperatorPolynomialEvaluation

/-!
# Audit File for: AlgebraicPropertiesOfOperatorPolynomialEvaluation
# Markdown Proof: [[Proof of Algebraic Properties of Operator Polynomial Evaluation]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the invertibility hypotheses (`h_left`, `h_right`) on `S` and `S_inv`,
-- exhibiting a concrete model on `ℝ` where similarity equivariance fails.
/--
Demonstrates that removing the two-sided inverse hypotheses on `S` and `S_inv`
admits a concrete counterexample to `operator_poly_eval_conj`: taking `S = 0`,
`S_inv = 0`, `T = 1`, and `p = 1` yields `p(S * T * S_inv) = 1 ≠ 0 = S * p(T) * S_inv`.
-/
lemma operator_poly_eval_conj_sensitivity_counterexample :
    ∃ (T S S_inv : Module.End ℝ ℝ) (p : Polynomial ℝ),
      Polynomial.aeval (S * T * S_inv) p ≠ S * Polynomial.aeval T p * S_inv := by
  refine ⟨1, 0, 0, 1, ?_⟩
  intro h
  have h1 := congr_arg (fun f : Module.End ℝ ℝ => f 1) h
  norm_num at h1

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T S S_inv : Module.End F V)
    (h_left : S_inv * S = 1)
    (h_right : S * S_inv = 1)
    (p : Polynomial F) : True := by
  have _ := (T, S, S_inv, p)
  have _ := h_left
  have _ := h_right
  fail_if_success
    (have _ : Polynomial.aeval (S * T * S_inv) p ≠ S * Polynomial.aeval T p * S_inv := by aesop)
  fail_if_success
    (have _ : Polynomial.aeval (S * T * S_inv) p ≠ S * Polynomial.aeval T p * S_inv := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.Checks.operator_poly_eval_conj_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_poly_eval_conj_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module5.Chapter1.Checks
