import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.ExponentLawsForLinearOperators

/-!
# Audit File for:
#   QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.ExponentLawsForLinearOperators
# Markdown Proof: [[Proof of Exponent Laws for Linear Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Part 2 requires invertibility of the linear operator `T`.
-- Removing invertibility permits the zero operator on `ℝ`, which has no inverse.
/--
Demonstrates that without the invertibility premise of Part 2, there exists a
linear operator `T : Module.End ℝ ℝ` admitting no two-sided inverse.
-/
lemma exponent_laws_invertibility_sensitivity_counterexample :
    ∃ (T : Module.End ℝ ℝ), ¬ ∃ (S : Module.End ℝ ℝ), T * S = 1 ∧ S * T = 1 := by
  refine ⟨0, ?_⟩
  rintro ⟨S, h_right, _⟩
  have h_val : ((0 : Module.End ℝ ℝ) * S) 1 = (1 : Module.End ℝ ℝ) 1 :=
    congrFun (congrArg DFunLike.coe h_right) 1
  change (0 : ℝ) = 1 at h_val
  norm_num at h_val

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V) (U : (Module.End F V)ˣ) (m n : ℕ) (p q : ℤ) : True := by
  have _ := (T, U, m, n, p, q)
  fail_if_success
    (have _ : ¬ (T ^ m * T ^ n = T ^ (m + n)) := by aesop)
  fail_if_success
    (have _ : ¬ (T ^ m * T ^ n = T ^ (m + n)) := by linarith)
  fail_if_success
    (have _ : ¬ (U ^ p * U ^ q = U ^ (p + q)) := by aesop)
  fail_if_success
    (have _ : ¬ (U ^ p * U ^ q = U ^ (p + q)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.Checks.exponent_laws_invertibility_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exponent_laws_invertibility_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module5.Chapter1.Checks
