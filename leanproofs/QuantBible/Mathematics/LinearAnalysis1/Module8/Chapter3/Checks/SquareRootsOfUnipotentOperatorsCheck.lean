import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.SquareRootsOfUnipotentOperators

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module8.Chapter3.SquareRootsOfUnipotentOperators
# Markdown Proof:
  [[Proof of Existence of Square Roots of Unipotent Operators via Binomial Expansion]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module8.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the nilpotency hypothesis `N ^ r = 0` and exhibits `N = -id` on `ℝ` with `r = 2`,
-- for which `binomSqrtOp 2 N = (1/2) • id` fails `(binomSqrtOp 2 N)^2 = 1 + N`.
/--
Demonstrates that removing the nilpotency premise `N ^ r = 0` admits a concrete
operator on `ℝ` with `r = 2` for which the truncated binomial operator does not
satisfy `R ^ 2 = 1 + N`.
-/
lemma exists_square_root_of_unipotent_sensitivity_counterexample :
    ∃ (N : Module.End ℝ ℝ) (r : ℕ),
      1 ≤ r ∧
      (binomSqrtOp r N) ^ 2 ≠ 1 + N := by
  refine ⟨-1, 2, by norm_num, ?_⟩
  intro h_eq
  have h_val := congrArg (fun f : Module.End ℝ ℝ => f 1) h_eq
  simp [binomSqrtOp, Finset.sum_range_succ, genBinom_zero, genBinom_one, sq] at h_val
  norm_num at h_val

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (N : Module.End 𝔽 V)
    (r : ℕ)
    (h_r : 1 ≤ r)
    (h_nil : N ^ r = 0) : True := by
  have _ := (N, r)
  have _ := And.intro h_r h_nil
  fail_if_success
    (have _ : (binomSqrtOp r N) ^ 2 ≠ 1 + N := by aesop)
  fail_if_success
    (have _ : (binomSqrtOp r N) ^ 2 ≠ 1 + N := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter3.Checks.exists_square_root_of_unipotent_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_square_root_of_unipotent_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module8.Chapter3.Checks
