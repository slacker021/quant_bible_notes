import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.ParityInvarianceOfTaylor

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.ParityInvarianceOfTaylor
# Markdown Proof: [[Proof of the Parity Invariance of Taylor Expansions]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the even-symmetry premise `f (-x) = f x` (taking `f = id`, `r = 1`, `n = 1`)
-- and shows the odd-order derivative conclusion `iteratedDeriv 1 f 0 = 0` fails
-- because `iteratedDeriv 1 id 0 = deriv id 0 = 1 ≠ 0`.
/--
Demonstrates that removing the even-symmetry premise `∀ x ∈ (-r, r), f (-x) = f x`
allows the conclusion of `parity_invariance_taylor_even` to fail for `f = id`, `r = 1`, `n = 1`.
-/
lemma parity_invariance_taylor_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (r : ℝ) (n : ℕ),
      0 < r ∧ 1 ≤ n ∧
      ¬ (∀ k : ℕ, 2 * k + 1 ≤ n → iteratedDeriv (2 * k + 1) f 0 = 0) := by
  refine ⟨id, 1, 1, by norm_num, by norm_num, ?_⟩
  intro h
  have h1 : iteratedDeriv 1 id (0 : ℝ) = 0 := h 0 (by norm_num)
  rw [iteratedDeriv_one, deriv_id] at h1
  norm_num at h1

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f : ℝ → ℝ) (r : ℝ) (hr : 0 < r) (n : ℕ) (hn : 1 ≤ n)
    (heven : ∀ x ∈ Set.Ioo (-r) r, f (-x) = f x) : True := by
  have _ : 0 < r ∧ 1 ≤ n ∧ (∀ x ∈ Set.Ioo (-r) r, f (-x) = f x) :=
    ⟨hr, hn, heven⟩
  fail_if_success
    (have _ : ¬ (∀ k : ℕ, 2 * k + 1 ≤ n → iteratedDeriv (2 * k + 1) f 0 = 0) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ k : ℕ, 2 * k + 1 ≤ n → iteratedDeriv (2 * k + 1) f 0 = 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks.parity_invariance_taylor_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parity_invariance_taylor_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks
