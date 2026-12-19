-- Audit and Sensitivity Checks for LimitInequalitiesCorollary
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.LimitInequalitiesCorollary
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Audit and Sensitivity Checks for LimitInequalitiesCorollary
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

open QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

/--
Sensitivity counterexample: the strict inequality `x_n > 0` for all `n` does NOT
preserve strict inequality in the limit. For `x_n = 1 / (n + 1)`, we have
`x_n > 0` for all `n` and `x_n → 0`, yet `¬ (0 > 0)`.
-/
lemma strict_inequality_not_preserved_in_limit :
    ∃ (x : ℕ → ℝ) (A : ℝ),
      ConvergesTo x A ∧ (∀ n : ℕ, x n > 0) ∧ ¬ (A > 0) := by
  let x : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  refine ⟨x, 0, ?_, ?_, ?_⟩
  · intro ε hε
    rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hn
    dsimp [x]
    rw [sub_zero, abs_of_pos (by positivity)]
    have h_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have h_gt : 1 / ε < (n + 1 : ℝ) := by
      have hn' : (N : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
      linarith
    have h_mul : 1 < ε * (n + 1 : ℝ) := by
      have := (div_lt_iff₀ hε).mp h_gt
      linarith
    exact (div_lt_iff₀ h_pos).mpr h_mul
  · intro n
    dsimp [x]
    positivity
  · norm_num

/--
Smoke test verifying that `strict_inequality_not_preserved_in_limit` rules out
a naive strict-limit conclusion.
-/
example : True := by
  fail_if_success
    (have h : ∀ (x : ℕ → ℝ) (A b : ℝ),
        ConvergesTo x A → (∃ N : ℕ, ∀ n : ℕ, N < n → x n > b) → A > b := by
      intro x A b hx hgt
      rcases strict_inequality_not_preserved_in_limit with ⟨x₀, A₀, hx₀, hpos₀, hnot₀⟩
      exact hnot₀ (this x₀ A₀ 0 hx₀ ⟨0, fun n _ => hpos₀ n⟩))
  trivial

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.strict_inequality_not_preserved_in_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms strict_inequality_not_preserved_in_limit

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
