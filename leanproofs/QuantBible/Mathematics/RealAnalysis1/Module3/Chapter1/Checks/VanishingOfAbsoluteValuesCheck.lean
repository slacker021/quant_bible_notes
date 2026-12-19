import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.VanishingOfAbsoluteValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

/--
Sensitivity counterexample: the vanishing-limit hypothesis `0` is essential.
For `x_n = (-1)^n`, we have `|x_n| → 1`, yet `x_n` does not converge to any real limit.
-/
lemma abs_converges_to_one_does_not_imply_convergence :
    let x : ℕ → ℝ := fun n => (-1 : ℝ) ^ n
    ConvergesTo (fun n => |x n|) 1 ∧ ¬ ∃ L : ℝ, ConvergesTo x L := by
  intro x
  constructor
  · have h_eq : ∀ n : ℕ, 0 < n → |x n| = 1 := by
      intro n _
      simp [x, abs_pow]
    exact part1_ultimately_constant_converges (fun n => |x n|) 1 0 h_eq
  · rintro ⟨L, hL⟩
    rcases hL (1 / 2) (by norm_num) with ⟨N, hN⟩
    have h_even_idx : N < 2 * (N + 1) := by omega
    have h_odd_idx : N < 2 * (N + 1) + 1 := by omega
    have h_even : |x (2 * (N + 1)) - L| < 1 / 2 := hN (2 * (N + 1)) h_even_idx
    have h_odd : |x (2 * (N + 1) + 1) - L| < 1 / 2 := hN (2 * (N + 1) + 1) h_odd_idx
    have hx_even : x (2 * (N + 1)) = 1 := by
      dsimp [x]
      rw [pow_mul]
      norm_num
    have hx_odd : x (2 * (N + 1) + 1) = -1 := by
      dsimp [x]
      rw [pow_succ, pow_mul]
      norm_num
    rw [hx_even] at h_even
    rw [hx_odd] at h_odd
    have h1 := abs_lt.mp h_even
    have h2 := abs_lt.mp h_odd
    linarith

/--
Smoke test: `vanishing_of_absolute_values` cannot be applied directly to a nonzero limit `1`.
-/
example (x : ℕ → ℝ) (h : ConvergesTo (fun n => |x n|) 1) : True := by
  fail_if_success exact (vanishing_of_absolute_values x).mp h
  trivial

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.abs_converges_to_one_does_not_imply_convergence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_converges_to_one_does_not_imply_convergence

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
