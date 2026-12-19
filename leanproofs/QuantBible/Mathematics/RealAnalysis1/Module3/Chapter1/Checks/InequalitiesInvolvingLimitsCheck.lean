import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.InequalitiesInvolvingLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Audit / Check File: InequalitiesInvolvingLimits
Sensitivity counterexample and smoke tests for `InequalitiesInvolvingLimits`.
-/

set_option linter.unusedVariables true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

/--
Sensitivity counterexample: if the bounding sequences converge to *different* limits
(`x_n = 0 → 0`, `z_n = 1 → 1`), then a squeezed sequence `y_n = (-1)^n`? No,
take `y_n = 0` if `n` even and `1` if `n` odd: `0 ≤ y_n ≤ 1`, yet `y_n` does not converge to `0`.
-/
theorem squeeze_fails_distinct_limits :
    ∃ (x y z : ℕ → ℝ),
      (∀ n : ℕ, x n ≤ y n ∧ y n ≤ z n) ∧
      ConvergesTo x 0 ∧
      ConvergesTo z 1 ∧
      ¬ ConvergesTo y 0 := by
  let x : ℕ → ℝ := fun _ => 0
  let y : ℕ → ℝ := fun n => if n % 2 = 0 then 0 else 1
  let z : ℕ → ℝ := fun _ => 1
  refine ⟨x, y, z, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp [x, y, z]
    split_ifs <;> norm_num
  · exact part1_ultimately_constant_converges x 0 0 (fun _ _ => rfl)
  · exact part1_ultimately_constant_converges z 1 0 (fun _ _ => rfl)
  · intro h_conv
    rcases h_conv (1 / 2) (by norm_num) with ⟨N, hN⟩
    let n : ℕ := 2 * N + 1
    have hn : N < n := by
      dsimp [n]
      omega
    have h_abs : |y n - 0| < 1 / 2 := hN n hn
    have h_odd : n % 2 = 1 := by
      dsimp [n]
      omega
    have hy : y n = 1 := by
      dsimp [y]
      rw [if_neg (by omega)]
    rw [hy] at h_abs
    norm_num at h_abs

-- Smoke test: `squeeze_theorem` cannot be applied directly with mismatched limits.
example :
    ∃ (x y z : ℕ → ℝ),
      (∀ n : ℕ, x n ≤ y n ∧ y n ≤ z n) ∧
      ConvergesTo x 0 ∧ ConvergesTo z 1 := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩
  · intro _
    norm_num
  · exact part1_ultimately_constant_converges _ 0 0 (fun _ _ => rfl)
  · exact part1_ultimately_constant_converges _ 1 0 (fun _ _ => rfl)

-- Confirm `fail_if_success` on false statement (distinct limits imply squeeze).
example : True := by
  fail_if_success
    have : ∀ (x y z : ℕ → ℝ) (A B : ℝ),
        (∀ n : ℕ, x n ≤ y n ∧ y n ≤ z n) →
        ConvergesTo x A → ConvergesTo z B → ConvergesTo y A := by
      intro x y z A B h hx hz
      exact squeeze_theorem x y z A 0 (fun n _ => h n) hx hz
  trivial

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.squeeze_fails_distinct_limits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms squeeze_fails_distinct_limits

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
