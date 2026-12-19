import Aesop
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.ArithmeticPropertiesOfLimits

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.ArithmeticPropertiesOfLimits
# Markdown Proof: [[Proof of Arithmetic Operations Involving Limits]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample (B = 0 quotient failure)
  and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

open QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample (B = 0)

/--
Demonstrates that removing `B ≠ 0` from `part3_quotient_converges` fails:
with `x_n = 1 → 1` and `y_n = 1 / (n + 1) → 0` (with `y_n ≠ 0` for all `n`),
the quotient sequence `x_n / y_n = n + 1` does not converge to any real limit `L`.
-/
lemma quotient_zero_limit_counterexample :
    ∃ (x y : ℕ → ℝ),
      ConvergesTo x 1 ∧
      ConvergesTo y 0 ∧
      (∀ n : ℕ, y n ≠ 0) ∧
      ¬ ∃ L : ℝ, ConvergesTo (fun n => x n / y n) L := by
  let x : ℕ → ℝ := fun _ => 1
  let y : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 1)
  have hx : ConvergesTo x 1 :=
    part1_ultimately_constant_converges x 1 0 (fun _ _ => rfl)
  have hy : ConvergesTo y 0 := by
    intro ε hε
    rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hn
    have hn_pos : 0 < (n : ℝ) + 1 := by positivity
    have h_gt : 1 / ε < (n : ℝ) + 1 := by
      have : (N : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
      linarith
    have h_abs : |y n - 0| = 1 / ((n : ℝ) + 1) := by
      dsimp [y]
      rw [sub_zero, abs_of_pos (div_pos one_pos hn_pos)]
    rw [h_abs, div_lt_iff₀ hn_pos]
    have := mul_lt_mul_of_pos_left h_gt hε
    have hcalc : ε * (1 / ε) = 1 := by field_simp
    linarith
  have h_ne : ∀ n : ℕ, y n ≠ 0 := by
    intro n
    dsimp [y]
    positivity
  refine ⟨x, y, hx, hy, h_ne, ?_⟩
  rintro ⟨L, hL⟩
  rcases hL 1 (by norm_num) with ⟨N, hN⟩
  rcases exists_nat_gt (L + 1) with ⟨M, hM⟩
  let n : ℕ := max N M + 1
  have hnN : N < n := by
    dsimp [n]
    omega
  have hnM : M < n := by
    dsimp [n]
    omega
  have h_q : x n / y n = (n : ℝ) + 1 := by
    dsimp [x, y]
    field_simp
  have h_abs : |((n : ℝ) + 1) - L| < 1 := by
    rw [← h_q]
    exact hN n hnN
  have h_lt : (n : ℝ) + 1 < L + 1 := by
    have := (abs_lt.mp h_abs).2
    linarith
  have h_gt : L + 1 < (n : ℝ) + 1 := by
    have : (M : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hnM
    linarith
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    (x y : ℕ → ℝ)
    (A B : ℝ)
    (hx : ConvergesTo x A)
    (hy : ConvergesTo y B) : True := by
  have _ := hx
  have _ := hy
  fail_if_success (have _ : ConvergesTo (fun n => x n / y n) (A / B) := by aesop)
  fail_if_success (have _ : B ≠ 0 := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.quotient_zero_limit_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quotient_zero_limit_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
