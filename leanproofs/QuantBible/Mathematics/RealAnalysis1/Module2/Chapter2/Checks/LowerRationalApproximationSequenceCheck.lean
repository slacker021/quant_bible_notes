import Aesop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.LowerRationalApproximationSequence

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.LowerRationalApproximationSequence
# Markdown Proof: [[Proof of the Lower Rational Approximation Sequence]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that removing the lower order bound `(q : ℝ) ^ p ≤ x` admits `q = 2`,
`x = 1`, and `p = 1`, for which no leading digit `α 0 ≥ 1` yields a lower approximation
`α 0 * 2 ^ 1 ≤ 1`.
-/
lemma lower_rational_approx_order_bound_counterexample :
    ∃ (q : ℕ) (x : ℝ) (p : ℤ),
      1 < q ∧
      0 < x ∧
      x < (q : ℝ) ^ (p + 1) ∧
      ¬ (∃ α : Fin 1 → ℕ,
        (∀ j : Fin 1, α j < q) ∧
        1 ≤ α ⟨0, Nat.zero_lt_succ 0⟩ ∧
        (∑ j : Fin 1, (α j : ℝ) * (q : ℝ) ^ (p - (j : ℤ))) ≤ x) := by
  refine ⟨2, 1, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨α, _, h_first, h_lo⟩
  simp only [Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, sub_zero, zpow_one] at h_lo
  push_cast at h_lo
  have h1 : (1 : ℝ) ≤ (α 0 : ℝ) := by exact_mod_cast h_first
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    (q : ℕ)
    (hq : 1 < q)
    (x : ℝ)
    (hx : 0 < x)
    (p : ℤ)
    (h_order_lo : (q : ℝ) ^ p ≤ x)
    (h_order_hi : x < (q : ℝ) ^ (p + 1))
    (n : ℕ) : True := by
  have _ := hq
  have _ := hx
  have _ := h_order_lo
  have _ := h_order_hi
  have _ := n
  fail_if_success
    (have _ : ¬ (∃! α : Fin (n + 1) → ℕ,
      (∀ j : Fin (n + 1), α j < q) ∧
      1 ≤ α ⟨0, Nat.zero_lt_succ n⟩ ∧
      (∑ j : Fin (n + 1), (α j : ℝ) * (q : ℝ) ^ (p - (j : ℤ))) ≤ x ∧
      x < (∑ j : Fin (n + 1), (α j : ℝ) * (q : ℝ) ^ (p - (j : ℤ))) + (q : ℝ) ^ (p - (n : ℤ))) := by
      aesop)
  fail_if_success
    (have _ : ¬ (∃! α : Fin (n + 1) → ℕ,
      (∀ j : Fin (n + 1), α j < q) ∧
      1 ≤ α ⟨0, Nat.zero_lt_succ n⟩ ∧
      (∑ j : Fin (n + 1), (α j : ℝ) * (q : ℝ) ^ (p - (j : ℤ))) ≤ x ∧
      x < (∑ j : Fin (n + 1), (α j : ℝ) * (q : ℝ) ^ (p - (j : ℤ))) + (q : ℝ) ^ (p - (n : ℤ))) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.lower_rational_approx_order_bound_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lower_rational_approx_order_bound_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
