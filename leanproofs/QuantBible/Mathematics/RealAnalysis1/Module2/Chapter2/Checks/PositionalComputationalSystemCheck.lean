import Aesop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.PositionalComputationalSystem

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.PositionalComputationalSystem
# Markdown Proof: [[Proof of Positional Computational System]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples

/--
Demonstrates that removing `1 < q` from `positional_order_exists_unique` admits
base `q = 1` and `x = 2`, for which no integer `p` satisfies `1 ^ p ≤ 2 < 1 ^ (p + 1)`.
-/
lemma positional_order_base_one_counterexample :
    ∃ (q : ℕ) (x : ℝ),
      0 < x ∧
      ¬ (∃ p : ℤ, (q : ℝ) ^ p ≤ x ∧ x < (q : ℝ) ^ (p + 1)) := by
  refine ⟨1, 2, by norm_num, ?_⟩
  rintro ⟨p, _, h_hi⟩
  simp at h_hi

/--
Demonstrates that removing `0 < x` from `positional_order_exists_unique` admits
`x = 0` in base `q = 2`, for which no integer `p` satisfies `2 ^ p ≤ 0`.
-/
lemma positional_order_zero_counterexample :
    ∃ (q : ℕ) (x : ℝ),
      1 < q ∧
      ¬ (∃ p : ℤ, (q : ℝ) ^ p ≤ x ∧ x < (q : ℝ) ^ (p + 1)) := by
  refine ⟨2, 0, by norm_num, ?_⟩
  rintro ⟨p, h_lo, _⟩
  push_cast at h_lo
  have h_pos : (0 : ℝ) < (2 : ℝ) ^ p := zpow_pos (by norm_num) p
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    (q : ℕ)
    (hq : 1 < q)
    (x : ℝ)
    (hx : 0 < x) : True := by
  have _ := hq
  have _ := hx
  fail_if_success
    (have _ : ¬ (∃! p : ℤ, (q : ℝ) ^ p ≤ x ∧ x < (q : ℝ) ^ (p + 1)) := by aesop)
  fail_if_success
    (have _ : ¬ (∃! p : ℤ, (q : ℝ) ^ p ≤ x ∧ x < (q : ℝ) ^ (p + 1)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.positional_order_base_one_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms positional_order_base_one_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.positional_order_zero_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms positional_order_zero_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
