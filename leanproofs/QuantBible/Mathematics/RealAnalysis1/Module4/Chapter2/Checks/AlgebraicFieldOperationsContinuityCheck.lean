import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.AlgebraicFieldOperationsContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.AlgebraicFieldOperationsContinuity
# Markdown Proof: [[Proof of Preservation of Continuity under Algebraic Field Operations]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the non-vanishing denominator premise `g a ≠ 0` from Part 3 (`continuity_quotient`).
-- For `E = Set.univ`, `f x = 1`, `g x = x`, and `a = 0`, both `f` and `g` are ε-δ continuous
-- at `0`, yet `f x / g x = 1 / x` fails to be ε-δ continuous at `0` on `E` (where Lean's
-- total division evaluates `f 0 / g 0 = 0`), because for `x = min (δ / 2) (1 / 2)` we have
-- `x ≠ 0` and `|1 / x - 0| ≥ 2 > 1`.
/--
Demonstrates that removing the non-vanishing premise `g a ≠ 0` causes quotient continuity
to fail: for `f x = 1` and `g x = x` on `Set.univ` at `a = 0`, both functions are ε-δ
continuous at `0`, yet there is no `δ > 0` keeping `|f x / g x - f 0 / g 0| < 1` for all
`x ∈ Set.univ` with `|x - 0| < δ`.
-/
lemma continuity_quotient_sensitivity_counterexample :
    ∃ (E : Set ℝ) (f g : ℝ → ℝ) (a : ℝ),
      a ∈ E ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |g x - g a| < ε) ∧
      ¬ (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ →
        |f x / g x - f a / g a| < ε) := by
  refine ⟨Set.univ, fun _ => 1, fun x => x, 0, Set.mem_univ 0, ?_, ?_, ?_⟩
  · intro ε hε
    refine ⟨1, by norm_num, fun _ _ _ => ?_⟩
    simpa using hε
  · intro ε hε
    exact ⟨ε, hε, fun x _ hx => hx⟩
  · intro h_cont
    obtain ⟨δ, hδ_pos, h_bound⟩ := h_cont 1 (by norm_num)
    let x : ℝ := min (δ / 2) (1 / 2)
    have hx_pos : 0 < x := lt_min (by linarith) (by norm_num)
    have hx_lt_δ : |x - 0| < δ := by
      rw [sub_zero, abs_of_pos hx_pos]
      have h_le : x ≤ δ / 2 := min_le_left (δ / 2) (1 / 2)
      linarith
    have hx_le_half : x ≤ 1 / 2 := min_le_right (δ / 2) (1 / 2)
    have h_bad : |(1 : ℝ) / x - 1 / 0| < 1 := h_bound x (Set.mem_univ x) hx_lt_δ
    have h_div_pos : 0 < 1 / x := one_div_pos.mpr hx_pos
    have h_ge_two : 2 ≤ 1 / x := by
      rw [le_div_iff₀ hx_pos]
      linarith
    rw [div_zero, sub_zero, abs_of_pos h_div_pos] at h_bad
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that `linarith` cannot derive `¬ Conclusion` from the
-- theorem's premises.
example
    (E : Set ℝ)
    (f g : ℝ → ℝ)
    (a : ℝ)
    (ha : a ∈ E)
    (hf : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε)
    (hg : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |g x - g a| < ε)
    (hg_ne : g a ≠ 0) : True := by
  have _ := ha
  have _ := hf
  have _ := hg
  have _ := hg_ne
  fail_if_success
    (have _ :
      ¬ (∀ ε > 0, ∃ δ > 0, ∀ x ∈ {x ∈ E | g x ≠ 0}, |x - a| < δ →
        |f x / g x - f a / g a| < ε) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks.continuity_quotient_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuity_quotient_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks
