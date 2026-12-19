-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Natural Numbers, Integers, and Rational Numbers
# Target: Propositions 1–3: The Triangle Inequality, Equality Condition, and Reverse Form
# Markdown Proof: [[Proof of the Triangle Inequality]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.2 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
  Exemption Note: All declarations quantify over canonical `ℝ` without custom `Prop`
  premises; non-vacuity witness lemmas are exempt under the canonical-typeclass rule.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2

section Proposition1

/--
Establishes the standard triangle inequality `|x + y| ≤ |x| + |y|` for all `x, y : ℝ`.
-/
theorem triangle_inequality
    (x y : ℝ) :
    |x + y| ≤ |x| + |y| := by
  -- Milestone 1: Combine `-|x| ≤ x ≤ |x|` and `-|y| ≤ y ≤ |y|` by addition.
  have hx_lo : -|x| ≤ x := neg_abs_le x
  have hx_hi : x ≤ |x| := le_abs_self x
  have hy_lo : -|y| ≤ y := neg_abs_le y
  have hy_hi : y ≤ |y| := le_abs_self y
  have h_lo : -(|x| + |y|) ≤ x + y := by linarith
  have h_hi : x + y ≤ |x| + |y| := by linarith
  -- Milestone 2: Convert the symmetric double inequality into `|x + y| ≤ |x| + |y|`.
  exact abs_le.mpr ⟨h_lo, h_hi⟩

/--
Establishes the equality condition for the triangle inequality:
`|x + y| = |x| + |y|` holds if and only if `0 ≤ x * y`.
-/
theorem triangle_inequality_eq_iff
    (x y : ℝ) :
    |x + y| = |x| + |y| ↔ 0 ≤ x * y := by
  constructor
  · intro h_eq
    by_contra h_neg
    push Not at h_neg
    have h_strict : |x + y| < |x| + |y| := by
      rcases lt_or_gt_of_ne (show x ≠ 0 by intro hx; rw [hx, zero_mul] at h_neg; exact lt_irrefl 0 h_neg) with hx_neg | hx_pos
      · -- Case `x < 0`, so `0 < y`.
        have hy_pos : 0 < y := by nlinarith
        rw [abs_of_neg hx_neg, abs_of_pos hy_pos]
        rcases le_or_gt 0 (x + y) with h_sum | h_sum
        · rw [abs_of_nonneg h_sum]; linarith
        · rw [abs_of_neg h_sum]; linarith
      · -- Case `0 < x`, so `y < 0`.
        have hy_neg : y < 0 := by nlinarith
        rw [abs_of_pos hx_pos, abs_of_neg hy_neg]
        rcases le_or_gt 0 (x + y) with h_sum | h_sum
        · rw [abs_of_nonneg h_sum]; linarith
        · rw [abs_of_neg h_sum]; linarith
    linarith
  · intro h_nonneg
    rcases le_or_gt 0 x with hx_nonneg | hx_neg
    · rcases le_or_gt 0 y with hy_nonneg | hy_neg
      · -- Both non-negative.
        rw [abs_of_nonneg hx_nonneg, abs_of_nonneg hy_nonneg, abs_of_nonneg (by linarith)]
      · -- `x ≥ 0`, `y < 0`, and `0 ≤ x * y` forces `x = 0`.
        have hx_zero : x = 0 := by nlinarith
        rw [hx_zero, zero_add, abs_zero, zero_add]
    · -- `x < 0` and `0 ≤ x * y` forces `y ≤ 0`.
      have hy_nonpos : y ≤ 0 := by nlinarith
      rw [abs_of_neg hx_neg, abs_of_nonpos hy_nonpos, abs_of_nonpos (by linarith)]
      linarith

end Proposition1

section Proposition2

/--
Establishes the difference form of the triangle inequality: `|x - y| ≤ |x| + |y|`.
-/
theorem triangle_inequality_sub
    (x y : ℝ) :
    |x - y| ≤ |x| + |y| := by
  calc
    |x - y| = |x + (-y)| := by rw [sub_eq_add_neg]
    _ ≤ |x| + |-y| := triangle_inequality x (-y)
    _ = |x| + |y| := by rw [abs_neg]

end Proposition2

section Proposition3

/--
Establishes the reverse triangle inequality: `|(|x| - |y|)| ≤ |x - y|`.
-/
theorem reverse_triangle_inequality
    (x y : ℝ) :
    |(|x| - |y|)| ≤ |x - y| := by
  -- Milestone 1: Apply Proposition 1 to `x = (x - y) + y` to obtain `|x| - |y| ≤ |x - y|`.
  have h1 : |x| - |y| ≤ |x - y| := by
    have h_tri : |x| ≤ |x - y| + |y| := by
      have h_eq : (x - y) + y = x := sub_add_cancel x y
      simpa [h_eq] using triangle_inequality (x - y) y
    linarith
  -- Milestone 2: Apply Proposition 1 to `y = (y - x) + x` to obtain `-|x - y| ≤ |x| - |y|`.
  have h2 : -|x - y| ≤ |x| - |y| := by
    have h_tri : |y| ≤ |y - x| + |x| := by
      have h_eq : (y - x) + x = y := sub_add_cancel y x
      simpa [h_eq] using triangle_inequality (y - x) x
    have h_symm : |y - x| = |x - y| := abs_sub_comm y x
    linarith
  -- Milestone 3: Combine both inequalities via `abs_le`.
  exact abs_le.mpr ⟨h2, h1⟩

end Proposition3

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.triangle_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms triangle_inequality

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.triangle_inequality_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms triangle_inequality_eq_iff

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.triangle_inequality_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms triangle_inequality_sub

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.reverse_triangle_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reverse_triangle_inequality

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
