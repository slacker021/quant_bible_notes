-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Most Important Classes of Real Numbers and Computational Aspects
# Target: Propositions 1, 2, and 3: Error Propagation Methods
# Markdown Proof: [[Proof of Error Propagation Methods]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.3 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2

section Proposition1

/--
Establishes the absolute error propagation bound for addition: the absolute error
of the sum of two approximations is bounded by the sum of their absolute errors.
-/
theorem error_propagation_add
    (x y x_tilde y_tilde : ℝ) :
    |(x + y) - (x_tilde + y_tilde)| ≤ |x - x_tilde| + |y - y_tilde| := by
  -- Milestone 1: Express the sum error in terms of the signed errors `α` and `β`.
  set α : ℝ := x - x_tilde
  set β : ℝ := y - y_tilde
  have h_decomp : (x + y) - (x_tilde + y_tilde) = α + β := by
    simp only [α, β]
    ring
  -- Milestone 2: Apply the triangle inequality.
  calc
    |(x + y) - (x_tilde + y_tilde)| = |α + β| := by rw [h_decomp]
    _ ≤ |α| + |β| := abs_add_le α β
    _ = |x - x_tilde| + |y - y_tilde| := rfl

/--
Establishes the absolute error propagation bound for subtraction: the absolute error
of the difference of two approximations is bounded by the sum of their absolute errors.
-/
theorem error_propagation_sub
    (x y x_tilde y_tilde : ℝ) :
    |(x - y) - (x_tilde - y_tilde)| ≤ |x - x_tilde| + |y - y_tilde| := by
  -- Milestone 1: Express the difference error in terms of the signed errors `α` and `β`.
  set α : ℝ := x - x_tilde
  set β : ℝ := y - y_tilde
  have h_decomp : (x - y) - (x_tilde - y_tilde) = α - β := by
    simp only [α, β]
    ring
  -- Milestone 2: Apply the triangle inequality to the difference.
  calc
    |(x - y) - (x_tilde - y_tilde)| = |α - β| := by rw [h_decomp]
    _ ≤ |α| + |β| := abs_sub α β
    _ = |x - x_tilde| + |y - y_tilde| := rfl

end Proposition1

section Proposition2

/--
Establishes the absolute error propagation bound for multiplication: the absolute error
of the product of two approximations is bounded by the first-order cross terms plus
the product of the individual absolute errors.
-/
theorem error_propagation_mul
    (x y x_tilde y_tilde : ℝ) :
    |x * y - x_tilde * y_tilde| ≤
      |x_tilde| * |y - y_tilde| + |y_tilde| * |x - x_tilde| + |x - x_tilde| * |y - y_tilde| := by
  -- Milestone 1: Substitute `x = x_tilde + α` and `y = y_tilde + β`.
  set α : ℝ := x - x_tilde
  set β : ℝ := y - y_tilde
  have h_decomp : x * y - x_tilde * y_tilde = x_tilde * β + y_tilde * α + α * β := by
    simp only [α, β]
    ring
  -- Milestone 2: Apply the triangle inequality and multiplicativity of absolute value.
  calc
    |x * y - x_tilde * y_tilde|
      = |(x_tilde * β + y_tilde * α) + α * β| := by rw [h_decomp]
    _ ≤ |x_tilde * β + y_tilde * α| + |α * β| := abs_add_le _ _
    _ ≤ (|x_tilde * β| + |y_tilde * α|) + |α * β| := by
        linarith [abs_add_le (x_tilde * β) (y_tilde * α)]
    _ = |x_tilde| * |β| + |y_tilde| * |α| + |α| * |β| := by
        rw [abs_mul, abs_mul, abs_mul]

end Proposition2

section Proposition3

/--
Establishes the absolute error propagation bound for division under the relative error
condition `|y - y_tilde| / |y_tilde| < 1`, certifying both that the exact denominator
`y` is non-zero and that the quotient error satisfies the standard upper bound.
-/
theorem error_propagation_div
    (x y x_tilde y_tilde : ℝ)
    (h_ytilde_ne : y_tilde ≠ 0)
    (h_rel_lt : |y - y_tilde| / |y_tilde| < 1) :
    y ≠ 0 ∧
      |x / y - x_tilde / y_tilde| ≤
        (|y_tilde| * |x - x_tilde| + |x_tilde| * |y - y_tilde|) /
          (y_tilde ^ 2 * (1 - |y - y_tilde| / |y_tilde|)) := by
  set α : ℝ := x - x_tilde
  set β : ℝ := y - y_tilde
  set δ : ℝ := |β| / |y_tilde|
  have h_abs_ytilde_pos : 0 < |y_tilde| := abs_pos.mpr h_ytilde_ne
  have h_one_sub_pos : 0 < 1 - δ := by linarith
  -- Milestone 1: Apply the reverse triangle inequality to `1 + β / y_tilde`.
  have h_abs_ratio : |β / y_tilde| = δ := by
    rw [abs_div]
  have h_rev_tri : 1 - δ ≤ |1 + β / y_tilde| := by
    have h1 : |1| - |-(β / y_tilde)| ≤ |1 - -(β / y_tilde)| := abs_sub_abs_le_abs_sub 1 (-(β / y_tilde))
    rw [abs_one, abs_neg, sub_neg_eq_add, h_abs_ratio] at h1
    exact h1
  have h_factor_pos : 0 < |1 + β / y_tilde| := lt_of_lt_of_le h_one_sub_pos h_rev_tri
  have h_factor_ne : 1 + β / y_tilde ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at h_factor_pos
    exact lt_irrefl 0 h_factor_pos
  -- Milestone 2: Certify `y ≠ 0` via the factorization `y = y_tilde * (1 + β / y_tilde)`.
  have h_y_eq : y = y_tilde * (1 + β / y_tilde) := by
    simp only [β]
    field_simp [h_ytilde_ne]
    ring
  have h_y_ne : y ≠ 0 := by
    rw [h_y_eq]
    exact mul_ne_zero h_ytilde_ne h_factor_ne
  refine ⟨h_y_ne, ?_⟩
  -- Milestone 3: Rewrite the quotient error over a common denominator.
  have h_num_eq : x * y_tilde - y * x_tilde = α * y_tilde - β * x_tilde := by
    simp only [α, β]
    ring
  have h_diff_eq : x / y - x_tilde / y_tilde =
      (α * y_tilde - β * x_tilde) / (y_tilde ^ 2 * (1 + β / y_tilde)) := by
    calc
      x / y - x_tilde / y_tilde
        = (x * y_tilde - y * x_tilde) / (y * y_tilde) := by
          field_simp [h_y_ne, h_ytilde_ne]
      _ = (α * y_tilde - β * x_tilde) / (y_tilde * (1 + β / y_tilde) * y_tilde) := by
          rw [h_num_eq, h_y_eq]
      _ = (α * y_tilde - β * x_tilde) / (y_tilde ^ 2 * (1 + β / y_tilde)) := by
          ring
  -- Milestone 4: Bound the numerator via the triangle inequality and denominator via Milestone 1.
  have h_num_le : |α * y_tilde - β * x_tilde| ≤ |y_tilde| * |α| + |x_tilde| * |β| := by
    calc
      |α * y_tilde - β * x_tilde| ≤ |α * y_tilde| + |β * x_tilde| := abs_sub _ _
      _ = |α| * |y_tilde| + |β| * |x_tilde| := by rw [abs_mul, abs_mul]
      _ = |y_tilde| * |α| + |x_tilde| * |β| := by ring
  have h_ytilde_sq_pos : 0 < y_tilde ^ 2 := by positivity
  have h_den_le : y_tilde ^ 2 * (1 - δ) ≤ y_tilde ^ 2 * |1 + β / y_tilde| :=
    mul_le_mul_of_nonneg_left h_rev_tri (le_of_lt h_ytilde_sq_pos)
  have h_den_pos : 0 < y_tilde ^ 2 * (1 - δ) := mul_pos h_ytilde_sq_pos h_one_sub_pos
  have h_abs_den : |y_tilde ^ 2 * (1 + β / y_tilde)| = y_tilde ^ 2 * |1 + β / y_tilde| := by
    rw [abs_mul, abs_of_pos h_ytilde_sq_pos]
  calc
    |x / y - x_tilde / y_tilde|
      = |α * y_tilde - β * x_tilde| / |y_tilde ^ 2 * (1 + β / y_tilde)| := by
        rw [h_diff_eq, abs_div]
    _ = |α * y_tilde - β * x_tilde| / (y_tilde ^ 2 * |1 + β / y_tilde|) := by
        rw [h_abs_den]
    _ ≤ (|y_tilde| * |α| + |x_tilde| * |β|) / (y_tilde ^ 2 * |1 + β / y_tilde|) := by
        exact div_le_div_of_nonneg_right h_num_le (le_of_lt (mul_pos h_ytilde_sq_pos h_factor_pos))
    _ ≤ (|y_tilde| * |α| + |x_tilde| * |β|) / (y_tilde ^ 2 * (1 - δ)) := by
        exact div_le_div_of_nonneg_left (by positivity) h_den_pos h_den_le

/--
Certifies that the premises of `error_propagation_div` are jointly satisfiable
by non-trivial exact and approximate values with non-zero errors.
-/
lemma error_propagation_div_witness :
    ∃ (x y x_tilde y_tilde : ℝ),
      y_tilde ≠ 0 ∧
      |y - y_tilde| / |y_tilde| < 1 ∧
      x ≠ x_tilde ∧
      y ≠ y_tilde := by
  refine ⟨3, 2, 2, 2.5, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Proposition3

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.error_propagation_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms error_propagation_add

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.error_propagation_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms error_propagation_sub

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.error_propagation_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms error_propagation_mul

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.error_propagation_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms error_propagation_div

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.error_propagation_div_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms error_propagation_div_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
