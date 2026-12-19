-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.ConsequencesOfConnectionAxioms
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.ConsequencesOfOrderAxioms

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 1 - Basic Properties of Real Numbers
# Target: Proposition: Consequences of Order with Addition and Multiplication
# Markdown Proof: [[Proof of Consequences of Order with Addition and Multiplication]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1

-- Zone 5 & Zone 6: Multi-Proposition Layout

section Proposition1

/--
Establishes strict additive compatibility: if `x < y`, then `x + z < y + z`.
-/
theorem add_lt_add_right_of_lt
    (x y z : ℝ)
    (h_lt : x < y) :
    x + z < y + z := by
  -- Milestone 1: Apply weak additive compatibility to `x ≤ y`.
  obtain ⟨h_le, h_ne⟩ := lt_iff_le_and_ne.mp h_lt
  have h_le_add : x + z ≤ y + z := add_le_add h_le le_rfl
  -- Milestone 2: Rule out `x + z = y + z` by adding `-z` to both sides.
  have h_ne_add : x + z ≠ y + z := by
    intro h_eq
    have h_cancel : x = y := by
      calc
        x = x + 0 := (add_zero x).symm
        _ = x + (z + (-z)) := by rw [add_neg_cancel z]
        _ = (x + z) + (-z) := (add_assoc x z (-z)).symm
        _ = (y + z) + (-z) := congrArg (· + (-z)) h_eq
        _ = y + (z + (-z)) := add_assoc y z (-z)
        _ = y + 0 := by rw [add_neg_cancel z]
        _ = y := add_zero y
    exact h_ne h_cancel
  exact lt_iff_le_and_ne.mpr ⟨h_le_add, h_ne_add⟩

/--
Certifies that the premise of `add_lt_add_right_of_lt` is satisfiable with non-zero shift.
-/
lemma add_lt_add_right_of_lt_witness :
    ∃ x y z : ℝ, x < y ∧ z ≠ 0 := by
  exact ⟨1, 2, 3, by norm_num, by norm_num⟩

end Proposition1

section Proposition2

/--
Establishes sign inversion for positive real numbers: if `0 < x`, then `-x < 0`.
-/
theorem neg_lt_zero_of_pos
    (x : ℝ)
    (h_pos : 0 < x) :
    -x < 0 := by
  -- Milestone 1: Add `-x` to both sides of `0 < x` via Proposition 1.
  have h_shift : 0 + (-x) < x + (-x) := add_lt_add_right_of_lt 0 x (-x) h_pos
  -- Milestone 2: Simplify both sides using additive identity and inverse axioms.
  rw [zero_add, add_neg_cancel] at h_shift
  exact h_shift

/--
Certifies that the premise of `neg_lt_zero_of_pos` is satisfiable.
-/
lemma neg_lt_zero_of_pos_witness :
    ∃ x : ℝ, 0 < x := by
  exact ⟨1, by norm_num⟩

end Proposition2

section Proposition3

/--
Establishes simultaneous weak inequality addition: if `x ≤ y` and `z ≤ w`, then `x + z ≤ y + w`.
-/
theorem add_le_add_of_le_of_le
    (x y z w : ℝ)
    (h_xy : x ≤ y)
    (h_zw : z ≤ w) :
    x + z ≤ y + w := by
  -- Milestone 1: Shift `x ≤ y` by `z` and `z ≤ w` by `y`.
  have h₁ : x + z ≤ y + z := add_le_add h_xy le_rfl
  have h₂ : y + z ≤ y + w := by
    have h_zw_y : z + y ≤ w + y := add_le_add h_zw le_rfl
    rw [add_comm z y, add_comm w y] at h_zw_y
    exact h_zw_y
  -- Milestone 2: Combine via transitivity of `≤`.
  exact le_trans h₁ h₂

/--
Certifies that the premises of `add_le_add_of_le_of_le` are jointly satisfiable
with strict inequalities.
-/
lemma add_le_add_of_le_of_le_witness :
    ∃ x y z w : ℝ, x ≤ y ∧ z ≤ w ∧ x ≠ y ∧ z ≠ w := by
  exact ⟨0, 1, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Proposition3

section Proposition4

/--
Establishes mixed inequality addition: if `x ≤ y` and `z < w`, then `x + z < y + w`.
-/
theorem add_lt_add_of_le_of_lt
    (x y z w : ℝ)
    (h_xy : x ≤ y)
    (h_zw : z < w) :
    x + z < y + w := by
  -- Milestone 1: Shift `x ≤ y` by `z` and `z < w` by `y`.
  have h₁ : x + z ≤ y + z := add_le_add h_xy le_rfl
  have h₂ : y + z < y + w := by
    have h_zw_y : z + y < w + y := add_lt_add_right_of_lt z w y h_zw
    rw [add_comm z y, add_comm w y] at h_zw_y
    exact h_zw_y
  -- Milestone 2: Combine via strict transitivity (Order Axioms Proposition 2).
  exact strict_transitivity_le_lt (x + z) (y + z) (y + w) h₁ h₂

/--
Certifies that the premises of `add_lt_add_of_le_of_lt` are jointly satisfiable.
-/
lemma add_lt_add_of_le_of_lt_witness :
    ∃ x y z w : ℝ, x ≤ y ∧ z < w ∧ x ≠ y := by
  exact ⟨0, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩

end Proposition4

section Proposition5

/--
Establishes strict positivity of products of positive real numbers:
if `0 < x` and `0 < y`, then `0 < x * y`.
-/
theorem mul_pos_of_pos_of_pos
    (x y : ℝ)
    (hx : 0 < x)
    (hy : 0 < y) :
    0 < x * y := by
  -- Milestone 1: Apply multiplicative compatibility to obtain `0 ≤ x * y`.
  obtain ⟨hx_le, hx_ne_symm⟩ := lt_iff_le_and_ne.mp hx
  obtain ⟨hy_le, hy_ne_symm⟩ := lt_iff_le_and_ne.mp hy
  have h_le : 0 ≤ x * y := mul_nonneg hx_le hy_le
  -- Milestone 2: Rule out `x * y = 0` via the zero-product property.
  have h_ne : 0 ≠ x * y := by
    intro h_eq
    rcases mul_eq_zero_imp_or x y h_eq.symm with h_x0 | h_y0
    · exact hx_ne_symm h_x0.symm
    · exact hy_ne_symm h_y0.symm
  exact lt_iff_le_and_ne.mpr ⟨h_le, h_ne⟩

/--
Certifies that the premises of `mul_pos_of_pos_of_pos` are jointly satisfiable
by distinct positive real numbers.
-/
lemma mul_pos_of_pos_of_pos_witness :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ≠ y := by
  exact ⟨1, 2, by norm_num, by norm_num, by norm_num⟩

end Proposition5

section Proposition6

/--
Establishes that the product of two strictly negative real numbers is strictly positive:
if `x < 0` and `y < 0`, then `0 < x * y`.
-/
theorem mul_pos_of_neg_of_neg
    (x y : ℝ)
    (hx : x < 0)
    (hy : y < 0) :
    0 < x * y := by
  -- Milestone 1: Invert signs via Proposition 1 to obtain `0 < -x` and `0 < -y`.
  have h_neg_x : 0 < -x := by
    have h := add_lt_add_right_of_lt x 0 (-x) hx
    rw [add_neg_cancel, zero_add] at h
    exact h
  have h_neg_y : 0 < -y := by
    have h := add_lt_add_right_of_lt y 0 (-y) hy
    rw [add_neg_cancel, zero_add] at h
    exact h
  -- Milestone 2: Apply Proposition 5 and substitute `(-x) * (-y) = x * y`.
  have h_pos : 0 < (-x) * (-y) := mul_pos_of_pos_of_pos (-x) (-y) h_neg_x h_neg_y
  rw [(neg_mul_and_neg_mul_neg x y).2] at h_pos
  exact h_pos

/--
Certifies that the premises of `mul_pos_of_neg_of_neg` are jointly satisfiable
by distinct negative real numbers.
-/
lemma mul_pos_of_neg_of_neg_witness :
    ∃ x y : ℝ, x < 0 ∧ y < 0 ∧ x ≠ y := by
  exact ⟨-2, -1, by norm_num, by norm_num, by norm_num⟩

end Proposition6

section Proposition7

/--
Establishes that the product of a negative and a positive real number is negative:
if `x < 0` and `0 < y`, then `x * y < 0`.
-/
theorem mul_neg_of_neg_of_pos
    (x y : ℝ)
    (hx : x < 0)
    (hy : 0 < y) :
    x * y < 0 := by
  -- Milestone 1: Obtain `0 < -x` by adding `-x` to `x < 0`.
  have h_neg_x : 0 < -x := by
    have h := add_lt_add_right_of_lt x 0 (-x) hx
    rw [add_neg_cancel, zero_add] at h
    exact h
  -- Milestone 2: Apply Proposition 5 to `-x` and `y`, then rewrite `(-x) * y = -(x * y)`.
  have h_pos : 0 < -(x * y) := by
    have h := mul_pos_of_pos_of_pos (-x) y h_neg_x hy
    rw [(neg_mul_and_neg_mul_neg x y).1] at h
    exact h
  -- Milestone 3: Apply Proposition 2 to `-(x * y)` and simplify `-(-(x * y)) = x * y`.
  have h_neg : -(-(x * y)) < 0 := neg_lt_zero_of_pos (-(x * y)) h_pos
  rw [neg_neg] at h_neg
  exact h_neg

/--
Certifies that the premises of `mul_neg_of_neg_of_pos` are jointly satisfiable.
-/
lemma mul_neg_of_neg_of_pos_witness :
    ∃ x y : ℝ, x < 0 ∧ 0 < y := by
  exact ⟨-1, 2, by norm_num, by norm_num⟩

end Proposition7

section Proposition8

/--
Establishes that multiplying a strict inequality by a positive scalar preserves order:
if `x < y` and `0 < z`, then `x * z < y * z`.
-/
theorem mul_lt_mul_of_pos_right
    (x y z : ℝ)
    (h_xy : x < y)
    (hz : 0 < z) :
    x * z < y * z := by
  -- Milestone 1: Shift `x < y` by `-x` to obtain `0 < y - x`.
  have h_diff : 0 < y - x := by
    have h := add_lt_add_right_of_lt x y (-x) h_xy
    rw [add_neg_cancel, ← sub_eq_add_neg] at h
    exact h
  -- Milestone 2: Apply Proposition 5 to `y - x` and `z`, then distribute.
  have h_prod : 0 < y * z - x * z := by
    have h := mul_pos_of_pos_of_pos (y - x) z h_diff hz
    rw [sub_mul] at h
    exact h
  -- Milestone 3: Add `x * z` to both sides via Proposition 1.
  have h_final := add_lt_add_right_of_lt 0 (y * z - x * z) (x * z) h_prod
  rw [zero_add, sub_add_cancel] at h_final
  exact h_final

/--
Certifies that the premises of `mul_lt_mul_of_pos_right` are jointly satisfiable
with a non-unit positive scalar.
-/
lemma mul_lt_mul_of_pos_right_witness :
    ∃ x y z : ℝ, x < y ∧ 0 < z ∧ z ≠ 1 := by
  exact ⟨1, 2, 3, by norm_num, by norm_num, by norm_num⟩

end Proposition8

section Proposition9

/--
Establishes that multiplying a strict inequality by a negative scalar reverses order:
if `x < y` and `z < 0`, then `y * z < x * z`.
-/
theorem mul_lt_mul_of_neg_right
    (x y z : ℝ)
    (h_xy : x < y)
    (hz : z < 0) :
    y * z < x * z := by
  -- Milestone 1: Shift `x < y` by `-x` to obtain `0 < y - x`.
  have h_diff : 0 < y - x := by
    have h := add_lt_add_right_of_lt x y (-x) h_xy
    rw [add_neg_cancel, ← sub_eq_add_neg] at h
    exact h
  -- Milestone 2: Apply Proposition 7 to `z < 0` and `0 < y - x`, then distribute.
  have h_prod : y * z - x * z < 0 := by
    have h := mul_neg_of_neg_of_pos z (y - x) hz h_diff
    rw [mul_comm z (y - x), sub_mul] at h
    exact h
  -- Milestone 3: Add `x * z` to both sides via Proposition 1.
  have h_final := add_lt_add_right_of_lt (y * z - x * z) 0 (x * z) h_prod
  rw [sub_add_cancel, zero_add] at h_final
  exact h_final

/--
Certifies that the premises of `mul_lt_mul_of_neg_right` are jointly satisfiable
with a negative scalar distinct from `-1`.
-/
lemma mul_lt_mul_of_neg_right_witness :
    ∃ x y z : ℝ, x < y ∧ z < 0 ∧ z ≠ -1 := by
  exact ⟨1, 2, -2, by norm_num, by norm_num, by norm_num⟩

end Proposition9

section Proposition10

/--
Establishes that the square of every non-zero real number is strictly positive.
-/
theorem sq_pos_of_ne_zero
    (x : ℝ)
    (h_ne : x ≠ 0) :
    0 < x ^ 2 := by
  rw [sq]
  -- Milestone 1: Split by trichotomy into `0 < x` or `x < 0`.
  rcases order_trichotomy 0 x with ⟨h_pos, _, _⟩ | ⟨_, h_eq, _⟩ | ⟨_, _, h_neg⟩
  · -- Case 1: `0 < x`; apply Proposition 5.
    exact mul_pos_of_pos_of_pos x x h_pos h_pos
  · -- Case 2: `0 = x` contradicts `x ≠ 0`.
    exact False.elim (h_ne h_eq.symm)
  · -- Case 3: `x < 0`; apply Proposition 6.
    exact mul_pos_of_neg_of_neg x x h_neg h_neg

/--
Certifies that the premise of `sq_pos_of_ne_zero` is satisfiable by a negative real number.
-/
lemma sq_pos_of_ne_zero_witness :
    ∃ x : ℝ, x ≠ 0 ∧ x < 0 := by
  exact ⟨-2, by norm_num, by norm_num⟩

end Proposition10

section Proposition11

/--
Establishes that `0 < 1` in `ℝ`.
-/
theorem zero_lt_one_real :
    (0 : ℝ) < 1 := by
  -- Milestone 1: Apply Proposition 10 to `1 ≠ 0` using `1 ^ 2 = 1`.
  have h_sq : (0 : ℝ) < (1 : ℝ) ^ 2 := sq_pos_of_ne_zero 1 one_ne_zero
  rw [one_pow] at h_sq
  exact h_sq

-- Exemption: `zero_lt_one_real` has no `Prop` premises.

end Proposition11

section Proposition12

/--
Establishes that the multiplicative inverse of a strictly positive real number
is strictly positive: if `0 < x`, then `0 < x⁻¹`.
-/
theorem inv_pos_of_pos
    (x : ℝ)
    (hx : 0 < x) :
    0 < x⁻¹ := by
  -- Milestone 1: Establish the domain guard `x ≠ 0` and verify `x⁻¹ ≠ 0`.
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have h_inv_ne : x⁻¹ ≠ 0 := by
    intro h_eq
    have h_zero : (1 : ℝ) = 0 := by
      calc
        (1 : ℝ) = x * x⁻¹ := (mul_inv_cancel₀ hx_ne).symm
        _ = x * 0 := by rw [h_eq]
        _ = 0 := (mul_zero_eq_zero x).1
    exact one_ne_zero h_zero
  -- Milestone 2: Split by trichotomy and rule out `x⁻¹ < 0` via Proposition 7 and Proposition 11.
  rcases order_trichotomy 0 x⁻¹ with ⟨h_pos, _, _⟩ | ⟨_, h_eq, _⟩ | ⟨_, _, h_neg⟩
  · exact h_pos
  · exact False.elim (h_inv_ne h_eq.symm)
  · exfalso
    have h_prod_neg : x⁻¹ * x < 0 := mul_neg_of_neg_of_pos x⁻¹ x h_neg hx
    rw [inv_mul_cancel₀ hx_ne] at h_prod_neg
    have h_one_pos : (0 : ℝ) < 1 := zero_lt_one_real
    have h_contra : (0 : ℝ) < 0 := strict_transitivity_lt_le 0 1 0 h_one_pos (le_of_lt h_prod_neg)
    exact (lt_iff_le_and_ne.mp h_contra).2 rfl

/--
Certifies that the premise of `inv_pos_of_pos` is satisfiable by a non-unit positive number.
-/
lemma inv_pos_of_pos_witness :
    ∃ x : ℝ, 0 < x ∧ x ≠ 1 := by
  exact ⟨2, by norm_num, by norm_num⟩

end Proposition12

section Proposition13

/--
Establishes order reversal under reciprocals for strictly positive real numbers:
if `0 < x` and `x < y`, then `0 < y⁻¹` and `y⁻¹ < x⁻¹`.
-/
theorem inv_lt_inv_of_pos_of_lt
    (x y : ℝ)
    (hx : 0 < x)
    (h_xy : x < y) :
    0 < y⁻¹ ∧ y⁻¹ < x⁻¹ := by
  -- Milestone 1: Deduce `0 < y` and establish the domain guards `x ≠ 0` and `y ≠ 0`.
  have hy : 0 < y := strict_transitivity_lt_le 0 x y hx (le_of_lt h_xy)
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have hy_ne : y ≠ 0 := ne_of_gt hy
  -- Milestone 2: Obtain positivity of `x⁻¹`, `y⁻¹`, and their product `x⁻¹ * y⁻¹`.
  have hx_inv : 0 < x⁻¹ := inv_pos_of_pos x hx
  have hy_inv : 0 < y⁻¹ := inv_pos_of_pos y hy
  have h_prod_pos : 0 < x⁻¹ * y⁻¹ := mul_pos_of_pos_of_pos x⁻¹ y⁻¹ hx_inv hy_inv
  -- Milestone 3: Multiply `x < y` on the right by `x⁻¹ * y⁻¹` via Proposition 8 and simplify.
  have h_scaled : x * (x⁻¹ * y⁻¹) < y * (x⁻¹ * y⁻¹) :=
    mul_lt_mul_of_pos_right x y (x⁻¹ * y⁻¹) h_xy h_prod_pos
  have h_lhs : x * (x⁻¹ * y⁻¹) = y⁻¹ := by
    calc
      x * (x⁻¹ * y⁻¹) = (x * x⁻¹) * y⁻¹ := (mul_assoc x x⁻¹ y⁻¹).symm
      _ = 1 * y⁻¹ := by rw [mul_inv_cancel₀ hx_ne]
      _ = y⁻¹ := one_mul y⁻¹
  have h_rhs : y * (x⁻¹ * y⁻¹) = x⁻¹ := by
    calc
      y * (x⁻¹ * y⁻¹) = y * (y⁻¹ * x⁻¹) := by rw [mul_comm x⁻¹ y⁻¹]
      _ = (y * y⁻¹) * x⁻¹ := (mul_assoc y y⁻¹ x⁻¹).symm
      _ = 1 * x⁻¹ := by rw [mul_inv_cancel₀ hy_ne]
      _ = x⁻¹ := one_mul x⁻¹
  rw [h_lhs, h_rhs] at h_scaled
  exact ⟨hy_inv, h_scaled⟩

/--
Certifies that the premises of `inv_lt_inv_of_pos_of_lt` are jointly satisfiable.
-/
lemma inv_lt_inv_of_pos_of_lt_witness :
    ∃ x y : ℝ, 0 < x ∧ x < y := by
  exact ⟨1, 2, by norm_num, by norm_num⟩

end Proposition13

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.add_lt_add_right_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms add_lt_add_right_of_lt

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.add_lt_add_right_of_lt_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms add_lt_add_right_of_lt_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.neg_lt_zero_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms neg_lt_zero_of_pos

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.neg_lt_zero_of_pos_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms neg_lt_zero_of_pos_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.add_le_add_of_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms add_le_add_of_le_of_le

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.add_le_add_of_le_of_le_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms add_le_add_of_le_of_le_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.add_lt_add_of_le_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms add_lt_add_of_le_of_lt

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.add_lt_add_of_le_of_lt_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms add_lt_add_of_le_of_lt_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.mul_pos_of_pos_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_pos_of_pos_of_pos

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.mul_pos_of_pos_of_pos_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_pos_of_pos_of_pos_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.mul_pos_of_neg_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_pos_of_neg_of_neg

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.mul_pos_of_neg_of_neg_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_pos_of_neg_of_neg_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.mul_neg_of_neg_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_neg_of_neg_of_pos

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.mul_neg_of_neg_of_pos_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_neg_of_neg_of_pos_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.mul_lt_mul_of_pos_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_lt_mul_of_pos_right

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.mul_lt_mul_of_pos_right_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_lt_mul_of_pos_right_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.mul_lt_mul_of_neg_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_lt_mul_of_neg_right

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.mul_lt_mul_of_neg_right_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_lt_mul_of_neg_right_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.sq_pos_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sq_pos_of_ne_zero

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.sq_pos_of_ne_zero_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sq_pos_of_ne_zero_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.zero_lt_one_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zero_lt_one_real

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.inv_pos_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inv_pos_of_pos

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.inv_pos_of_pos_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inv_pos_of_pos_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.inv_lt_inv_of_pos_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inv_lt_inv_of_pos_of_lt

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.inv_lt_inv_of_pos_of_lt_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inv_lt_inv_of_pos_of_lt_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1
