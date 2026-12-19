-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.ConsequencesOfAdditionAxioms

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 1 - Basic Properties of Real Numbers
# Target: Proposition: Consequences of the Connection Axiom
# Markdown Proof: [[Proof of the Consequences of Connection Axioms]]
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
Establishes that multiplication of any real number by zero yields zero on both sides.
-/
theorem mul_zero_eq_zero
    (x : ℝ) :
    x * 0 = 0 ∧ 0 * x = 0 := by
  -- Milestone 1: Expand `x * 0` using `0 + 0 = 0` and distributivity.
  have h_expand : x * 0 = x * 0 + x * 0 := by
    calc
      x * 0 = x * (0 + 0) := by rw [add_zero]
      _ = (0 + 0) * x := mul_comm x (0 + 0)
      _ = 0 * x + 0 * x := add_mul 0 0 x
      _ = x * 0 + x * 0 := by rw [mul_comm 0 x]
  -- Milestone 2: Add `-(x * 0)` to both sides and simplify via associativity and inverses.
  have h_right : x * 0 = 0 := by
    have h_add : x * 0 + (-(x * 0)) = (x * 0 + x * 0) + (-(x * 0)) :=
      congrArg (· + (-(x * 0))) h_expand
    calc
      x * 0 = x * 0 + 0 := (add_zero (x * 0)).symm
      _ = x * 0 + (x * 0 + (-(x * 0))) := by rw [add_neg_cancel (x * 0)]
      _ = (x * 0 + x * 0) + (-(x * 0)) := (add_assoc (x * 0) (x * 0) (-(x * 0))).symm
      _ = x * 0 + (-(x * 0)) := h_add.symm
      _ = 0 := add_neg_cancel (x * 0)
  -- Milestone 3: Apply commutativity of multiplication for the left-hand product.
  have h_left : 0 * x = 0 := by
    calc
      0 * x = x * 0 := mul_comm 0 x
      _ = 0 := h_right
  exact ⟨h_right, h_left⟩

-- Exemption: `mul_zero_eq_zero` quantifies exclusively over `ℝ` without custom `Prop` premises.

end Proposition1

section Proposition2

/--
Establishes the zero-product property in `ℝ`: if `x * y = 0`, then `x = 0` or `y = 0`.
-/
theorem mul_eq_zero_imp_or
    (x y : ℝ)
    (h_prod : x * y = 0) :
    x = 0 ∨ y = 0 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    -- Milestone 1: Multiply `x * y = 0` on the left by `x⁻¹` and apply Proposition 1.
    have h_inv_prod : x⁻¹ * (x * y) = 0 := by
      calc
        x⁻¹ * (x * y) = x⁻¹ * 0 := congrArg (x⁻¹ * ·) h_prod
        _ = 0 := (mul_zero_eq_zero x⁻¹).1
    -- Milestone 2: Reassociate and cancel `x⁻¹ * x = 1` using `hx : x ≠ 0`.
    calc
      y = 1 * y := (one_mul y).symm
      _ = (x⁻¹ * x) * y := by rw [inv_mul_cancel₀ hx]
      _ = x⁻¹ * (x * y) := mul_assoc x⁻¹ x y
      _ = 0 := h_inv_prod

/--
Certifies that the premise of `mul_eq_zero_imp_or` is satisfiable with one non-zero factor.
-/
lemma mul_eq_zero_imp_or_witness :
    ∃ x y : ℝ, x * y = 0 ∧ y ≠ 0 := by
  exact ⟨0, 2, by norm_num, by norm_num⟩

end Proposition2

section Proposition3

/--
Establishes that the additive inverse of any real number `x` equals `(-1) * x`.
-/
theorem neg_eq_neg_one_mul
    (x : ℝ) :
    -x = (-1 : ℝ) * x := by
  -- Milestone 1: Show that `x + (-1) * x = 0`.
  have h_sum_right : x + (-1 : ℝ) * x = 0 := by
    calc
      x + (-1 : ℝ) * x = 1 * x + (-1 : ℝ) * x := by rw [one_mul x]
      _ = (1 + (-1 : ℝ)) * x := (add_mul 1 (-1) x).symm
      _ = 0 * x := by rw [add_neg_cancel (1 : ℝ)]
      _ = 0 := (mul_zero_eq_zero x).2
  have h_sum_left : (-1 : ℝ) * x + x = 0 := by
    rw [add_comm]
    exact h_sum_right
  -- Milestone 2: Conclude by uniqueness of the additive inverse.
  exact additive_inverse_unique x (-x) ((-1 : ℝ) * x)
    ⟨add_neg_cancel x, neg_add_cancel x⟩
    ⟨h_sum_right, h_sum_left⟩

-- Exemption: `neg_eq_neg_one_mul` quantifies exclusively over `ℝ` without custom `Prop` premises.

end Proposition3

section Proposition4

/--
Establishes that `(-1) * (-x) = x` for every real number `x`.
-/
theorem neg_one_mul_neg
    (x : ℝ) :
    (-1 : ℝ) * (-x) = x := by
  -- Milestone 1: Express `-(-x)` as `(-1) * (-x)` via Proposition 3.
  have h_scale : -(-x) = (-1 : ℝ) * (-x) := neg_eq_neg_one_mul (-x)
  -- Milestone 2: Establish the involution `-(-x) = x` via uniqueness of additive inverses.
  have h_invol : -(-x) = x :=
    additive_inverse_unique (-x) (-(-x)) x
      ⟨add_neg_cancel (-x), neg_add_cancel (-x)⟩
      ⟨neg_add_cancel x, add_neg_cancel x⟩
  -- Milestone 3: Combine both identities.
  calc
    (-1 : ℝ) * (-x) = -(-x) := h_scale.symm
    _ = x := h_invol

-- Exemption: `neg_one_mul_neg` quantifies exclusively over `ℝ` without custom `Prop` premises.

end Proposition4

section Proposition5

/--
Establishes the sign rules `(-x) * y = -(x * y)` and `(-x) * (-y) = x * y` for all `x, y : ℝ`.
-/
theorem neg_mul_and_neg_mul_neg
    (x y : ℝ) :
    (-x) * y = -(x * y) ∧ (-x) * (-y) = x * y := by
  constructor
  · -- Milestone 1: Derive `(-x) * y = -(x * y)` from Proposition 3 and associativity.
    calc
      (-x) * y = ((-1 : ℝ) * x) * y := by rw [neg_eq_neg_one_mul x]
      _ = (-1 : ℝ) * (x * y) := mul_assoc (-1 : ℝ) x y
      _ = -(x * y) := (neg_eq_neg_one_mul (x * y)).symm
  · -- Milestone 2: Derive `(-x) * (-y) = x * y` from Propositions 3 and 4.
    have h_neg_one_sq : (-1 : ℝ) * (-1 : ℝ) = 1 := neg_one_mul_neg 1
    calc
      (-x) * (-y) = ((-1 : ℝ) * x) * ((-1 : ℝ) * y) := by
        rw [neg_eq_neg_one_mul x, neg_eq_neg_one_mul y]
      _ = ((-1 : ℝ) * (-1 : ℝ)) * (x * y) := by
        calc
          ((-1 : ℝ) * x) * ((-1 : ℝ) * y)
              = (-1 : ℝ) * (x * ((-1 : ℝ) * y)) := mul_assoc (-1 : ℝ) x ((-1 : ℝ) * y)
          _ = (-1 : ℝ) * ((x * (-1 : ℝ)) * y) := by rw [mul_assoc x (-1 : ℝ) y]
          _ = (-1 : ℝ) * (((-1 : ℝ) * x) * y) := by rw [mul_comm x (-1 : ℝ)]
          _ = (-1 : ℝ) * ((-1 : ℝ) * (x * y)) := by rw [mul_assoc (-1 : ℝ) x y]
          _ = ((-1 : ℝ) * (-1 : ℝ)) * (x * y) := (mul_assoc (-1 : ℝ) (-1 : ℝ) (x * y)).symm
      _ = 1 * (x * y) := by rw [h_neg_one_sq]
      _ = x * y := one_mul (x * y)

-- Exemption: `neg_mul_and_neg_mul_neg` quantifies exclusively over `ℝ` without custom `Prop` premises.

end Proposition5

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.mul_zero_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_zero_eq_zero

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.mul_eq_zero_imp_or' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_eq_zero_imp_or

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.mul_eq_zero_imp_or_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_eq_zero_imp_or_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.neg_eq_neg_one_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms neg_eq_neg_one_mul

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.neg_one_mul_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms neg_one_mul_neg

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.neg_mul_and_neg_mul_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms neg_mul_and_neg_mul_neg

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1
