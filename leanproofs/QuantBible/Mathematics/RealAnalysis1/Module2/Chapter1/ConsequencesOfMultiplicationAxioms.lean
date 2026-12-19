-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 1 - Basic Properties of Real Numbers
# Target: Proposition: Consequences of the Multiplication Axioms
# Markdown Proof: [[Proof of Consequences of Multiplication Axioms]]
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
Establishes that the multiplicative identity element of `ℝ` is unique.
-/
theorem multiplicative_identity_unique
    (e₁ e₂ : ℝ)
    (h_ne₁ : e₁ ≠ 0)
    (h_ne₂ : e₂ ≠ 0)
    (h_id₁ : ∀ x : ℝ, x * e₁ = x ∧ e₁ * x = x)
    (h_id₂ : ∀ x : ℝ, x * e₂ = x ∧ e₂ * x = x) :
    e₁ = e₂ := by
  have _ := h_ne₁
  have _ := h_ne₂
  -- Milestone 1: Apply the multiplicative identity property of `e₂` to `e₁`.
  have h₁ : e₁ * e₂ = e₁ := (h_id₂ e₁).1
  -- Milestone 2: Apply the multiplicative identity property of `e₁` to `e₂`.
  have h₂ : e₂ * e₁ = e₂ := (h_id₁ e₂).1
  -- Milestone 3: Combine via commutativity of multiplication.
  calc
    e₁ = e₁ * e₂ := h₁.symm
    _ = e₂ * e₁ := mul_comm e₁ e₂
    _ = e₂ := h₂

/--
Certifies that the premises of `multiplicative_identity_unique` are jointly satisfiable.
-/
lemma multiplicative_identity_unique_witness :
    ∃ e₁ e₂ : ℝ,
      e₁ ≠ 0 ∧
      e₂ ≠ 0 ∧
      (∀ x : ℝ, x * e₁ = x ∧ e₁ * x = x) ∧
      (∀ x : ℝ, x * e₂ = x ∧ e₂ * x = x) := by
  refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_, ?_⟩
  · intro x
    exact ⟨mul_one x, one_mul x⟩
  · intro x
    exact ⟨mul_one x, one_mul x⟩

end Proposition1

section Proposition2

/--
Establishes that for every non-zero real number `x`, the multiplicative inverse
of `x` is unique.
-/
theorem multiplicative_inverse_unique
    (x x₁ x₂ : ℝ)
    (h_ne : x ≠ 0)
    (h_inv₁ : x * x₁ = 1 ∧ x₁ * x = 1)
    (h_inv₂ : x * x₂ = 1 ∧ x₂ * x = 1) :
    x₁ = x₂ := by
  have _ := h_ne
  -- Milestone 1: Apply multiplicative identity, inverse properties, and associativity.
  calc
    x₁ = x₁ * 1 := (mul_one x₁).symm
    _ = x₁ * (x * x₂) := by rw [h_inv₂.1]
    _ = (x₁ * x) * x₂ := (mul_assoc x₁ x x₂).symm
    _ = 1 * x₂ := by rw [h_inv₁.2]
    _ = x₂ := one_mul x₂

/--
Certifies that the premises of `multiplicative_inverse_unique` are jointly satisfiable
by a non-trivial real number distinct from `0` and `1`.
-/
lemma multiplicative_inverse_unique_witness :
    ∃ x x₁ x₂ : ℝ,
      x ≠ 0 ∧
      x ≠ 1 ∧
      (x * x₁ = 1 ∧ x₁ * x = 1) ∧
      (x * x₂ = 1 ∧ x₂ * x = 1) := by
  refine ⟨2, (2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, ?_, ?_⟩
  · exact ⟨mul_inv_cancel₀ (by norm_num), inv_mul_cancel₀ (by norm_num)⟩
  · exact ⟨mul_inv_cancel₀ (by norm_num), inv_mul_cancel₀ (by norm_num)⟩

end Proposition2

section Proposition3

/--
Establishes that for any non-zero `a : ℝ` and any `b : ℝ`, the linear equation
`a * x = b` has the unique solution `x = b * a⁻¹`.
-/
theorem linear_mul_equation_unique_solution
    (a b : ℝ)
    (h_ne : a ≠ 0) :
    (a * (b * a⁻¹) = b) ∧ (∀ x : ℝ, a * x = b → x = b * a⁻¹) := by
  constructor
  · -- Milestone 1 (Existence): Verify that `b * a⁻¹` satisfies `a * x = b`.
    calc
      a * (b * a⁻¹) = a * (a⁻¹ * b) := by rw [mul_comm b a⁻¹]
      _ = (a * a⁻¹) * b := (mul_assoc a a⁻¹ b).symm
      _ = 1 * b := by rw [mul_inv_cancel₀ h_ne]
      _ = b := one_mul b
  · -- Milestone 2 (Uniqueness): Multiply both sides of `a * x = b` by `a⁻¹`.
    intro x h_eq
    have h_mul : a⁻¹ * (a * x) = a⁻¹ * b := congrArg (a⁻¹ * ·) h_eq
    calc
      x = 1 * x := (one_mul x).symm
      _ = (a⁻¹ * a) * x := by rw [inv_mul_cancel₀ h_ne]
      _ = a⁻¹ * (a * x) := mul_assoc a⁻¹ a x
      _ = a⁻¹ * b := h_mul
      _ = b * a⁻¹ := mul_comm a⁻¹ b

/--
Certifies that the premises of `linear_mul_equation_unique_solution` are jointly
satisfiable by non-trivial parameters.
-/
lemma linear_mul_equation_unique_solution_witness :
    ∃ a b : ℝ, a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 := by
  exact ⟨2, 3, by norm_num, by norm_num, by norm_num⟩

end Proposition3

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.multiplicative_identity_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms multiplicative_identity_unique

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.multiplicative_identity_unique_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms multiplicative_identity_unique_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.multiplicative_inverse_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms multiplicative_inverse_unique

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.multiplicative_inverse_unique_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms multiplicative_inverse_unique_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.linear_mul_equation_unique_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linear_mul_equation_unique_solution

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.linear_mul_equation_unique_solution_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linear_mul_equation_unique_solution_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1
