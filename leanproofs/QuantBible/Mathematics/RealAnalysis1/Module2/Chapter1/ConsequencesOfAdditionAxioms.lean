-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 1 - Basic Properties of Real Numbers
# Target: Proposition: Consequences of the Addition Axioms
# Markdown Proof: [[Proof of Consequences of Addition Axioms]]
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
Establishes that the additive neutral element of `ℝ` is unique.
-/
theorem additive_identity_unique
    (z₁ z₂ : ℝ)
    (h_id₁ : ∀ x : ℝ, x + z₁ = x ∧ z₁ + x = x)
    (h_id₂ : ∀ x : ℝ, x + z₂ = x ∧ z₂ + x = x) :
    z₁ = z₂ := by
  -- Milestone 1: Apply the additive identity property of `z₂` to `z₁`.
  have h₁ : z₁ + z₂ = z₁ := (h_id₂ z₁).1
  -- Milestone 2: Apply the additive identity property of `z₁` to `z₂`.
  have h₂ : z₂ + z₁ = z₂ := (h_id₁ z₂).1
  -- Milestone 3: Combine via commutativity of addition.
  calc
    z₁ = z₁ + z₂ := h₁.symm
    _ = z₂ + z₁ := add_comm z₁ z₂
    _ = z₂ := h₂

/--
Certifies that the premises of `additive_identity_unique` are jointly satisfiable.
-/
lemma additive_identity_unique_witness :
    ∃ z₁ z₂ : ℝ,
      (∀ x : ℝ, x + z₁ = x ∧ z₁ + x = x) ∧
      (∀ x : ℝ, x + z₂ = x ∧ z₂ + x = x) := by
  refine ⟨0, 0, ?_, ?_⟩
  · intro x
    exact ⟨add_zero x, zero_add x⟩
  · intro x
    exact ⟨add_zero x, zero_add x⟩

end Proposition1

section Proposition2

/--
Establishes that for every real number `x`, the additive inverse of `x` is unique.
-/
theorem additive_inverse_unique
    (x x₁ x₂ : ℝ)
    (h_inv₁ : x + x₁ = 0 ∧ x₁ + x = 0)
    (h_inv₂ : x + x₂ = 0 ∧ x₂ + x = 0) :
    x₁ = x₂ := by
  -- Milestone 1: Apply additive identity, inverse properties, and associativity.
  calc
    x₁ = x₁ + 0 := (add_zero x₁).symm
    _ = x₁ + (x + x₂) := by rw [h_inv₂.1]
    _ = (x₁ + x) + x₂ := (add_assoc x₁ x x₂).symm
    _ = 0 + x₂ := by rw [h_inv₁.2]
    _ = x₂ := zero_add x₂

/--
Certifies that the premises of `additive_inverse_unique` are jointly satisfiable
by a non-zero real number.
-/
lemma additive_inverse_unique_witness :
    ∃ x x₁ x₂ : ℝ,
      x ≠ 0 ∧
      (x + x₁ = 0 ∧ x₁ + x = 0) ∧
      (x + x₂ = 0 ∧ x₂ + x = 0) := by
  refine ⟨1, -1, -1, one_ne_zero, ?_, ?_⟩
  · exact ⟨add_neg_cancel (1 : ℝ), neg_add_cancel (1 : ℝ)⟩
  · exact ⟨add_neg_cancel (1 : ℝ), neg_add_cancel (1 : ℝ)⟩

end Proposition2

section Proposition3

/--
Establishes that for any `a, b : ℝ`, the linear equation `a + x = b` has the unique
solution `x = b + (-a)`.
-/
theorem linear_add_equation_unique_solution
    (a b : ℝ) :
    (a + (b + (-a)) = b) ∧ (∀ x : ℝ, a + x = b → x = b + (-a)) := by
  constructor
  · -- Milestone 1 (Existence): Verify that `b + (-a)` satisfies `a + x = b`.
    calc
      a + (b + (-a)) = a + ((-a) + b) := by rw [add_comm b (-a)]
      _ = (a + (-a)) + b := (add_assoc a (-a) b).symm
      _ = 0 + b := by rw [add_neg_cancel a]
      _ = b := zero_add b
  · -- Milestone 2 (Uniqueness): Add `-a` to both sides of `a + x = b`.
    intro x h_eq
    have h_add : (a + x) + (-a) = b + (-a) := congrArg (· + (-a)) h_eq
    calc
      x = x + 0 := (add_zero x).symm
      _ = x + (a + (-a)) := by rw [add_neg_cancel a]
      _ = (x + a) + (-a) := (add_assoc x a (-a)).symm
      _ = (a + x) + (-a) := by rw [add_comm x a]
      _ = b + (-a) := h_add

-- Exemption: `linear_add_equation_unique_solution` quantifies exclusively over the canonical
-- type `ℝ` without custom `Prop` premises (General Conventions, Verification Section 3, Exemption 2).

end Proposition3

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.additive_identity_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms additive_identity_unique

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.additive_identity_unique_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms additive_identity_unique_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.additive_inverse_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms additive_inverse_unique

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.additive_inverse_unique_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms additive_inverse_unique_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.linear_add_equation_unique_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linear_add_equation_unique_solution

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1
