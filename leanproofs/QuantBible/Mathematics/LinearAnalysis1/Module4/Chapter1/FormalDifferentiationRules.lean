-- Zone 1: Targeted Imports
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 4 - Polynomials, Chapter 1
# Target: Linearity and Product Rule for Formal Polynomial Differentiation
# Markdown Proof: [[Proof of Linearity and Product Rule for Formal Polynomial Differentiation]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 4
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: The Markdown proof states the result over `ℝ` or `ℂ`. This Lean
  formalization states the result more generally over an arbitrary `[Field F]`, which subsumes
  both `ℝ` and `ℂ`. Additional Lean-only technical typeclasses: `[Field F]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1

open Polynomial

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Establishes additivity of the formal polynomial differentiation operator over an arbitrary field.
-/
theorem formal_derivative_add
    {F : Type*} [Field F]
    (p q : Polynomial F) :
    derivative (p + q) = derivative p + derivative q := by
  exact map_add derivative p q

/--
Establishes scalar homogeneity of the formal polynomial differentiation operator over an arbitrary
field.
-/
theorem formal_derivative_smul
    {F : Type*} [Field F]
    (c : F)
    (p : Polynomial F) :
    derivative (c • p) = c • derivative p := by
  exact map_smul derivative c p

/--
Establishes the Leibniz product rule for the formal polynomial differentiation operator over an
arbitrary field.
-/
theorem formal_derivative_mul
    {F : Type*} [Field F]
    (p q : Polynomial F) :
    derivative (p * q) = derivative p * q + p * derivative q := by
  exact derivative_mul

/--
Establishes linearity (additivity and scalar homogeneity) and the Leibniz product rule for the
formal polynomial differentiation operator over an arbitrary field.
-/
theorem formal_differentiation_rules
    {F : Type*} [Field F]
    (p q : Polynomial F)
    (c : F) :
    derivative (p + q) = derivative p + derivative q ∧
    derivative (c • p) = c • derivative p ∧
    derivative (p * q) = derivative p * q + p * derivative q := by
  -- Milestone 1: Additivity of formal differentiation.
  have h_add : derivative (p + q) = derivative p + derivative q :=
    formal_derivative_add p q
  -- Milestone 2: Scalar homogeneity of formal differentiation.
  have h_smul : derivative (c • p) = c • derivative p :=
    formal_derivative_smul c p
  -- Milestone 3: Leibniz product rule for formal differentiation.
  have h_mul : derivative (p * q) = derivative p * q + p * derivative q :=
    formal_derivative_mul p q
  exact ⟨h_add, h_smul, h_mul⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Supplies the explicit non-degenerate witness `p(X) = X^2 + 1`, `q(X) = X^3`, and `c = 3` over `ℚ`,
verifying additivity, scalar homogeneity, the Leibniz product rule, and non-triviality
simultaneously.
-/
lemma formal_differentiation_witness :
    ∃ (p q : Polynomial ℚ) (c : ℚ),
      p ≠ 0 ∧
      q ≠ 0 ∧
      c ≠ 0 ∧
      derivative (p + q) = derivative p + derivative q ∧
      derivative (c • p) = c • derivative p ∧
      derivative (p * q) = derivative p * q + p * derivative q := by
  let p : Polynomial ℚ := X ^ 2 + 1
  let q : Polynomial ℚ := X ^ 3
  let c : ℚ := 3
  refine ⟨p, q, c, ?_, ?_, ?_, ?_⟩
  · intro h_zero
    have h_eval : Polynomial.eval 0 p = 0 := by rw [h_zero]; simp
    have h_one : Polynomial.eval 0 p = 1 := by simp [p]
    linarith
  · intro h_zero
    have h_eval : Polynomial.eval 1 q = 0 := by rw [h_zero]; simp
    have h_one : Polynomial.eval 1 q = 1 := by simp [q]
    linarith
  · norm_num [c]
  · exact formal_differentiation_rules p q c

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.formal_derivative_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms formal_derivative_add

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.formal_derivative_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms formal_derivative_smul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.formal_derivative_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms formal_derivative_mul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.formal_differentiation_rules' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms formal_differentiation_rules

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.formal_differentiation_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms formal_differentiation_witness

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1
