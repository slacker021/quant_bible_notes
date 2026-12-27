-- Zone 1: Targeted Imports
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.ComputeDegree

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 4 - Polynomials / Chapter 1
# Target: Degree Arithmetic and Integral-Domain Property of Polynomials
# Markdown Proof: [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 4 (978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from ℝ and ℂ to an arbitrary field `F` via Mathlib's canonical `Polynomial F`
  and `Polynomial.degree : Polynomial F → WithBot ℕ` (where `⊥` represents `-∞`).
  Additional Lean-only technical typeclasses: `[Field F]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1

open Polynomial

variable {F : Type*} [Field F]

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

section ScalingProperty

/--
Item 1a (Zero Scalar): Scaling any polynomial by `0` yields degree `⊥` (`-∞`).
-/
theorem degree_smul_zero (p : Polynomial F) :
    ((0 : F) • p).degree = ⊥ := by
  have h_zero : (0 : F) • p = 0 := zero_smul F p
  rw [h_zero, degree_zero]

/--
Item 1b (Nonzero Scalar): Scaling a polynomial by a nonzero scalar preserves its degree.
-/
theorem degree_smul_ne_zero
    (a : F)
    (p : Polynomial F)
    (h_a : a ≠ 0) :
    (a • p).degree = p.degree := by
  by_cases h_p : p = 0
  · subst h_p
    rw [smul_zero]
  · rw [Polynomial.smul_eq_C_mul, Polynomial.degree_C_mul h_a]

end ScalingProperty

section SumDegreeBound

/--
Item 2a (Sum Degree Bound): The degree of a sum of polynomials is at most the maximum
of their individual degrees.
-/
theorem degree_add_le_max (p q : Polynomial F) :
    (p + q).degree ≤ max p.degree q.degree := by
  exact Polynomial.degree_add_le p q

/--
Item 2b (Strict Degree Equality): When two polynomials have distinct degrees, the degree
of their sum equals the maximum of their individual degrees.
-/
theorem degree_add_eq_max_of_ne
    (p q : Polynomial F)
    (h_ne : p.degree ≠ q.degree) :
    (p + q).degree = max p.degree q.degree := by
  rcases lt_or_gt_of_ne h_ne with h_lt | h_gt
  · have h_eq : (q + p).degree = q.degree := Polynomial.degree_add_eq_left_of_degree_lt h_lt
    rw [add_comm, h_eq, max_eq_right (le_of_lt h_lt)]
  · have h_eq : (p + q).degree = p.degree := Polynomial.degree_add_eq_left_of_degree_lt h_gt
    rw [h_eq, max_eq_left (le_of_lt h_gt)]

end SumDegreeBound

section ProductAndIntegralDomain

/--
Item 3 (Product Additivity): For polynomials over a field, the degree of a product equals
the sum of the degrees in `WithBot ℕ`.
-/
theorem degree_mul_eq_add (p q : Polynomial F) :
    (p * q).degree = p.degree + q.degree := by
  exact Polynomial.degree_mul

/--
Item 4 (Integral-Domain Property): A product of polynomials over a field is zero if and
only if at least one factor is zero.
-/
theorem mul_eq_zero_iff_eq_zero_or_eq_zero (p q : Polynomial F) :
    p * q = 0 ↔ p = 0 ∨ q = 0 := by
  constructor
  · intro h_mul
    by_contra h_neither
    push Not at h_neither
    have h_p_ne : p ≠ 0 := h_neither.1
    have h_q_ne : q ≠ 0 := h_neither.2
    have h_deg_mul : (p * q).degree = p.degree + q.degree := degree_mul_eq_add p q
    have h_deg_bot : (p * q).degree = ⊥ := by rw [h_mul, degree_zero]
    rw [h_deg_bot] at h_deg_mul
    have h_p_deg : p.degree ≠ ⊥ := mt degree_eq_bot.mp h_p_ne
    have h_q_deg : q.degree ≠ ⊥ := mt degree_eq_bot.mp h_q_ne
    exact WithBot.add_ne_bot.mpr ⟨h_p_deg, h_q_deg⟩ h_deg_mul.symm
  · intro h_or
    rcases h_or with h_p | h_q
    · rw [h_p, zero_mul]
    · rw [h_q, mul_zero]

end ProductAndIntegralDomain

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the degree arithmetic and integral-domain theorems are jointly instantiated
by the non-degenerate witness `p(X) = 1 + X^2`, `q(X) = X^3 - X`, and `a = 2` over `ℚ`.
-/
lemma degree_arithmetic_integral_domain_witness :
    ∃ (p q : Polynomial ℚ) (a : ℚ),
      a ≠ 0 ∧
      p.degree = (2 : ℕ) ∧
      q.degree = (3 : ℕ) ∧
      p.degree ≠ q.degree ∧
      (a • p).degree = (2 : ℕ) ∧
      (p + q).degree = (3 : ℕ) ∧
      (p * q).degree = (5 : ℕ) ∧
      p * q ≠ 0 := by
  refine ⟨1 + X ^ 2, X ^ 3 - X, 2, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · compute_degree!
  · compute_degree!
  · have hp : (1 + X ^ 2 : Polynomial ℚ).degree = (2 : ℕ) := by compute_degree!
    have hq : (X ^ 3 - X : Polynomial ℚ).degree = (3 : ℕ) := by compute_degree!
    rw [hp, hq]
    decide
  · have h_smul := degree_smul_ne_zero (2 : ℚ) (1 + X ^ 2) (by norm_num)
    rw [h_smul]
    compute_degree!
  · have hp : (1 + X ^ 2 : Polynomial ℚ).degree = (2 : ℕ) := by compute_degree!
    have hq : (X ^ 3 - X : Polynomial ℚ).degree = (3 : ℕ) := by compute_degree!
    have h_ne : (1 + X ^ 2 : Polynomial ℚ).degree ≠ (X ^ 3 - X : Polynomial ℚ).degree := by
      rw [hp, hq]; decide
    rw [degree_add_eq_max_of_ne _ _ h_ne, hp, hq]
    decide
  · rw [degree_mul_eq_add]
    have hp : (1 + X ^ 2 : Polynomial ℚ).degree = (2 : ℕ) := by compute_degree!
    have hq : (X ^ 3 - X : Polynomial ℚ).degree = (3 : ℕ) := by compute_degree!
    rw [hp, hq]
    rfl
  · intro h_zero
    have h_deg : ((1 + X ^ 2) * (X ^ 3 - X) : Polynomial ℚ).degree = (5 : ℕ) := by
      rw [degree_mul_eq_add]
      have hp : (1 + X ^ 2 : Polynomial ℚ).degree = (2 : ℕ) := by compute_degree!
      have hq : (X ^ 3 - X : Polynomial ℚ).degree = (3 : ℕ) := by compute_degree!
      rw [hp, hq]; rfl
    rw [h_zero, degree_zero] at h_deg
    exact absurd h_deg (by decide)

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.degree_smul_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms degree_smul_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.degree_smul_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms degree_smul_ne_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.degree_add_le_max' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms degree_add_le_max

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.degree_add_eq_max_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms degree_add_eq_max_of_ne

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.degree_mul_eq_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms degree_mul_eq_add

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.mul_eq_zero_iff_eq_zero_or_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_eq_zero_iff_eq_zero_or_eq_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.degree_arithmetic_integral_domain_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms degree_arithmetic_integral_domain_witness

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1
