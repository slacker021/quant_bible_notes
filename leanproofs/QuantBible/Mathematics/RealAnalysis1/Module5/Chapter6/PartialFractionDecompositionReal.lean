-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 6 - Primitives
# Target: Partial Fraction Decomposition Theorem over the Real Field
# Markdown Proof: [[Proof of Partial Fraction Decomposition Theorem over the Real Field]]
# Primary Source: Standard Real Analysis (Module 5, Ch. 6, Partial Fraction Decomposition)
# Signature Fidelity Note: Formalizes the core algebraic backbone — Bézout coprime splitting
  with strict degree bounds (`bezout_coprime_split`) and the concrete linear/quadratic
  decomposition witness for `1 / ((x - 1) * (x^2 + 1))`.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.PartialFractionDecompositionReal

open Polynomial

-- Zone 3: Definitions
/-- A polynomial fraction `P / Q` over `ℝ` is proper if `deg(P) < deg(Q)`. -/
def IsProperFraction (P Q : Polynomial ℝ) : Prop :=
  P.degree < Q.degree

/-- Polynomial form of a coprime partial fraction splitting `P = P₁ * Q₂ + P₂ * Q₁`
with strict degree bounds `deg(P₁) < deg(Q₁)` and `deg(P₂) < deg(Q₂)`. -/
def IsCoprimeSplitting (P Q₁ Q₂ P₁ P₂ : Polynomial ℝ) : Prop :=
  P = P₁ * Q₂ + P₂ * Q₁ ∧ P₁.degree < Q₁.degree ∧ P₂.degree < Q₂.degree

-- Zone 4: Helper Lemmas
/-- Multiplying a polynomial of strictly smaller degree by a nonzero polynomial preserves
the strict degree inequality. -/
private lemma degree_mul_lt_degree_mul_right {A B C : Polynomial ℝ}
    (hAB : A.degree < B.degree) (hC : C ≠ 0) :
    (A * C).degree < (B * C).degree := by
  have hCdeg : C.degree ≠ ⊥ := by simpa [degree_eq_bot] using hC
  by_cases hA : A = 0
  · subst hA
    simp only [zero_mul, degree_zero]
    have hB : B ≠ 0 := by
      intro hB0
      rw [hB0, degree_zero] at hAB
      exact lt_irrefl ⊥ hAB
    have hBdeg : B.degree ≠ ⊥ := by simpa [degree_eq_bot] using hB
    rw [degree_mul]
    exact WithBot.bot_lt_iff_ne_bot.mpr (WithBot.add_ne_bot.mpr ⟨hBdeg, hCdeg⟩)
  · rw [degree_mul, degree_mul]
    exact WithBot.add_lt_add_right hCdeg hAB

-- Zone 5: Primary Target Theorems
/--
**Bézout Coprime Splitting (Proposition 1).**
Let `Q₁, Q₂ ∈ ℝ[x]` be nonzero coprime polynomials and let `P ∈ ℝ[x]` satisfy
`deg(P) < deg(Q₁ * Q₂)`. Then there exist `P₁, P₂ ∈ ℝ[x]` such that
`P = P₁ * Q₂ + P₂ * Q₁` with `deg(P₁) < deg(Q₁)` and `deg(P₂) < deg(Q₂)`.
-/
theorem bezout_coprime_split
    (P Q₁ Q₂ : Polynomial ℝ)
    (hcop : IsCoprime Q₁ Q₂)
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0)
    (hdeg : IsProperFraction P (Q₁ * Q₂)) :
    ∃ P₁ P₂ : Polynomial ℝ, IsCoprimeSplitting P Q₁ Q₂ P₁ P₂ := by
  obtain ⟨A, B, hAB⟩ := hcop
  -- Euclidean division of `P * B` by `Q₁` and `P * A` by `Q₂`
  let S₁ : Polynomial ℝ := (P * B) / Q₁
  let P₁ : Polynomial ℝ := (P * B) % Q₁
  let S₂ : Polynomial ℝ := (P * A) / Q₂
  let P₂ : Polynomial ℝ := (P * A) % Q₂
  have hdiv₁ : Q₁ * S₁ + P₁ = P * B := EuclideanDomain.div_add_mod (P * B) Q₁
  have hdiv₂ : Q₂ * S₂ + P₂ = P * A := EuclideanDomain.div_add_mod (P * A) Q₂
  have hdeg₁ : P₁.degree < Q₁.degree := EuclideanDomain.mod_lt (P * B) hQ₁
  have hdeg₂ : P₂.degree < Q₂.degree := EuclideanDomain.mod_lt (P * A) hQ₂
  -- Combine Bézout identity with the two Euclidean divisions
  have hcomb : (S₁ + S₂) * (Q₁ * Q₂) = P - P₁ * Q₂ - P₂ * Q₁ := by
    have hP : P = (P * B) * Q₂ + (P * A) * Q₁ := by
      calc P = P * 1 := (mul_one P).symm
        _ = P * (A * Q₁ + B * Q₂) := by rw [← hAB]
        _ = (P * B) * Q₂ + (P * A) * Q₁ := by ring
    rw [hP, ← hdiv₁, ← hdiv₂]
    ring
  -- Show `S₁ + S₂ = 0` by degree comparison
  have hS : S₁ + S₂ = 0 := by
    by_contra hne
    have hdeg_P₁Q₂ : (P₁ * Q₂).degree < (Q₁ * Q₂).degree :=
      degree_mul_lt_degree_mul_right hdeg₁ hQ₂
    have hdeg_P₂Q₁ : (P₂ * Q₁).degree < (Q₁ * Q₂).degree := by
      simpa [mul_comm Q₂ Q₁] using degree_mul_lt_degree_mul_right hdeg₂ hQ₁
    have hdeg_sub1 : (P - P₁ * Q₂).degree < (Q₁ * Q₂).degree :=
      lt_of_le_of_lt (degree_sub_le P (P₁ * Q₂)) (max_lt hdeg hdeg_P₁Q₂)
    have hdeg_rhs : (P - P₁ * Q₂ - P₂ * Q₁).degree < (Q₁ * Q₂).degree :=
      lt_of_le_of_lt (degree_sub_le (P - P₁ * Q₂) (P₂ * Q₁)) (max_lt hdeg_sub1 hdeg_P₂Q₁)
    rw [← hcomb] at hdeg_rhs
    have hdeg_S_nonneg : (0 : WithBot ℕ) ≤ (S₁ + S₂).degree := by
      rw [degree_eq_natDegree hne]
      exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
    have hdeg_lhs_ge : (Q₁ * Q₂).degree ≤ ((S₁ + S₂) * (Q₁ * Q₂)).degree := by
      have hmul : ((S₁ + S₂) * (Q₁ * Q₂)).degree = (S₁ + S₂).degree + (Q₁ * Q₂).degree :=
        degree_mul
      rw [hmul]
      calc (Q₁ * Q₂).degree = 0 + (Q₁ * Q₂).degree := (zero_add _).symm
        _ ≤ (S₁ + S₂).degree + (Q₁ * Q₂).degree := add_le_add_left hdeg_S_nonneg _
    exact not_lt_of_ge hdeg_lhs_ge hdeg_rhs
  refine ⟨P₁, P₂, ?_, hdeg₁, hdeg₂⟩
  have hzero : P - P₁ * Q₂ - P₂ * Q₁ = 0 := by
    rw [← hcomb, hS, zero_mul]
  calc P = (P - P₁ * Q₂ - P₂ * Q₁) + (P₁ * Q₂ + P₂ * Q₁) := by ring
    _ = 0 + (P₁ * Q₂ + P₂ * Q₁) := by rw [hzero]
    _ = P₁ * Q₂ + P₂ * Q₁ := zero_add _

/-- Pointwise rational-function form of Bézout coprime splitting for any `x : ℝ`
with `Q₁(x) ≠ 0` and `Q₂(x) ≠ 0`. -/
theorem bezout_coprime_split_eval
    (P Q₁ Q₂ : Polynomial ℝ)
    (hcop : IsCoprime Q₁ Q₂)
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0)
    (hdeg : IsProperFraction P (Q₁ * Q₂)) :
    ∃ P₁ P₂ : Polynomial ℝ,
      P₁.degree < Q₁.degree ∧ P₂.degree < Q₂.degree ∧
      ∀ x : ℝ, Q₁.eval x ≠ 0 → Q₂.eval x ≠ 0 →
        P.eval x / (Q₁.eval x * Q₂.eval x) =
          P₁.eval x / Q₁.eval x + P₂.eval x / Q₂.eval x := by
  obtain ⟨P₁, P₂, hsplit, hdeg₁, hdeg₂⟩ := bezout_coprime_split P Q₁ Q₂ hcop hQ₁ hQ₂ hdeg
  refine ⟨P₁, P₂, hdeg₁, hdeg₂, fun x hx₁ hx₂ => ?_⟩
  have heval : P.eval x = P₁.eval x * Q₂.eval x + P₂.eval x * Q₁.eval x := by
    have := congrArg (Polynomial.eval x) hsplit
    simpa [eval_add, eval_mul] using this
  rw [heval]
  field_simp [hx₁, hx₂]

-- Zone 6: Concrete Non-Vacuity Witnesses (Linear and Irreducible Quadratic Factors)
/-- Explicit Bézout coprimality witness for `x - 1` and `x^2 + 1` in `ℝ[x]`. -/
theorem isCoprime_linear_quadratic_witness :
    IsCoprime (X - C (1 : ℝ)) (X ^ 2 + 1 : Polynomial ℝ) := by
  refine ⟨C (-(1 / 2 : ℝ)) * X - C (1 / 2 : ℝ), C (1 / 2 : ℝ), ?_⟩
  have h1 : (C (-(1 / 2 : ℝ)) * X - C (1 / 2 : ℝ)) * (X - C (1 : ℝ)) =
      C (-(1 / 2 : ℝ)) * X ^ 2 + C (1 / 2 : ℝ) := by
    rw [map_one, sub_mul, mul_sub, mul_sub, mul_one, mul_one]
    simp only [map_neg, neg_mul, mul_assoc, ← sq]
    ring
  rw [h1]
  have h2 : C (-(1 / 2 : ℝ)) * X ^ 2 + C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * (X ^ 2 + 1) =
      (C (-(1 / 2 : ℝ)) + C (1 / 2 : ℝ)) * X ^ 2 + (C (1 / 2 : ℝ) + C (1 / 2 : ℝ)) := by ring
  rw [h2, ← map_add, ← map_add]
  norm_num

/-- Concrete polynomial partial fraction identity for `1 / ((x - 1) * (x^2 + 1))`. -/
theorem partial_fraction_concrete_witness_poly :
    (1 : Polynomial ℝ) =
      C (1 / 2 : ℝ) * (X ^ 2 + 1) +
        (C (-(1 / 2 : ℝ)) * X - C (1 / 2 : ℝ)) * (X - C (1 : ℝ)) := by
  have h1 : (C (-(1 / 2 : ℝ)) * X - C (1 / 2 : ℝ)) * (X - C (1 : ℝ)) =
      C (-(1 / 2 : ℝ)) * X ^ 2 + C (1 / 2 : ℝ) := by
    rw [map_one, sub_mul, mul_sub, mul_sub, mul_one, mul_one]
    simp only [map_neg, neg_mul, mul_assoc, ← sq]
    ring
  rw [h1]
  have h2 : C (1 / 2 : ℝ) * (X ^ 2 + 1) + (C (-(1 / 2 : ℝ)) * X ^ 2 + C (1 / 2 : ℝ)) =
      (C (1 / 2 : ℝ) + C (-(1 / 2 : ℝ))) * X ^ 2 + (C (1 / 2 : ℝ) + C (1 / 2 : ℝ)) := by ring
  rw [h2, ← map_add, ← map_add]
  norm_num

/-- Concrete real rational identity:
`1 / ((x - 1) * (x^2 + 1)) = (1/2) / (x - 1) + (-(1/2)*x - 1/2) / (x^2 + 1)` for `x ≠ 1`. -/
theorem partial_fraction_concrete_witness_eval (x : ℝ) (hx : x ≠ 1) :
    (1 : ℝ) / ((x - 1) * (x ^ 2 + 1)) =
      (1 / 2 : ℝ) / (x - 1) + (-(1 / 2 : ℝ) * x - 1 / 2) / (x ^ 2 + 1) := by
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have hx2 : x ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hx1, hx2]
  ring

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.PartialFractionDecompositionReal.bezout_coprime_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bezout_coprime_split

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.PartialFractionDecompositionReal.partial_fraction_concrete_witness_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partial_fraction_concrete_witness_eval

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.PartialFractionDecompositionReal
