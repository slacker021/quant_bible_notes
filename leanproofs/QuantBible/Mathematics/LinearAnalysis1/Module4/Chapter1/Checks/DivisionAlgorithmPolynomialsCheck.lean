import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.DivisionAlgorithmPolynomials

/-!
# Audit File for: DivisionAlgorithmPolynomials
# Markdown Proof: [[Proof of the Division Algorithm for Polynomials]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample (dropping `r.degree < s.degree`
  destroys uniqueness of quotient and remainder) and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks

open Polynomial

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `r.degree < s.degree` from `division_algorithm_polynomials` and exhibits
-- two distinct quotient-remainder pairs for `p = X^3 + 1` and `s = X^2 + 1` over `ℚ`.
/--
Demonstrates that omitting the degree bound `r.degree < s.degree` destroys uniqueness
in the polynomial division algorithm: for `p(X) = X^3 + 1` and `s(X) = X^2 + 1` over `ℚ`,
both `(X, 1 - X)` and `(0, X^3 + 1)` satisfy `p = s * q + r`.
-/
lemma drop_degree_bound_nonunique_counterexample :
    ∃ (p s q₁ r₁ q₂ r₂ : Polynomial ℚ),
      s ≠ 0 ∧
      p = s * q₁ + r₁ ∧
      p = s * q₂ + r₂ ∧
      (q₁, r₁) ≠ (q₂, r₂) := by
  refine ⟨X ^ 3 + 1, X ^ 2 + 1, X, 1 - X, 0, X ^ 3 + 1, ?_, ?_, ?_, ?_⟩
  · intro h_zero
    have h_deg : (X ^ 2 + 1 : Polynomial ℚ).degree = (2 : ℕ) := by compute_degree!
    rw [h_zero, Polynomial.degree_zero] at h_deg
    exact absurd h_deg (by decide)
  · ring
  · ring
  · intro h_eq
    have hq : (X : Polynomial ℚ) = 0 := congrArg Prod.fst h_eq
    exact Polynomial.X_ne_zero hq

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    (p s : Polynomial F)
    (h_s : s ≠ 0) : True := by
  have _ := p
  have _ := h_s
  fail_if_success
    (have _ : ¬ (∃! qr : Polynomial F × Polynomial F,
      p = s * qr.1 + qr.2 ∧ qr.2.degree < s.degree) := by aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks.drop_degree_bound_nonunique_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms drop_degree_bound_nonunique_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks
