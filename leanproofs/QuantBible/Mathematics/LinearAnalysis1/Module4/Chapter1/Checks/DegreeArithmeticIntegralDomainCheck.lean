import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.DegreeArithmeticIntegralDomain

/-!
# Audit File for: DegreeArithmeticIntegralDomain
# Markdown Proof: [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample (equal degree cancellation dropping
  degree) and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks

open Polynomial

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `h_ne : p.degree ≠ q.degree` from `degree_add_eq_max_of_ne` and exhibits
-- two degree-2 polynomials over `ℚ` whose sum has strictly lower degree.
/--
Demonstrates that removing the distinct-degree premise from `degree_add_eq_max_of_ne`
admits equal-degree polynomials whose leading terms cancel, dropping the degree of the sum.
-/
lemma equal_degree_cancellation_counterexample :
    ∃ (p q : Polynomial ℚ),
      p.degree = (2 : ℕ) ∧
      q.degree = (2 : ℕ) ∧
      (p + q).degree < max p.degree q.degree := by
  refine ⟨X ^ 2 + 1, -X ^ 2, ?_, ?_, ?_⟩
  · compute_degree!
  · compute_degree!
  · have hp : (X ^ 2 + 1 : Polynomial ℚ).degree = (2 : ℕ) := by compute_degree!
    have hq : (-X ^ 2 : Polynomial ℚ).degree = (2 : ℕ) := by compute_degree!
    have hsum : (X ^ 2 + 1 + -X ^ 2 : Polynomial ℚ) = 1 := by ring
    rw [hsum, degree_one, hp, hq]
    decide

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    (p q : Polynomial F)
    (h_ne : p.degree ≠ q.degree) : True := by
  have _ := h_ne
  fail_if_success
    (have _ : ¬ ((p + q).degree = max p.degree q.degree) := by aesop)
  fail_if_success
    (have _ : ¬ ((p * q).degree = p.degree + q.degree) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks.equal_degree_cancellation_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equal_degree_cancellation_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks
