import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.FormalDifferentiationRules

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.FormalDifferentiationRules
# Markdown Proof: [[Proof of Linearity and Product Rule for Formal Polynomial Differentiation]]
# Purpose: Kernel-checked counterexample to the naive product rule `(p * q)' = p' * q'` and
  automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks

open Polynomial

-- Audit 1: Kernel-Checked Counterexample to the Naive Product Rule
/--
Demonstrates that formal polynomial differentiation does not satisfy the naive multiplicative
identity `(p * q)' = p' * q'`, using the concrete witness `p = X` and `q = X` over `ℚ`.
-/
lemma naive_product_rule_counterexample :
    ∃ (p q : Polynomial ℚ),
      derivative (p * q) ≠ derivative p * derivative q := by
  refine ⟨X, X, ?_⟩
  intro h_eq
  have h_lhs : Polynomial.eval 1 (derivative (X * X : Polynomial ℚ)) = 2 := by
    simp [derivative_mul]
    norm_num
  have h_rhs :
      Polynomial.eval 1 (derivative (X : Polynomial ℚ) * derivative (X : Polynomial ℚ)) = 1 := by
    simp
  have h_eval_eq :
      Polynomial.eval 1 (derivative (X * X : Polynomial ℚ)) =
      Polynomial.eval 1 (derivative (X : Polynomial ℚ) * derivative (X : Polynomial ℚ)) := by
    rw [h_eq]
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    (p q : Polynomial F)
    (c : F) : True := by
  fail_if_success
    (have _ : derivative (p + q) ≠ derivative p + derivative q := by aesop)
  fail_if_success
    (have _ : derivative (p * q) ≠ derivative p * q + p * derivative q := by linarith)
  have _ := (p, q, c)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks.naive_product_rule_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naive_product_rule_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks
