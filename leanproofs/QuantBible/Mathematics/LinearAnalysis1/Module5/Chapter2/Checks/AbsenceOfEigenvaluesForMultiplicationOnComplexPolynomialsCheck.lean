import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.AbsenceOfEigenvaluesForMultiplicationOnComplexPolynomials

/-!
# Audit File for:
#   QuantBible.LinearAnalysis1.Module5.Chapter2.AbsenceOfEigenvaluesForMultiplicationOnComplexPolynomials
# Markdown Proof: [[Proof of Absence of Eigenvalues for Multiplication on Complex Polynomials]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the nonzero premise `p ≠ 0` from `mulX_no_eigenvalue` and exhibits the zero
-- polynomial, which satisfies `mulX 0 = lam • 0` for every scalar `lam : ℂ`.
/--
Demonstrates that removing the nonzero eigenvector hypothesis `p ≠ 0` from
`mulX_no_eigenvalue` yields a counterexample: the zero polynomial satisfies
`mulX 0 = lam • 0` for every scalar `lam : ℂ`.
-/
lemma mulX_no_eigenvalue_sensitivity_counterexample (lam : ℂ) :
    ∃ p : Polynomial ℂ, mulX p = lam • p := by
  refine ⟨0, ?_⟩
  simp

-- Audit 2: Lightweight Poison-Pill Smoke Test
example (lam : ℂ) (p : Polynomial ℂ) (hp : p ≠ 0) : True := by
  have _ := lam
  have _ := p
  have _ := hp
  fail_if_success
    (have _ : ¬ (mulX p ≠ lam • p) := by simp)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.Checks.mulX_no_eigenvalue_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulX_no_eigenvalue_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module5.Chapter2.Checks
