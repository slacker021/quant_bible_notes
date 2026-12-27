import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.VietasFormulas

/-!
# Volume: Linear Analysis 1
# Chapter: Module 4 - Polynomials, Chapter 1
# Target: Audit and Counterexample Check for `VietasFormulas`
# Markdown Proof: [[Proof of Vieta's Formulas for Complex Polynomials]]
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks

open Polynomial

/--
Sensitivity counterexample demonstrating that replacing the algebraically closed base
field `ℂ` with `ℝ` breaks Vieta's formulas: `p(x) = x² + 2x + 5 ∈ ℝ[x]` satisfies
`1 ≤ p.natDegree`, yet has no real roots (`p.roots = 0`), so
`p.roots.sum = 0 ≠ -2 = -p.coeff 1 / p.leadingCoeff`.
-/
theorem real_quadratic_vietas_fails :
    let p : Polynomial ℝ := X ^ 2 + C 2 * X + C 5
    1 ≤ p.natDegree ∧
    p.roots.sum ≠ -p.coeff (p.natDegree - 1) / p.leadingCoeff := by
  intro p
  have h_deg : p.natDegree = 2 := by
    change (X ^ 2 + C (2 : ℝ) * X + C (5 : ℝ)).natDegree = 2
    compute_degree!
  have h_roots_empty : p.roots = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    have h_zero : p.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    have h_eval : p.eval r = (r + 1) ^ 2 + 4 := by
      simp [p]
      ring
    nlinarith [sq_nonneg (r + 1)]
  have h_c1 : p.coeff 1 = 2 := by
    simp [p, coeff_X_pow, coeff_C]
  have h_lc : p.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, h_deg]
    simp [p, coeff_X_pow]
  refine ⟨by omega, ?_⟩
  rw [h_roots_empty, h_deg, h_c1, h_lc]
  norm_num

/--
Smoke test verifying that standard automated solvers cannot refute Vieta's sum formula
for a nonconstant complex polynomial from its degree premise alone.
-/
example (p : Polynomial ℂ) (_h_deg : 1 ≤ p.natDegree) : True := by
  fail_if_success
    have : p.roots.sum ≠ -p.coeff (p.natDegree - 1) / p.leadingCoeff := by
      linarith
  trivial

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks.real_quadratic_vietas_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_quadratic_vietas_fails

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks
