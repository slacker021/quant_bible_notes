import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.UniqueLinearFactorizationComplex

/-!
# Volume: Linear Analysis 1
# Chapter: Module 4 - Polynomials, Chapter 1
# Target: Audit and Counterexample Check for `UniqueLinearFactorizationComplex`
# Markdown Proof: [[Proof of Unique Linear Factorization of Complex Polynomials]]
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks

open Polynomial

/--
Sensitivity counterexample demonstrating that replacing the algebraically closed base
field `ℂ` with `ℝ` breaks linear factorization: `p(x) = x² + 1 ∈ ℝ[x]` satisfies
`1 ≤ p.natDegree` yet admits no linear factorization over `ℝ`.
-/
theorem real_quadratic_no_linear_factorization :
    let p : Polynomial ℝ := X ^ 2 + 1
    1 ≤ p.natDegree ∧
    ¬ ∃ (c : ℝ) (roots : Multiset ℝ),
      c ≠ 0 ∧
      roots.card = p.natDegree ∧
      p = C c * (roots.map fun r => X - C r).prod := by
  intro p
  have h_deg : p.natDegree = 2 := by
    change (X ^ 2 + (1 : Polynomial ℝ)).natDegree = 2
    compute_degree!
  refine ⟨by omega, ?_⟩
  rintro ⟨c, roots, _, h_card, h_fac⟩
  have h_pos : 0 < roots.card := by omega
  obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp h_pos
  have h_eval_zero : p.eval r = 0 := by
    rw [h_fac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod]
    have h_mem_zero : (0 : ℝ) ∈ (roots.map fun t => X - C t).map (Polynomial.eval r) := by
      rw [Multiset.map_map]
      exact Multiset.mem_map.mpr ⟨r, hr, by simp⟩
    rw [Multiset.prod_eq_zero h_mem_zero, mul_zero]
  have h_eval_pos : p.eval r = r ^ 2 + 1 := by
    simp [p]
  nlinarith [sq_nonneg r]

/--
Smoke test verifying that standard automated solvers cannot refute the existence
of a complex linear factorization for a nonconstant polynomial from its degree premise.
-/
example (p : Polynomial ℂ) (_h_deg : 1 ≤ p.natDegree) : True := by
  fail_if_success
    have : ¬ ∃ (c : ℂ) (roots : Multiset ℂ),
        c ≠ 0 ∧
        roots.card = p.natDegree ∧
        p = C c * (roots.map fun r => X - C r).prod := by
      linarith
  trivial

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks.real_quadratic_no_linear_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_quadratic_no_linear_factorization

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks
