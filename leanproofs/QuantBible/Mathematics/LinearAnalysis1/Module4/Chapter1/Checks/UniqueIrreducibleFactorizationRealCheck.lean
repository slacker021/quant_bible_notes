import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.UniqueIrreducibleFactorizationReal

/-!
# Volume: Linear Analysis 1
# Chapter: Module 4 - Polynomials, Chapter 1
# Target: Audit and Counterexample Check for `UniqueIrreducibleFactorizationReal`
# Markdown Proof: [[Proof of Unique Irreducible Factorization of Polynomials over R]]
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks

open Polynomial

/--
Sensitivity counterexample demonstrating that dropping the irreducibility condition
`b^2 < 4c` breaks uniqueness: `p(x) = x^2 - 1` admits both the linear factorization
`(x - 1)(x + 1)` and the reducible quadratic factorization `x^2 + 0x - 1`.
-/
theorem reducible_quadratic_breaks_uniqueness :
    let p : Polynomial ℝ := X ^ 2 - 1
    p = C 1 * (({1, -1} : Multiset ℝ).map fun r => X - C r).prod *
        ((0 : Multiset (ℝ × ℝ)).map fun bc => X ^ 2 + C bc.1 * X + C bc.2).prod ∧
    p = C 1 * ((0 : Multiset ℝ).map fun r => X - C r).prod *
        (({(0, -1)} : Multiset (ℝ × ℝ)).map fun bc => X ^ 2 + C bc.1 * X + C bc.2).prod ∧
    ({1, -1} : Multiset ℝ) ≠ 0 := by
  refine ⟨?_, ?_, by simp⟩
  · simp only [map_one, one_mul, Multiset.map_zero, Multiset.prod_zero, mul_one,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton, map_neg]
    ring
  · simp only [map_one, one_mul, Multiset.map_zero, Multiset.prod_zero,
      Multiset.map_singleton, Multiset.prod_singleton, map_zero, zero_mul, add_zero, map_neg]
    ring

/--
Smoke test verifying that standard automated solvers cannot refute the existence
of an irreducible factorization over `ℝ` from the degree premise alone.
-/
example (p : Polynomial ℝ) (_h_deg : 1 ≤ p.natDegree) : True := by
  fail_if_success
    have : ¬ ∃ (c : ℝ) (L : Multiset ℝ) (Q : Multiset (ℝ × ℝ)),
        c ≠ 0 ∧
        (∀ bc ∈ Q, bc.1 ^ 2 < 4 * bc.2) ∧
        L.card + 2 * Q.card = p.natDegree ∧
        p = C c * (L.map fun r => X - C r).prod *
          (Q.map fun bc => X ^ 2 + C bc.1 * X + C bc.2).prod := by
      linarith
  trivial

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks.reducible_quadratic_breaks_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reducible_quadratic_breaks_uniqueness

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks
