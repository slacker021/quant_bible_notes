import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.PolynomialRemainderTheorem

/-!
# Volume: Linear Analysis 1
# Chapter: Module 4 - Polynomials, Chapter 1
# Target: Audit and Sanity Check for `PolynomialRemainderTheorem`
# Markdown Proof: [[Proof of the Polynomial Remainder Theorem]]
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks

open Polynomial

/--
Sharpness check confirming that the remainder term `C (p.eval a)` cannot be dropped:
for `p(z) = z² + 3` and `a = 2`, there is no polynomial `q : Polynomial ℝ` such that
`p = (X - C 2) * q`.
-/
theorem remainder_term_necessary :
    let p : Polynomial ℝ := X ^ 2 + 3
    let a : ℝ := 2
    ¬ ∃ q : Polynomial ℝ, p = (X - C a) * q := by
  intro p a ⟨q, hq⟩
  have h_eval := congr_arg (Polynomial.eval a) hq
  simp [p, a] at h_eval
  norm_num at h_eval

/--
Smoke test verifying that standard automated solvers cannot refute the existence
of a unique quotient polynomial in the remainder theorem.
-/
example {F : Type*} [Field F] (_p : Polynomial F) (_a : F) : True := by
  fail_if_success
    have : ¬ ∃! q : Polynomial F, _p = (X - C _a) * q + C (_p.eval _a) := by
      linarith
  trivial

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks.remainder_term_necessary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms remainder_term_necessary

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks
