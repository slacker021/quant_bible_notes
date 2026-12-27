import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.BezoutIdentityComplex

/-!
# Volume: Linear Analysis 1
# Chapter: Module 4 - Polynomials, Chapter 1
# Target: Audit and Counterexample Check for `BezoutIdentityComplex`
# Markdown Proof: [[Proof of Bezout's Identity for Coprime Complex Polynomials]]
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks

open Polynomial

/--
Sensitivity counterexample demonstrating that dropping the no-common-root hypothesis
breaks Bézout's identity: `p(z) = z` and `q(z) = z` share the common root `z = 0`,
and no `r, s : Polynomial ℂ` satisfy `r * p + s * q = 1`.
-/
theorem common_root_no_bezout_identity :
    let p : Polynomial ℂ := X
    let q : Polynomial ℂ := X
    1 ≤ p.natDegree ∧
    1 ≤ q.natDegree ∧
    (p.eval 0 = 0 ∧ q.eval 0 = 0) ∧
    ¬ ∃ (r s : Polynomial ℂ), r * p + s * q = 1 := by
  intro p q
  refine ⟨by simp [p], by simp [q], by simp [p, q], ?_⟩
  rintro ⟨r, s, h_eq⟩
  have h_eval := congr_arg (Polynomial.eval (0 : ℂ)) h_eq
  simp [p, q] at h_eval

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks.common_root_no_bezout_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms common_root_no_bezout_identity

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks
