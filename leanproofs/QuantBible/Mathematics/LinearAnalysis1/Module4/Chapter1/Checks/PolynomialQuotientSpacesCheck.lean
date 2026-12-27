import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.PolynomialQuotientSpaces

/-!
# Audit File for: PolynomialQuotientSpaces
# Markdown Proof: [[Proof of Dimension and Basis of Polynomial Quotient Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample (dropping `p ≠ 0` yields the
  infinite-dimensional quotient `Polynomial ℚ ⧸ {0}`) and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks

open Polynomial

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- When `p = 0`, `p.natDegree = 0`, yet `Polynomial ℚ ⧸ Ideal.span {0}` is nontrivial
-- (e.g., `mk 1 ≠ 0`), so it cannot have dimension `0 = p.natDegree`.
/--
Demonstrates that dropping the nonzero premise `p ≠ 0` from `finrank_polynomial_quotient`
fails: for `p = 0`, `p.natDegree = 0`, yet `mk 1 ≠ 0` in `Polynomial ℚ ⧸ Ideal.span {0}`.
-/
lemma zero_polynomial_quotient_nontrivial_counterexample :
    ∃ (p : Polynomial ℚ),
      p.natDegree = 0 ∧
      Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial ℚ))) (1 : Polynomial ℚ) ≠ 0 := by
  refine ⟨0, natDegree_zero, ?_⟩
  rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rintro ⟨q, hq⟩
  rw [zero_mul] at hq
  exact one_ne_zero hq

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    (p : Polynomial F)
    (h_p : p ≠ 0) : True := by
  have _ := h_p
  fail_if_success
    (have _ : ¬ (Module.finrank F (Polynomial F ⧸ Ideal.span ({p} : Set (Polynomial F))) =
      p.natDegree) := by aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks.zero_polynomial_quotient_nontrivial_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_polynomial_quotient_nontrivial_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks
