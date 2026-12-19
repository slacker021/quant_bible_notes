import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.CountabilityOfAlgebraicNumbers

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.CountabilityOfAlgebraicNumbers
# Markdown Proof: [[Proof of the Countability of the Algebraic Numbers]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that removing the non-zero requirement (`p ≠ 0`) on integer polynomials allows
-- the zero polynomial to have all of `ℝ` as its root set, which is infinite (not finite).
/--
Shows that omitting the non-zero condition on `p` breaks the finite root-set bound used in the
proof of countability: the zero polynomial vanishes at every real number, so its real root set
is not finite.
-/
lemma zero_poly_roots_not_finite_counterexample :
    ∃ p : Polynomial ℤ,
      p.natDegree = 0 ∧
      ¬ (realRoots p).Finite := by
  refine ⟨0, Polynomial.natDegree_zero, ?_⟩
  have h_univ : realRoots (0 : Polynomial ℤ) = Set.univ := by
    ext x
    simp [realRoots]
  rw [h_univ]
  exact (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono (Set.subset_univ _)

/--
Shows that removing the non-constant degree requirement (`1 ≤ p.natDegree`) allows non-zero
constant polynomials with degree `0`, which have no real roots at all.
-/
lemma constant_poly_empty_roots_counterexample :
    ∃ p : Polynomial ℤ,
      p ≠ 0 ∧
      ¬ (1 ≤ p.natDegree) ∧
      realRoots p = ∅ := by
  refine ⟨Polynomial.C 1, ?_, ?_, ?_⟩
  · simp
  · simp
  · ext x
    simp [realRoots]

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example : True := by
  fail_if_success
    (have _ : ¬ (realAlgebraicSet.Countable ∧ realAlgebraicSet.Infinite) := by aesop)
  fail_if_success
    (have _ : ¬ (realAlgebraicSet.Countable ∧ realAlgebraicSet.Infinite) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks.zero_poly_roots_not_finite_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_poly_roots_not_finite_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks.constant_poly_empty_roots_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms constant_poly_empty_roots_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks
