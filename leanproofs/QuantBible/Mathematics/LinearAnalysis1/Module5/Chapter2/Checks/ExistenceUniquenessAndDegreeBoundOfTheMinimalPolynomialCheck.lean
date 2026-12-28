import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.ExistenceUniquenessAndDegreeBoundOfTheMinimalPolynomial

/-!
# Audit File for: ExistenceUniquenessAndDegreeBoundOfTheMinimalPolynomial
# Markdown Proof: [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `Monic` condition in `IsMinimalPoly`: without monicity, the minimal-degree
-- annihilating polynomial is NOT unique (any nonzero scalar multiple works).
/--
Demonstrates that removing the `Monic` hypothesis breaks uniqueness: on `ℝ` with `T = 0`,
both `X` and `2 * X` are nonzero polynomials of minimal degree `1` annihilating `T`,
yet `X ≠ 2 * X`.
-/
lemma minimal_polynomial_monic_sensitivity_counterexample :
    ∃ (T : Module.End ℝ ℝ) (p r : Polynomial ℝ),
      p ≠ 0 ∧ r ≠ 0 ∧
      p.natDegree = r.natDegree ∧
      Polynomial.aeval T p = 0 ∧
      Polynomial.aeval T r = 0 ∧
      p ≠ r := by
  refine ⟨0, Polynomial.X, 2 * Polynomial.X, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Polynomial.X_ne_zero
  · exact mul_ne_zero (by norm_num) Polynomial.X_ne_zero
  · rw [Polynomial.natDegree_X, Polynomial.natDegree_mul (by norm_num) Polynomial.X_ne_zero,
      Polynomial.natDegree_ofNat, Polynomial.natDegree_X, zero_add]
  · simp
  · simp
  · intro h
    have h1 := congr_arg (fun q : Polynomial ℝ => q.eval 1) h
    norm_num at h1

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : Module.End F V) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ ∃! p : Polynomial F, IsMinimalPoly T p ∧ p.natDegree ≤ Module.finrank F V := by
      aesop)
  fail_if_success
    (have _ : ¬ ∃! p : Polynomial F, IsMinimalPoly T p ∧ p.natDegree ≤ Module.finrank F V := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.Checks.minimal_polynomial_monic_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minimal_polynomial_monic_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module5.Chapter2.Checks
