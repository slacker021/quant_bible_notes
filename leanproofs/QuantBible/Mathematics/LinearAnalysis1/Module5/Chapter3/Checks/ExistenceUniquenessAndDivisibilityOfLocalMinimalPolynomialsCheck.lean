/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.ExistenceUniquenessAndDivisibilityOfLocalMinimalPolynomials
# Markdown Proof: [[Proof of Existence, Uniqueness, and Divisibility of Local Minimal Polynomials]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.ExistenceUniquenessAndDivisibilityOfLocalMinimalPolynomials

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.Checks

open Polynomial

/--
Demonstrates that without the monic condition, uniqueness of the local minimal polynomial
fails because scaling by `-1` yields a distinct polynomial generating the same annihilator ideal.
-/
lemma local_minpoly_monic_sensitivity_counterexample :
    ∃ (p q : ℝ[X]),
      p ≠ q ∧ p ∣ q ∧ q ∣ p := by
  refine ⟨X, -X, ?_, ?_, ?_⟩
  · intro h
    have := congr_arg (fun r : ℝ[X] => r.eval 1) h
    norm_num at this
  · exact ⟨-1, by ring⟩
  · exact ⟨-1, by ring⟩

example
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : V →ₗ[F] V)
    (v : V) : True := by
  have _ := (T, v)
  fail_if_success
    (have _ : ¬ (∃! p : F[X],
        p.Monic ∧ Polynomial.aeval T p v = 0 ∧
        (∀ q : F[X], Polynomial.aeval T q v = 0 ↔ p ∣ q) ∧
        p ∣ minpoly F T) := by aesop)
  trivial

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.Checks.local_minpoly_monic_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms local_minpoly_monic_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.Checks
