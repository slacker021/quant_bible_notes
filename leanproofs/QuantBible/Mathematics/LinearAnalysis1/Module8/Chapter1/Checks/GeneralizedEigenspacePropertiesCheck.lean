import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.GeneralizedEigenspaceProperties

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.GeneralizedEigenspaceProperties
# Markdown Proof: [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the maximal-exponent premise `h_q_ne : Polynomial.eval lam q ≠ 0` from Part 5
-- and exhibits a concrete model (`T = 0` on `ℝ`, `lam = 0`, `r = 0`, `q = X`)
-- satisfying the remaining premises while violating `ker (S ^ r) = ker (S ^ (r + 1))`.
/--
Demonstrates that removing the hypothesis `Polynomial.eval lam q ≠ 0` from
`generalized_eigenspace_max_exponent` admits a concrete operator on a
one-dimensional space where the factorization holds with `r = 0`, yet the
null-space chain does not stabilize at exponent `r`.
-/
lemma generalized_eigenspace_max_exponent_sensitivity_counterexample :
    ∃ (T : Module.End ℝ ℝ) (lam : ℝ) (r : ℕ) (q : Polynomial ℝ),
      1 ≤ Module.finrank ℝ ℝ ∧
      minpoly ℝ T = (Polynomial.X - Polynomial.C lam) ^ r * q ∧
      LinearMap.ker ((T - lam • LinearMap.id) ^ r) ≠
        LinearMap.ker ((T - lam • LinearMap.id) ^ (r + 1)) := by
  refine ⟨0, 0, 0, minpoly ℝ (0 : Module.End ℝ ℝ), ?_, ?_, ?_⟩
  · simp
  · simp
  · intro h_eq
    have h_mem : (1 : ℝ) ∈
        LinearMap.ker (((0 : Module.End ℝ ℝ) - (0 : ℝ) • LinearMap.id) ^ 1) := by
      simp
    rw [← h_eq] at h_mem
    simp at h_mem

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : Module.End 𝔽 V)
    (lam : 𝔽) : True := by
  have _ := (T, lam)
  fail_if_success
    (have _ : ¬ (Module.End.HasEigenvalue T lam ↔ Module.End.maxGenEigenspace T lam ≠ ⊥) := by
      aesop)
  fail_if_success
    (have _ : ¬ (Module.End.HasEigenvalue T lam ↔ Module.End.maxGenEigenspace T lam ≠ ⊥) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks.generalized_eigenspace_max_exponent_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_eigenspace_max_exponent_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks
