import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.FiniteDimensionalUpperBoundOnDistinctEigenvalues
import Mathlib.Tactic.Linarith

/-!
# Audit File for: FiniteDimensionalUpperBoundOnDistinctEigenvalues
# Markdown Proof: [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the distinctness premise (`Function.Injective lam`) and exhibits a list of length 2
-- of repeated eigenvalues of `id : ℝ →ₗ[ℝ] ℝ`, exceeding `finrank ℝ ℝ = 1`.
/--
Demonstrates that removing the pairwise distinctness hypothesis admits a concrete model on `ℝ`
(`finrank ℝ ℝ = 1`) with a list of `2` eigenvalues whose length exceeds the dimension.
-/
lemma finite_dimensional_upper_bound_sensitivity_counterexample :
    ∃ (T : ℝ →ₗ[ℝ] ℝ) (lam : Fin 2 → ℝ),
      (∀ k : Fin 2, ∃ v : ℝ, v ≠ 0 ∧ T v = lam k • v) ∧
      ¬ (2 ≤ Module.finrank ℝ ℝ) := by
  refine ⟨LinearMap.id, fun _ => 1, ?_, ?_⟩
  · intro _
    exact ⟨1, by norm_num, by simp⟩
  · simp [Module.finrank_self]

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (T : V →ₗ[F] V)
    (m : ℕ)
    (lam : Fin m → F)
    (h_distinct : Function.Injective lam)
    (h_eigenvalue : ∀ k : Fin m, ∃ v : V, v ≠ 0 ∧ T v = lam k • v) : True := by
  have _ := (T, lam)
  have _ : _ ∧ _ := ⟨h_distinct, h_eigenvalue⟩
  fail_if_success
    (have _ : ¬ (m ≤ Module.finrank F V) := by aesop)
  fail_if_success
    (have _ : ¬ (m ≤ Module.finrank F V) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks.finite_dimensional_upper_bound_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finite_dimensional_upper_bound_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks
