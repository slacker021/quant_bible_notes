import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.EigenvalueAndEigenvectorInvarianceUnderSimilarity
import Mathlib.Tactic.Linarith
import Aesop

/-!
# Audit File for: EigenvalueAndEigenvectorInvarianceUnderSimilarity
# Markdown Proof: [[Proof of Eigenvalue and Eigenvector Invariance under Similarity]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Replaces the invertibility hypothesis on `S` with an arbitrary (possibly non-invertible)
-- linear map and exhibits a concrete model on `ℚ` where the eigenvalue sets differ.
/--
Demonstrates that dropping the invertibility requirement on the conjugating operator `S`
allows a concrete linear map `S = 0` on `ℚ` for which `S ∘ T ∘ S` and `T = id` have
distinct eigenvalue sets (`{0}` versus `{1}`).
-/
lemma eigenvalue_invariance_sensitivity_counterexample :
    ∃ (T S : ℚ →ₗ[ℚ] ℚ),
      {μ : ℚ | ∃ w : ℚ, w ≠ 0 ∧ (S.comp (T.comp S)) w = μ • w} ≠
        {μ : ℚ | ∃ v : ℚ, v ≠ 0 ∧ T v = μ • v} := by
  refine ⟨LinearMap.id, 0, ?_⟩
  intro h_eq
  have h_one_in_rhs : (1 : ℚ) ∈ {μ : ℚ | ∃ v : ℚ, v ≠ 0 ∧ (LinearMap.id : ℚ →ₗ[ℚ] ℚ) v = μ • v} := by
    refine ⟨1, by norm_num, ?_⟩
    simp
  have h_one_in_lhs :
      (1 : ℚ) ∈ {μ : ℚ | ∃ w : ℚ, w ≠ 0 ∧
        ((0 : ℚ →ₗ[ℚ] ℚ).comp (LinearMap.id.comp (0 : ℚ →ₗ[ℚ] ℚ))) w = μ • w} := by
    rw [h_eq]
    exact h_one_in_rhs
  rcases h_one_in_lhs with ⟨w, hw_ne, hw_eq⟩
  simp at hw_eq
  exact hw_ne hw_eq.symm

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : V →ₗ[F] V)
    (S : V ≃ₗ[F] V) : True := by
  have _ := (T, S)
  fail_if_success
    (have _ : {μ : F | ∃ w : V, w ≠ 0 ∧
        (S.symm.toLinearMap.comp (T.comp S.toLinearMap)) w = μ • w} ≠
      {μ : F | ∃ v : V, v ≠ 0 ∧ T v = μ • v} := by aesop)
  fail_if_success
    (have _ : {μ : F | ∃ w : V, w ≠ 0 ∧
        (S.symm.toLinearMap.comp (T.comp S.toLinearMap)) w = μ • w} ≠
      {μ : F | ∃ v : V, v ≠ 0 ∧ T v = μ • v} := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.Checks.eigenvalue_invariance_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenvalue_invariance_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module5.Chapter1.Checks
