import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.LinearIndependenceOfEigenvectorsForDistinctEigenvalues
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Audit File for: LinearIndependenceOfEigenvectorsForDistinctEigenvalues
# Markdown Proof: [[Proof of Linear Independence of Eigenvectors for Distinct Eigenvalues]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the distinctness premise (`Function.Injective lam`) and exhibits two linearly dependent
-- eigenvectors of the identity operator on `ℝ` sharing the eigenvalue `1`.
/--
Demonstrates that removing the pairwise distinctness hypothesis admits a concrete model on `ℝ`
with two nonzero eigenvectors sharing the same eigenvalue that fail to be linearly independent.
-/
lemma linear_independence_of_eigenvectors_sensitivity_counterexample :
    ∃ (T : ℝ →ₗ[ℝ] ℝ) (lam : Fin 2 → ℝ) (v : Fin 2 → ℝ),
      (∀ k : Fin 2, v k ≠ 0) ∧
      (∀ k : Fin 2, T (v k) = lam k • v k) ∧
      ¬ LinearIndependent ℝ v := by
  refine ⟨LinearMap.id, fun _ => 1, fun _ => 1, ?_, ?_, ?_⟩
  · intro _
    norm_num
  · intro _
    simp
  · intro h_ind
    have h_rel : ∑ k : Fin 2, (![1, -1] : Fin 2 → ℝ) k • (1 : ℝ) = 0 := by
      simp [Fin.sum_univ_two]
    have h_zero := Fintype.linearIndependent_iff.mp h_ind ![1, -1] h_rel 0
    norm_num at h_zero

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : V →ₗ[F] V)
    (m : ℕ)
    (h_m_pos : 0 < m)
    (lam : Fin m → F)
    (v : Fin m → V)
    (h_distinct : Function.Injective lam)
    (h_nonzero : ∀ k : Fin m, v k ≠ 0)
    (h_eigen : ∀ k : Fin m, T (v k) = lam k • v k) : True := by
  have _ := (T, lam, v)
  have _ : _ ∧ _ ∧ _ ∧ _ := ⟨h_m_pos, h_distinct, h_nonzero, h_eigen⟩
  fail_if_success
    (have _ : ¬ LinearIndependent F v := by aesop)
  fail_if_success
    (have _ : ¬ LinearIndependent F v := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks.linear_independence_of_eigenvectors_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_independence_of_eigenvectors_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks
