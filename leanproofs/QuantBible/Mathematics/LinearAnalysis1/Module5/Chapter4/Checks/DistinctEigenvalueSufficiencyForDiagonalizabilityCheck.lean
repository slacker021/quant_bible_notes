import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.DistinctEigenvalueSufficiencyForDiagonalizability

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.DistinctEigenvalueSufficiencyForDiagonalizability
# Markdown Proof: [[Proof of Distinct-Eigenvalue Sufficiency for Diagonalizability]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.Checks

open Module

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the distinctness hypothesis allows a non-diagonalizable operator
(the 2-by-2 nilpotent shear matrix) that has only the repeated eigenvalue `0`.
-/
lemma distinct_eigenvalue_sufficiency_sensitivity_counterexample :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      T ≠ 0 ∧
      T.comp T = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![0, 0]]
  refine ⟨Matrix.toLin' A, ?_, ?_⟩
  · intro h_zero
    have h_eval := congrFun (LinearMap.congr_fun h_zero ![0, 1]) 0
    simp [A, Matrix.toLin'_apply, Matrix.mulVec, dotProduct] at h_eval
  · ext v i
    fin_cases v <;> fin_cases i <;>
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : V →ₗ[F] V)
    (lam : Fin (finrank F V) → F)
    (v : Fin (finrank F V) → V)
    (h_distinct : Function.Injective lam)
    (h_nonzero : ∀ k, v k ≠ 0)
    (h_eigen : ∀ k, T (v k) = lam k • v k) : True := by
  have _ := T; have _ := lam; have _ := v; have _ := h_distinct; have _ := h_nonzero; have _ := h_eigen
  fail_if_success
    (have _ : ¬ (∃ b : Basis (Fin (finrank F V)) F V,
        (∀ k, T (b k) = lam k • b k) ∧
        (∀ j k, j ≠ k → LinearMap.toMatrix b b T j k = 0)) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ b : Basis (Fin (finrank F V)) F V,
        (∀ k, T (b k) = lam k • b k) ∧
        (∀ j k, j ≠ k → LinearMap.toMatrix b b T j k = 0)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.Checks.distinct_eigenvalue_sufficiency_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms distinct_eigenvalue_sufficiency_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.Checks
