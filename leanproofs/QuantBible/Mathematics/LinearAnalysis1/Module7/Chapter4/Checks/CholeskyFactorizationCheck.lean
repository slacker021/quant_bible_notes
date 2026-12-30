import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.CholeskyFactorization

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.CholeskyFactorization
# Markdown Proof: [[Proof of Cholesky Factorization.md]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks

open Matrix
open scoped ComplexOrder

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the positive definiteness premise (`B.PosDef`), keeping only Hermitian symmetry,
-- and exhibits a concrete 2x2 Hermitian matrix (the zero matrix) with no Cholesky factor
-- having strictly positive diagonal entries.
/--
Demonstrates that removing positive definiteness from `cholesky_factorization` admits a
concrete real Hermitian matrix that has no upper-triangular factorization $B = R^* R$ with
strictly positive real diagonal entries.
-/
lemma cholesky_factorization_sensitivity_counterexample :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ),
      B.IsHermitian ∧
      ¬ (∃ R : Matrix (Fin 2) (Fin 2) ℝ,
          R.IsUpperTriangular ∧
          (∀ i, 0 < RCLike.re (R i i) ∧ RCLike.im (R i i) = 0) ∧
          B = Rᴴ * R) := by
  refine ⟨0, isHermitian_zero, ?_⟩
  rintro ⟨R, _, h_diag, h_fact⟩
  have h00 : (0 : ℝ) = (Rᴴ * R) 0 0 := congrFun (congrFun h_fact 0) 0
  have h_sum : (Rᴴ * R) 0 0 = R 0 0 * R 0 0 + R 1 0 * R 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h_sum] at h00
  have h_pos0 : 0 < R 0 0 := (h_diag 0).1
  nlinarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) 𝕜)
    (hB : B.PosDef) : True := by
  have _ := hB
  fail_if_success
    (have _ : ¬ (∃! R : Matrix (Fin n) (Fin n) 𝕜,
        R.IsUpperTriangular ∧
        (∀ i, 0 < RCLike.re (R i i) ∧ RCLike.im (R i i) = 0) ∧
        B = Rᴴ * R) := by aesop)
  fail_if_success
    (have _ : ¬ (∃! R : Matrix (Fin n) (Fin n) 𝕜,
        R.IsUpperTriangular ∧
        (∀ i, 0 < RCLike.re (R i i) ∧ RCLike.im (R i i) = 0) ∧
        B = Rᴴ * R) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks.cholesky_factorization_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cholesky_factorization_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks
