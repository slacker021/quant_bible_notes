import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.ReducedAndFullMatrixSVD

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.ReducedAndFullMatrixSVD
# Markdown Proof: [[Proof of Reduced and Full Matrix Singular Value Decomposition]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks

open Matrix

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that dropping the rank condition `A.rank = m` allows a concrete matrix
-- where no reduced SVD of inner dimension `m` with strictly positive diagonal entries exists.
/--
Exhibits a concrete `2 × 2` zero matrix for which the hypothesis `A.rank = 1` fails and
no reduced SVD `A = B * diag(s) * Cᴴ` with `s 0 > 0` and orthonormal columns `B, C` exists.
-/
lemma reduced_svd_rank_sensitivity_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ),
      A.rank ≠ 1 ∧
      ¬ ∃ (s : Fin 1 → ℝ) (B C : Matrix (Fin 2) (Fin 1) ℝ),
          (∀ k : Fin 1, 0 < s k) ∧
          Bᴴ * B = 1 ∧
          Cᴴ * C = 1 ∧
          A = B * Matrix.diagonal s * Cᴴ := by
  refine ⟨0, ?_, ?_⟩
  · simp [Matrix.rank_zero]
  · rintro ⟨s, B, C, hs_pos, hB, hC, hA⟩
    have h_mul : (Bᴴ * (0 : Matrix (Fin 2) (Fin 2) ℝ) * C) 0 0 = s 0 := by
      have h_eq : Bᴴ * (B * Matrix.diagonal s * Cᴴ) * C = Matrix.diagonal s := by
        calc
          Bᴴ * (B * Matrix.diagonal s * Cᴴ) * C
              = (Bᴴ * B) * Matrix.diagonal s * (Cᴴ * C) := by
                simp only [Matrix.mul_assoc]
          _ = 1 * Matrix.diagonal s * 1 := by rw [hB, hC]
          _ = Matrix.diagonal s := by simp
      rw [← hA] at h_eq
      have h00 := congrFun (congrFun h_eq 0) 0
      simpa [Matrix.diagonal_apply_eq] using h00
    simp at h_mul
    linarith [hs_pos 0]

-- Audit 2: Lightweight Poison-Pill Smoke Test
example {M n m : ℕ}
    (A : Matrix (Fin M) (Fin n) ℝ)
    (h_rank : A.rank = m) : True := by
  have _ := h_rank
  fail_if_success
    (have _ : ¬ (∃ (s : Fin m → ℝ) (B : Matrix (Fin M) (Fin m) ℝ)
        (C : Matrix (Fin n) (Fin m) ℝ),
        (∀ k, 0 < s k) ∧ Bᴴ * B = 1 ∧ Cᴴ * C = 1 ∧
        A = B * Matrix.diagonal s * Cᴴ) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ (s : Fin m → ℝ) (B : Matrix (Fin M) (Fin m) ℝ)
        (C : Matrix (Fin n) (Fin m) ℝ),
        (∀ k, 0 < s k) ∧ Bᴴ * B = 1 ∧ Cᴴ * C = 1 ∧
        A = B * Matrix.diagonal s * Cᴴ) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks.reduced_svd_rank_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reduced_svd_rank_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks
