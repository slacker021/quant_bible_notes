import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.RQFactorizationOfFullColumnRankSquareMatrices

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.RQFactorizationOfFullColumnRankSquareMatrices
# Markdown Proof: [[Proof of RQ Factorization of Full-Column-Rank Square Matrices]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks

open Matrix

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the linear-independence premise admits the zero matrix,
for which no RQ factorization with strictly positive real diagonal entries on `R` exists.
-/
lemma rq_factorization_sensitivity_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ LinearIndependent ℝ (fun j i => A i j) ∧
      ¬ ∃ (R Q : Matrix (Fin 2) (Fin 2) ℝ),
          A = R * Q ∧
          (∀ i j : Fin 2, i < j → R i j = 0) ∧
          (∀ i : Fin 2, 0 < RCLike.re (R i i) ∧ RCLike.im (R i i) = 0) ∧
          Q ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
  refine ⟨0, ?_, ?_⟩
  · intro h_indep
    have h_zero := (Fintype.linearIndependent_iff.mp h_indep) (fun _ => 1) (by ext i; simp) 0
    norm_num at h_zero
  · rintro ⟨R, Q, h_eq, _, h_pos, hQ_unit⟩
    have h_R_zero : R = 0 := by
      calc R = R * 1 := (Matrix.mul_one R).symm
        _ = R * (Q * Qᴴ) := by
            rw [show Q * Qᴴ = 1 by
              simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ_unit]
        _ = (R * Q) * Qᴴ := (Matrix.mul_assoc R Q Qᴴ).symm
        _ = 0 * Qᴴ := by rw [← h_eq]
        _ = 0 := Matrix.zero_mul Qᴴ
    have h0 := (h_pos 0).1
    rw [h_R_zero] at h0
    simp at h0

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜)
    (h_indep : LinearIndependent 𝕜 (fun j i => A i j)) : True := by
  have _ := h_indep
  fail_if_success
    (have _ : ¬ ∃ p : Matrix (Fin n) (Fin n) 𝕜 × Matrix (Fin n) (Fin n) 𝕜,
        A = p.1 * p.2 ∧
        (∀ i j : Fin n, i < j → p.1 i j = 0) ∧
        (∀ i : Fin n, 0 < RCLike.re (p.1 i i) ∧ RCLike.im (p.1 i i) = 0) ∧
        p.2 ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by aesop)
  fail_if_success
    (have _ : ¬ ∃ p : Matrix (Fin n) (Fin n) 𝕜 × Matrix (Fin n) (Fin n) 𝕜,
        A = p.1 * p.2 ∧
        (∀ i j : Fin n, i < j → p.1 i j = 0) ∧
        (∀ i : Fin n, 0 < RCLike.re (p.1 i i) ∧ RCLike.im (p.1 i i) = 0) ∧
        p.2 ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks.rq_factorization_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rq_factorization_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks
