import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.MatrixTraceSimilarityInvariance

/-!
# Audit File for: MatrixTraceSimilarityInvariance
# Markdown Proof: [[Proof of Similarity Invariance of the Matrix Trace]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the invertibility premise on `P`: taking a singular projection matrix `P`
-- with `B = P * A * P` yields a matrix `B` whose trace differs from `trace A`.
/--
Demonstrates that removing the invertibility requirement on the conjugating
matrix admits concrete `2 × 2` complex matrices `A` and `P` with `B = P * A * P`
such that `trace B ≠ trace A`.
-/
lemma matrix_trace_similarity_invariance_sensitivity_counterexample :
    ∃ (A B P : Matrix (Fin 2) (Fin 2) ℂ),
      B = P * A * P ∧
      ¬ IsUnit P ∧
      Matrix.trace B ≠ Matrix.trace A := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  have h_eq : B = P * A * P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, P, Matrix.mul_apply, Fin.sum_univ_two]
  have h_not_unit : ¬ IsUnit P := by
    intro h_unit
    have h_det_unit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp h_unit
    have h_det_zero : P.det = 0 := by
      simp [P, Matrix.det_fin_two]
    rw [h_det_zero] at h_det_unit
    exact not_isUnit_zero h_det_unit
  have h_trace_ne : Matrix.trace B ≠ Matrix.trace A := by
    simp [A, B, Matrix.trace, Fin.sum_univ_two]
  exact ⟨A, B, P, h_eq, h_not_unit, h_trace_ne⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝔽 : Type*}
    [Field 𝔽]
    {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) 𝔽)
    (P : (Matrix (Fin n) (Fin n) 𝔽)ˣ)
    (h_sim : B = (↑P⁻¹ : Matrix (Fin n) (Fin n) 𝔽) * A * (↑P : Matrix (Fin n) (Fin n) 𝔽)) : True := by
  let _ := (A, B, P)
  have _ := h_sim
  fail_if_success
    (have _ : ¬ (Matrix.trace B = Matrix.trace A) := by aesop)
  fail_if_success
    (have _ : ¬ (Matrix.trace B = Matrix.trace A) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.Checks.matrix_trace_similarity_invariance_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_trace_similarity_invariance_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.Checks
