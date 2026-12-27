import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.AlgebraicLawsSquareMatrices

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module3.Chapter4.AlgebraicLawsSquareMatrices
# Markdown Proof: [[Proof of Algebraic Laws and One-Sided Invertibility of Square Matrices]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter4.Checks

open Matrix

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `h_AB` from Proposition 3 and exhibits non-zero `2 × 2` matrices where
-- `A * B ≠ 1` and `B * A ≠ 1`, confirming that the conclusion is not tautological.
/--
Demonstrates that without the premise `A * B = 1`, two non-zero square
matrices need not satisfy `B * A = 1`.
-/
lemma proposition_3_sensitivity_counterexample :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ),
      A ≠ 0 ∧
      B ≠ 0 ∧
      A * B ≠ 1 ∧
      B * A ≠ 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 0], ![0, 1]]
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [A] at h00
  · intro h
    have h11 := congr_fun (congr_fun h 1) 1
    simp [B] at h11
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    rw [Matrix.mul_apply] at h00
    simp [A, B, Fin.sum_univ_two] at h00
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    rw [Matrix.mul_apply] at h00
    simp [A, B, Fin.sum_univ_two] at h00

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F)
    (h_AB : A * B = 1) : True := by
  have _ := h_AB
  fail_if_success
    (have _ : B * A ≠ 1 := by aesop)
  fail_if_success
    (have _ : B * A ≠ 1 := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.Checks.proposition_3_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_3_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module3.Chapter4.Checks
