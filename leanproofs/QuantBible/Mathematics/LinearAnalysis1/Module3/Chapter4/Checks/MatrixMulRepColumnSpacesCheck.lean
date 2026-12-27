import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.MatrixMulRepColumnSpaces
import Mathlib.Tactic.Linarith

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.MatrixMulRepColumnSpaces
# Markdown Proof: [[Proof of Matrix-Multiplication Representation of Linear Maps on Column Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the linearity assumption on `T` and exhibits a concrete nonlinear map on `ℝ^{2, 1}`
-- (the constant map sending every column vector to `(1, 0)ᵀ`) that cannot be represented as
-- `x ↦ A * x` for any `A : Matrix (Fin 2) (Fin 2) ℝ`.
/--
Demonstrates that removing linearity admits a concrete map on `Matrix (Fin 2) (Fin 1) ℝ`
that has no matrix-multiplication representation.
-/
lemma matrix_mul_rep_column_spaces_sensitivity_counterexample :
    ∃ (f : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 1) ℝ),
      ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
        ∀ x : Matrix (Fin 2) (Fin 1) ℝ, f x = A * x := by
  let c : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun r _ => if r = 0 then (1 : ℝ) else 0
  refine ⟨fun _ => c, ?_⟩
  rintro ⟨A, hA⟩
  have h0 : c 0 0 = (A * (0 : Matrix (Fin 2) (Fin 1) ℝ)) 0 0 :=
    congrArg (fun M => M 0 0) (hA 0)
  simp [c] at h0

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {F : Type*} [Field F]
    {m n : ℕ}
    (T : Matrix (Fin n) (Fin 1) F →ₗ[F] Matrix (Fin m) (Fin 1) F) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ ∃! A : Matrix (Fin m) (Fin n) F,
      ∀ x : Matrix (Fin n) (Fin 1) F, T x = A * x := by aesop)
  fail_if_success
    (have _ : ¬ ∃! A : Matrix (Fin m) (Fin n) F,
      ∀ x : Matrix (Fin n) (Fin 1) F, T x = A * x := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks.matrix_mul_rep_column_spaces_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_mul_rep_column_spaces_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks
