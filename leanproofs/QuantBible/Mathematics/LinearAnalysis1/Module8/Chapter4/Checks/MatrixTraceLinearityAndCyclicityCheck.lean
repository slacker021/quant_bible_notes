import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.MatrixTraceLinearityAndCyclicity

/-!
# Audit File for: MatrixTraceLinearityAndCyclicity
# Markdown Proof: [[Proof of Linearity and Cyclic Commutativity of the Matrix Trace]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.Checks

open Matrix

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that non-cyclic permutations of three square matrices do not preserve the trace
-- in general, showing that cyclicity (rather than arbitrary permutation) is essential.
/--
Exhibits three 2×2 real matrices for which `tr(A * B * C) ≠ tr(A * C * B)`, showing that
trace invariance holds for cyclic shifts rather than arbitrary permutations of factors.
-/
lemma trace_non_cyclic_permutation_counterexample :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) ℝ),
      (A * B * C).trace ≠ (A * C * B).trace := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
  let C : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  refine ⟨A, B, C, ?_⟩
  norm_num [A, B, C, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ}
    (C : Matrix (Fin m) (Fin n) 𝕜)
    (D : Matrix (Fin n) (Fin m) 𝕜) : True := by
  have _ := (C, D)
  fail_if_success
    (have _ : (C * D).trace ≠ (D * C).trace := by aesop)
  fail_if_success
    (have _ : (C * D).trace ≠ (D * C).trace := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.Checks.trace_non_cyclic_permutation_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_non_cyclic_permutation_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.Checks
