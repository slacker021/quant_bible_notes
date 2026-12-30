import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.EqualityOfOperatorAndMatrixTrace

/-!
# Audit File for: EqualityOfOperatorAndMatrixTrace
# Markdown Proof: [[Proof of Equality of Operator Trace and Matrix Trace]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.Checks

open BigOperators Matrix Polynomial

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that removing the dimension guard `1 ≤ n` in Part 2 fails at `n = 0`:
-- on the zero space `Fin 0 → ℂ`, `T.charpoly = 1`, so `-(T.charpoly.coeff (0 - 1)) = -1`,
-- whereas `LinearMap.trace ℂ (Fin 0 → ℂ) T = 0`.
/--
Demonstrates that the hypothesis `1 ≤ n` in Part 2 is genuinely necessary:
at `n = 0`, the negated coefficient `-(charpoly.coeff (n - 1))` equals `-1`,
which differs from the operator trace `0`.
-/
lemma equality_of_operator_and_matrix_trace_part2_sensitivity_counterexample :
    ∃ (T : (Fin 0 → ℂ) →ₗ[ℂ] (Fin 0 → ℂ))
      (_B : Module.Basis (Fin 0) ℂ (Fin 0 → ℂ)),
      ¬ (1 ≤ (0 : ℕ)) ∧
      LinearMap.trace ℂ (Fin 0 → ℂ) T ≠ -(T.charpoly.coeff ((0 : ℕ) - 1)) := by
  let B : Module.Basis (Fin 0) ℂ (Fin 0 → ℂ) := Pi.basisFun ℂ (Fin 0)
  let T : (Fin 0 → ℂ) →ₗ[ℂ] (Fin 0 → ℂ) := 0
  refine ⟨T, B, by norm_num, ?_⟩
  have h_trace : LinearMap.trace ℂ (Fin 0 → ℂ) T = 0 := by
    simp [T]
  have h_coeff : T.charpoly.coeff 0 = 1 := by
    rw [LinearMap.charpoly]
    have h_zero :
        LinearMap.toMatrix (Module.Free.chooseBasis ℂ (Fin 0 → ℂ))
          (Module.Free.chooseBasis ℂ (Fin 0 → ℂ)) T = 0 := by
      simp [T]
    rw [h_zero]
    simp [Matrix.charpoly, Matrix.charmatrix, ← Module.finrank_eq_card_chooseBasisIndex]
  rw [h_trace, Nat.zero_sub, h_coeff]
  norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {n : ℕ}
    (T : V →ₗ[K] V)
    (B : Module.Basis (Fin n) K V) : True := by
  have _ := (T, B)
  fail_if_success
    (have _ : ¬ (LinearMap.trace K V T = Matrix.trace (LinearMap.toMatrix B B T)) := by aesop)
  fail_if_success
    (have _ : ¬ (LinearMap.trace K V T = Matrix.trace (LinearMap.toMatrix B B T)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.Checks.equality_of_operator_and_matrix_trace_part2_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equality_of_operator_and_matrix_trace_part2_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.Checks
