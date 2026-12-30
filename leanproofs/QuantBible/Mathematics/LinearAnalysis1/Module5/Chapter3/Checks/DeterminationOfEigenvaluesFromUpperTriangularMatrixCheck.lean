/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.DeterminationOfEigenvaluesFromUpperTriangularMatrix
# Markdown Proof: [[Proof of Determination of Eigenvalues from an Upper-Triangular Matrix]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.DeterminationOfEigenvaluesFromUpperTriangularMatrix

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.Checks

/--
Demonstrates that without upper-triangularity, the coordinate-swap operator on `Fin 2 → ℝ`
has all diagonal entries equal to `0` yet `0` is not an eigenvalue.
-/
lemma determination_of_eigenvalues_upper_triangular_counterexample :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (b : Basis (Fin 2) ℝ (Fin 2 → ℝ)),
      ¬ (∀ j k : Fin 2, k < j → LinearMap.toMatrix b b T j k = 0) ∧
      LinearMap.toMatrix b b T 0 0 = 0 ∧
      ¬ (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ T v = (0 : ℝ) • v) := by
  let b : Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  let M : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin b b M
  refine ⟨T, b, ?_, ?_, ?_⟩
  · intro h_ut
    have h10 := h_ut 1 0 (by decide)
    simp [T, M, LinearMap.toMatrix_toLin] at h10
  · simp [T, M, LinearMap.toMatrix_toLin]
  · rintro ⟨v, hv_ne, hv_eq⟩
    simp only [zero_smul] at hv_eq
    have h0 := congr_fun hv_eq 0
    have h1 := congr_fun hv_eq 1
    simp [T, M, b, Matrix.toLin_apply] at h0 h1
    apply hv_ne
    ext i
    fin_cases i <;> simp [h0, h1]

example
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ}
    (T : V →ₗ[F] V)
    (b : Basis (Fin n) F V)
    (h_ut : ∀ j k : Fin n, k < j → LinearMap.toMatrix b b T j k = 0)
    (μ : F) : True := by
  have _ := (T, b, h_ut, μ)
  fail_if_success
    (have _ : ¬ ((∃ v : V, v ≠ 0 ∧ T v = μ • v) ↔
        ∃ k : Fin n, LinearMap.toMatrix b b T k k = μ) := by aesop)
  trivial

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.Checks.determination_of_eigenvalues_upper_triangular_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms determination_of_eigenvalues_upper_triangular_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.Checks
