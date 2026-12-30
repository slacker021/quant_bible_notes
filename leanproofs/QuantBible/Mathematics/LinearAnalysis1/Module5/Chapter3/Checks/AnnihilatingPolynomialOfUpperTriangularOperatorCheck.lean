/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.AnnihilatingPolynomialOfUpperTriangularOperator
# Markdown Proof: [[Proof of Annihilating Polynomial of an Upper-Triangular Operator]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.AnnihilatingPolynomialOfUpperTriangularOperator

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.Checks

/--
Demonstrates that without upper-triangularity, the coordinate-swap operator on `Fin 2 → ℝ`
is not annihilated by the product of its diagonal shifts `T * T`.
-/
lemma annihilating_polynomial_upper_triangular_counterexample :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (b : Basis (Fin 2) ℝ (Fin 2 → ℝ)),
      ¬ (∀ j k : Fin 2, k < j → LinearMap.toMatrix b b T j k = 0) ∧
      ((List.finRange 2).map
        (fun i => T - (LinearMap.toMatrix b b T i i) • LinearMap.id)).prod ≠ 0 := by
  let b : Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  let M : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin b b M
  refine ⟨T, b, ?_, ?_⟩
  · intro h_ut
    have h10 : LinearMap.toMatrix b b T 1 0 = 0 := h_ut 1 0 (by decide)
    simp [T, M, LinearMap.toMatrix_toLin] at h10
  · intro h_zero
    have h_app := LinearMap.congr_fun h_zero (b 0)
    have h_eval : (((List.finRange 2).map
        (fun i => T - (LinearMap.toMatrix b b T i i) • LinearMap.id)).prod (b 0)) 0 = 1 := by
      simp [T, M, b, List.finRange, LinearMap.toMatrix_toLin, Matrix.toLin_apply,
            Module.End.mul_apply]
    rw [h_eval] at h_app
    norm_num at h_app

example
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ}
    (T : V →ₗ[F] V)
    (b : Basis (Fin n) F V)
    (h_ut : ∀ j k : Fin n, k < j → LinearMap.toMatrix b b T j k = 0) : True := by
  have _ := (T, b, h_ut)
  fail_if_success
    (have _ : ((List.finRange n).map
        (fun i => T - (LinearMap.toMatrix b b T i i) • LinearMap.id)).prod ≠ 0 := by aesop)
  trivial

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.Checks.annihilating_polynomial_upper_triangular_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms annihilating_polynomial_upper_triangular_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.Checks
