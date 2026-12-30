/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.EquivalentFlagConditionsForUpperTriangularMatrices
# Markdown Proof: [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.EquivalentFlagConditionsForUpperTriangularMatrices

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.Checks

/--
Demonstrates that without upper-triangularity, the coordinate-swap operator on `Fin 2 → ℝ`
fails to keep the leading line `span(e_0)` invariant.
-/
lemma equivalent_flag_conditions_upper_triangular_counterexample :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (b : Basis (Fin 2) ℝ (Fin 2 → ℝ)),
      ¬ (∀ j k : Fin 2, k < j → LinearMap.toMatrix b b T j k = 0) ∧
      ¬ (∀ k : Fin 2, T (b k) ∈ Submodule.span ℝ (b '' {i : Fin 2 | i ≤ k})) := by
  let b : Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  let M : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin b b M
  refine ⟨T, b, ?_, ?_⟩
  · intro h_ut
    have h10 : LinearMap.toMatrix b b T 1 0 = 0 := h_ut 1 0 (by decide)
    simp [T, M, LinearMap.toMatrix_toLin] at h10
  · intro h_mem
    have h_not_ut :=
      (equivalent_flag_conditions_upper_triangular T b).1.mpr
        ((equivalent_flag_conditions_upper_triangular T b).2.mpr h_mem)
    have h10 : LinearMap.toMatrix b b T 1 0 = 0 := h_not_ut 1 0 (by decide)
    simp [T, M, LinearMap.toMatrix_toLin] at h10

example
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ}
    (T : V →ₗ[F] V)
    (b : Basis (Fin n) F V) : True := by
  have _ := (T, b)
  fail_if_success
    (have _ : ¬ (∀ k : Fin n, T (b k) ∈ Submodule.span F (b '' {i : Fin n | i ≤ k})) := by
      aesop)
  trivial

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.Checks.equivalent_flag_conditions_upper_triangular_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms equivalent_flag_conditions_upper_triangular_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.Checks
