/-
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.NormEqualityCharacterizationOfNormalOperators
# Markdown Proof: [[Proof of Norm-Equality Characterization of Normal Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.NormEqualityCharacterizationOfNormalOperators

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that normality is genuinely non-trivial on `ℝ²`: the nilpotent
-- shift `T(x₁, x₂) = (x₂, 0)` violates `‖T v‖ = ‖T* v‖` and is not normal.
/--
Exhibits a nonzero linear operator on `ℝ²` that is not normal and fails the
pointwise norm-equality condition `‖T v‖ = ‖T* v‖`.
-/
lemma non_normal_norm_equality_counterexample :
    ∃ T : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)),
      T ≠ 0 ∧
      ¬ (∀ v, ‖T v‖ = ‖LinearMap.adjoint T v‖) := by
  let T : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun v => (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        (fun i => if i = 0 then v 1 else 0)
      map_add' := by
        intro u v
        ext i
        fin_cases i <;> simp
      map_smul' := by
        intro c v
        ext i
        fin_cases i <;> simp }
  refine ⟨T, ?_, ?_⟩
  · intro h_zero
    have h_val := congrArg (fun f => f (EuclideanSpace.single 1 1) 0) h_zero
    simp [T] at h_val
  · intro h_eq
    have h_e0 := h_eq (EuclideanSpace.single 0 1)
    have h_Te0 : T (EuclideanSpace.single 0 1) = 0 := by
      ext i
      fin_cases i <;> simp [T]
    rw [h_Te0, norm_zero] at h_e0
    have h_adj_zero : LinearMap.adjoint T (EuclideanSpace.single 0 1) = 0 :=
      norm_eq_zero.mp h_e0.symm
    have h_inner :
        inner ℝ (LinearMap.adjoint T (EuclideanSpace.single 0 1)) (EuclideanSpace.single 1 1) =
          inner ℝ (EuclideanSpace.single 0 1) (T (EuclideanSpace.single 1 1)) :=
      LinearMap.adjoint_inner_left T (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
    rw [h_adj_zero, inner_zero_left] at h_inner
    simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h_inner

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V) : True := by
  have _ := T
  fail_if_success
    (have _ :
        ¬ ((LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T) ↔
          (∀ v : V, ‖T v‖ = ‖LinearMap.adjoint T v‖)) := by aesop)
  fail_if_success
    (have _ :
        ¬ ((LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T) ↔
          (∀ v : V, ‖T v‖ = ‖LinearMap.adjoint T v‖)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks.non_normal_norm_equality_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_normal_norm_equality_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks
