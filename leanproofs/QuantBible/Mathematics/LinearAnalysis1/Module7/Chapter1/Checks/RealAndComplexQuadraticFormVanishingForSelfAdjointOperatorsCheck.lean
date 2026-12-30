/-
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.RealAndComplexQuadraticFormVanishingForSelfAdjointOperators
# Markdown Proof: [[Proof of Real and Complex Quadratic-Form Vanishing for Self-Adjoint Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.RealAndComplexQuadraticFormVanishingForSelfAdjointOperators

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the self-adjointness premise `h_sa` over `ℝ` and exhibits the 90-degree
-- rotation `R(x₁, x₂) = (-x₂, x₁)` on `ℝ²`, which satisfies `⟪R v, v⟫ = 0` for all `v`
-- yet is nonzero.
/--
Demonstrates that removing self-adjointness from the real quadratic-form vanishing
criterion admits a nonzero operator on `ℝ²` whose quadratic form vanishes identically.
-/
lemma real_quadratic_form_vanishing_sensitivity_counterexample :
    ∃ R : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)),
      (∀ v : EuclideanSpace ℝ (Fin 2), inner ℝ (R v) v = 0) ∧
      R ≠ 0 := by
  let R : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun v => WithLp.equiv 2 (Fin 2 → ℝ) |>.symm
        (fun i => if i = 0 then -v 1 else v 0)
      map_add' := by
        intro u v
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro c v
        ext i
        fin_cases i <;> simp }
  refine ⟨R, ?_, ?_⟩
  · intro v
    simp [R, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  · intro h_zero
    have h_val := congrArg (fun f => f (EuclideanSpace.single 0 1) 1) h_zero
    simp [R] at h_val

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] V)
    (h_sa : T.IsSymmetric) : True := by
  have _ := h_sa
  fail_if_success
    (have _ : ¬ ((∀ v : V, inner ℝ (T v) v = 0) ↔ T = 0) := by aesop)
  fail_if_success
    (have _ : ¬ ((∀ v : V, inner ℝ (T v) v = 0) ↔ T = 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks.real_quadratic_form_vanishing_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_quadratic_form_vanishing_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks
