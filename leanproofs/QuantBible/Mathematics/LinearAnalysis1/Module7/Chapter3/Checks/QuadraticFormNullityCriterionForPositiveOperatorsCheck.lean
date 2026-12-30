import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.QuadraticFormNullityCriterionForPositiveOperators

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.QuadraticFormNullityCriterionForPositiveOperators
# Markdown Proof: [[Proof of Quadratic-Form Nullity Criterion for Positive Operators.md]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the positivity premise `h_pos` and exhibits a symmetric operator on `ℝ²`
-- and a vector `v` with `⟪T v, v⟫ = 0` but `T v ≠ 0`.
/--
Demonstrates that removing the positive semidefiniteness hypothesis admits
a self-adjoint operator `T(x₁, x₂) = (x₂, x₁)` on `ℝ²` and vector `v = (1, 0)`
satisfying `⟪T v, v⟫ = 0` while `T v = (0, 1) ≠ 0`.
-/
lemma quadratic_form_nullity_criterion_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (v : EuclideanSpace ℝ (Fin 2)),
      T.IsSymmetric ∧
      inner ℝ (T v) v = 0 ∧
      T v ≠ 0 := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![x 1, x 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp }
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  refine ⟨T, v, ?_, ?_, ?_⟩
  · intro x y
    simp [T, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
    ring
  · simp [T, v, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  · intro h
    have h1 : (T v) 1 = 0 := by rw [h]; rfl
    simp [T, v] at h1

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (v : V)
    (h_symm : T.IsSymmetric)
    (h_pos : ∀ x : V, 0 ≤ RCLike.re (inner 𝕜 (T x) x))
    (h_zero : inner 𝕜 (T v) v = 0) : True := by
  have _ : _ ∧ _ ∧ _ := ⟨h_symm, h_pos, h_zero⟩
  fail_if_success
    (have _ : T v ≠ 0 := by aesop)
  fail_if_success
    (have _ : T v ≠ 0 := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks.quadratic_form_nullity_criterion_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadratic_form_nullity_criterion_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks
