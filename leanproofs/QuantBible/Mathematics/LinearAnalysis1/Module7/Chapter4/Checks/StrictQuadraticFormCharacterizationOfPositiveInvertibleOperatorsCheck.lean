import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.StrictQuadraticFormCharacterizationOfPositiveInvertibleOperators

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.StrictQuadraticFormCharacterizationOfPositiveInvertibleOperators
# Markdown Proof: [[Proof of Strict Quadratic-Form Characterization of Positive Invertible Operators.md]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `h_symm` and exhibits `T(x₁, x₂) = (x₁ - x₂, x₁ + x₂)` on `ℝ²`, whose
-- quadratic form `x₁² + x₂²` is strictly positive on nonzero vectors even though
-- `T` is not self-adjoint (hence not a positive operator).
/--
Demonstrates that removing the self-adjointness hypothesis `h_symm` admits a
concrete linear operator on `ℝ²` with strictly positive quadratic form that fails
to be symmetric.
-/
lemma strict_quadratic_form_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → 0 < RCLike.re (inner ℝ (T v) v)) ∧
      ¬ T.IsSymmetric := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![x 0 - x 1, x 0 + x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp <;> ring }
  refine ⟨T, ?_, ?_⟩
  · intro v hv
    have h_quad : RCLike.re (inner ℝ (T v) v) = (v 0) ^ 2 + (v 1) ^ 2 := by
      simp [T, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
      ring
    rw [h_quad]
    have h_coord : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h_all
      push Not at h_all
      apply hv
      ext i
      fin_cases i
      · exact h_all.1
      · exact h_all.2
    rcases h_coord with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)]
  · intro h_symm
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have h_eq : inner ℝ (T e0) e1 = inner ℝ e0 (T e1) := h_symm e0 e1
    simp [T, e0, e1, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct] at h_eq
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (h_symm : T.IsSymmetric) : True := by
  have _ := h_symm
  fail_if_success
    (have _ : ¬ (((∀ x : V, 0 ≤ RCLike.re (inner 𝕜 (T x) x)) ∧ Function.Bijective T) ↔
      (∀ v : V, v ≠ 0 → 0 < RCLike.re (inner 𝕜 (T v) v))) := by aesop)
  fail_if_success
    (have _ : ¬ (((∀ x : V, 0 ≤ RCLike.re (inner 𝕜 (T x) x)) ∧ Function.Bijective T) ↔
      (∀ v : V, v ≠ 0 → 0 < RCLike.re (inner 𝕜 (T v) v))) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks.strict_quadratic_form_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strict_quadratic_form_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks
